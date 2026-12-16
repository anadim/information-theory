import Mathlib

/-!
Whitening, shifted feasibility and the equality-constrained Newton system in
`paper/paper.tex`, (1)--(4). The last coordinate of a lifted word and the trace
constraint of the Newton system are each indexed by `none`, at different levels.
-/

noncomputable section

open Matrix

namespace MimoAllSNR.ScaledNewton

abbrev Sq (ι : Type*) := Matrix ι ι ℝ

variable {ι : Type*} [Fintype ι]

def moments (V W : Sq ι) : ι → ℝ := (Vᵀ * W * V).diag

theorem moments_apply (V W : Sq ι) (i : ι) :
    moments V W i = V.col i ⬝ᵥ W *ᵥ V.col i := by
  rw [moments, Matrix.mul_assoc, ← col_mul_eq_mulVec_col]
  rfl

def whiten (R T : Sq ι) : Sq ι := R * T * Rᵀ

def shiftCap (ι : Type*) [Fintype ι] : ℝ := 1 / (Fintype.card ι : ℝ)

theorem dimensions {n : ℕ} (hn : 3 ≤ n) :
    shiftCap (Option (Fin (n - 3))) = 1 / ((n : ℝ) - 2) ∧
    Fintype.card (Option (Option (Fin (n - 3)))) = n - 1 := by
  simp only [shiftCap, Fintype.card_option, Fintype.card_fin]
  constructor
  · rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn]
    norm_num
    ring
  · omega

section Congruence

variable [DecidableEq ι]

def frame (R : Sq ι) : Sq ι := (R⁻¹)ᵀ

theorem frame_isUnit {R : Sq ι} (hR : IsUnit R) : IsUnit (frame R) := by
  simpa only [frame, isUnit_transpose, isUnit_nonsing_inv_iff] using hR

theorem unwhiten_whiten {R : Sq ι} (hR : IsUnit R) (T : Sq ι) :
    whiten R⁻¹ (whiten R T) = T := by
  have h := R.nonsing_inv_mul (isUnit_iff_isUnit_det R |>.mp hR)
  unfold whiten
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc,
    ← transpose_mul, h, transpose_one, mul_one]

theorem whiten_unwhiten {R : Sq ι} (hR : IsUnit R) (W : Sq ι) :
    whiten R (whiten R⁻¹ W) = W := by
  have h := R.mul_nonsing_inv (isUnit_iff_isUnit_det R |>.mp hR)
  unfold whiten
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc,
    ← transpose_mul, h, transpose_one, mul_one]

theorem diagonal_iff {R : Sq ι} (hR : IsUnit R) (T : Sq ι) :
    moments (frame R) (whiten R T) = 1 ↔ T.diag = 1 := by
  rw [moments, frame, transpose_transpose]
  change (whiten R⁻¹ (whiten R T)).diag = 1 ↔ _
  rw [unwhiten_whiten hR]

theorem isUnit_of_factor {R P : Sq ι} (hP : P.PosDef) (he : Rᵀ * R = P) : IsUnit R := by
  have hu := hP.isUnit
  rw [← he, isUnit_iff_isUnit_det, det_mul, det_transpose, isUnit_mul_self_iff] at hu
  exact (isUnit_iff_isUnit_det _).mpr hu

theorem factor_of_posDef {P : Sq ι} (hP : P.PosDef) :
    ∃ R : Sq ι, IsUnit R ∧ Rᵀ * R = P := by
  open scoped MatrixOrder in
    have hs : (CFC.sqrt P).IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
    have he : (CFC.sqrt P)ᵀ * CFC.sqrt P = P := by
      rw [(isHermitian_iff_isSymm.mp hs).eq, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    exact ⟨_, isUnit_of_factor hP he, he⟩

end Congruence

/-! ### The discrete comparator -/

variable {m p : Type*} [Fintype m] [Fintype p]

def augment (x : p → ℝ) : Option p → ℝ
  | none => 1
  | some j => x j

def appendMinus (B : Matrix m p ℝ) (y : m → ℝ) : Matrix m (Option p) ℝ :=
  of fun i j => match j with
    | none => -y i
    | some k => B i k

omit [Fintype m] in
theorem appendMinus_mulVec (B : Matrix m p ℝ) (y : m → ℝ) (u : Option p → ℝ) :
    appendMinus B y *ᵥ u = B *ᵥ (u ∘ some) - u none • y := by
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_option, appendMinus, of_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

def normSq (x : ι → ℝ) : ℝ := x ⬝ᵥ x

theorem normSq_nonneg (x : ι → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

def Signs (x : p → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

theorem signs_normSq {x a : p → ℝ} (hx : Signs x) (ha : Signs a) :
    normSq (x - a) = 4 * (hammingDist x a : ℝ) := by
  have he (i : p) : (x i - a i) * (x i - a i) = if x i ≠ a i then (4 : ℝ) else 0 := by
    rcases hx i with hi | hi <;> rcases ha i with hj | hj <;> norm_num [hi, hj]
  simp only [normSq, dotProduct, Pi.sub_apply, he, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, hammingDist, mul_comm]

variable [DecidableEq p]

/-- The right side of (1), with the last column appended explicitly. -/
def trialGram (B : Matrix m p ℝ) (y : m → ℝ) (a : p → ℝ) (r k : ℝ) : Sq (Option p) :=
  let C := appendMinus B y
  let D := appendMinus 1 a
  let e : Option p → ℝ := Pi.single none 1
  (r ^ 2)⁻¹ • (Cᵀ * C) + (4 * k)⁻¹ • (Dᵀ * D) + vecMulVec e e

/-- Rescaling the observation, channel and radius together (in particular
by `√ρ`) does not change the Gram matrix used by the solver. -/
theorem trialGram_rescale (B : Matrix m p ℝ) (y : m → ℝ) (a : p → ℝ) (r k : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    trialGram (t • B) (t • y) a (t * r) k = trialGram B y a r k := by
  have he : appendMinus (t • B) (t • y) = t • appendMinus B y := by
    ext i j
    cases j <;> simp [appendMinus]
  simp only [trialGram, he, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_pow, ← sq]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht), mul_one]

theorem trialGram_form (B : Matrix m p ℝ) (y : m → ℝ) (a : p → ℝ) (r k : ℝ)
    (u : Option p → ℝ) :
    u ⬝ᵥ trialGram B y a r k *ᵥ u =
      normSq (B *ᵥ (u ∘ some) - u none • y) / r ^ 2 +
      normSq ((u ∘ some) - u none • a) / (4 * k) + u none ^ 2 := by
  have h (e : Option p → ℝ) : u ⬝ᵥ vecMulVec e e *ᵥ u = (e ⬝ᵥ u) ^ 2 := by
    rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm u e]
    change (e ⬝ᵥ u) * (e ⬝ᵥ u) = _
    ring
  simp only [trialGram, add_mulVec, dotProduct_add, h, single_dotProduct,
    smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    appendMinus_mulVec, one_mulVec, one_mul, smul_eq_mul, normSq]
  ring

theorem trial_trace {B : Matrix m p ℝ} {y : m → ℝ} {a : p → ℝ} {r k : ℝ}
    {R : Sq (Option p)} (hR : Rᵀ * R = trialGram B y a r k) (T : Sq (Option p)) :
    (whiten R T).trace =
      (appendMinus B y * T * (appendMinus B y)ᵀ).trace / r ^ 2 +
      (appendMinus (1 : Sq p) a * T * (appendMinus (1 : Sq p) a)ᵀ).trace / (4 * k) +
      T none none := by
  rw [whiten, trace_mul_cycle, hR, trace_mul_cycle (appendMinus B y),
    trace_mul_cycle (appendMinus (1 : Sq p) a)]
  simp only [trialGram, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
    vecMulVec_mul, trace_vecMulVec, single_dotProduct, single_one_vecMul, one_mul, row_apply]
  ring

theorem trialGram_posDef (B : Matrix m p ℝ) (y : m → ℝ) (a : p → ℝ)
    {r k : ℝ} (hk : 0 < k) : (trialGram B y a r k).PosDef := by
  have sym : (trialGram B y a r k).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    unfold IsSymm trialGram
    simp only [transpose_add, transpose_smul, transpose_mul, transpose_transpose]
    congr 1
    ext i j
    exact mul_comm _ _
  apply PosDef.of_dotProduct_mulVec_pos sym
  intro u hu
  rw [star_trivial, trialGram_form]
  by_cases hn : u none = 0
  · have hne : u ∘ some ≠ 0 := by
      intro h
      apply hu
      funext i
      cases i with
      | none => exact hn
      | some j => exact congrFun h j
    have hp : 0 < normSq (u ∘ some) :=
      lt_of_le_of_ne' (normSq_nonneg _) (mt dotProduct_self_eq_zero.mp hne)
    simp only [hn, zero_smul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact add_pos_of_nonneg_of_pos (div_nonneg (normSq_nonneg _) (sq_nonneg _))
      (div_pos hp (by positivity))
  · exact add_pos_of_nonneg_of_pos (add_nonneg (div_nonneg (normSq_nonneg _) (sq_nonneg _))
      (div_nonneg (normSq_nonneg _) (by positivity))) (sq_pos_of_ne_zero hn)

def wordLift (x : p → ℝ) : Sq (Option p) := vecMulVec (augment x) (augment x)

omit [Fintype p] [DecidableEq p] in
theorem wordLift_diagonal {x : p → ℝ} (hx : Signs x) : (wordLift x).diag = 1 := by
  funext i
  cases i with
  | none => simp [wordLift, vecMulVec_apply, augment]
  | some j => rcases hx j with h | h <;> simp [wordLift, vecMulVec_apply, augment, h]

theorem whiten_rankOne (R : Sq ι) (u : ι → ℝ) :
    whiten R (vecMulVec u u) = vecMulVec (R *ᵥ u) (R *ᵥ u) := by
  rw [whiten, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem word_trace {B : Matrix m p ℝ} {y : m → ℝ} {x a : p → ℝ} {r k : ℝ}
    {R : Sq (Option p)} (hR : Rᵀ * R = trialGram B y a r k) (hx : Signs x) (ha : Signs a)
    (hk : 0 < k) :
    (whiten R (wordLift x)).trace =
      normSq (B *ᵥ x - y) / r ^ 2 + (hammingDist x a : ℝ) / k + 1 := by
  have h := trialGram_form B y a r k (augment x)
  rw [← hR, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    show augment x ∘ some = x from rfl, show augment x none = 1 from rfl, one_smul, one_smul,
    signs_normSq hx ha] at h
  rw [wordLift, whiten_rankOne, trace_vecMulVec, h]
  field_simp

theorem word_comparator {B : Matrix m p ℝ} {y : m → ℝ} {x a : p → ℝ} {r k : ℝ}
    {R : Sq (Option p)} (hR : Rᵀ * R = trialGram B y a r k) (hx : Signs x) (ha : Signs a)
    (hr : 0 < r) (hk : 0 < k) (hres : normSq (B *ᵥ x - y) ≤ r ^ 2)
    (hd : (hammingDist x a : ℝ) ≤ k) :
    (whiten R (wordLift x)).PosSemidef ∧ moments (frame R) (whiten R (wordLift x)) = 1 ∧
      (whiten R (wordLift x)).trace ≤ 3 := by
  have hu := isUnit_of_factor (trialGram_posDef B y a hk) hR
  refine ⟨?_, (diagonal_iff hu _).mpr (wordLift_diagonal hx), ?_⟩
  · rw [wordLift, whiten_rankOne]
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (R *ᵥ augment x)
  · rw [word_trace hR hx ha hk]
    linarith [(div_le_one (pow_pos hr 2)).mpr hres, (div_le_one hk).mpr hd]

/-! ### Shift and slack -/

@[ext] structure Block (ι : Type*) where
  X : Sq ι
  z : ℝ
  s : ℝ

def coeff (V : Sq ι) : Option ι → ℝ
  | some i => (Vᵀ * V) i i
  | none => Fintype.card ι + (1 : ℝ)

def rhs : Option ι → ℝ
  | some _ => 1
  | none => 4

def constraints (V : Sq ι) (Z : Block ι) : Option ι → ℝ
  | some i => moments V Z.X i - Z.z * coeff V (some i)
  | none => Z.X.trace + Z.s - Z.z * coeff V none

variable [DecidableEq ι]

def Certificate (V X : Sq ι) (z : ℝ) : Prop :=
  X.PosDef ∧ 0 < z ∧ z ≤ shiftCap ι ∧ moments V (X - z • 1) = 1 ∧
    X.trace ≤ 4 + (Fintype.card ι + (1 : ℝ)) * z

theorem constraints_iff (V X : Sq ι) (z s : ℝ) :
    constraints V ⟨X, z, s⟩ = rhs ↔
      moments V (X - z • 1) = 1 ∧ X.trace + s = 4 + (Fintype.card ι + (1 : ℝ)) * z := by
  have h (i : ι) : moments V (X - z • 1) i = constraints V ⟨X, z, s⟩ (some i) := by
    simp [moments, constraints, coeff, Matrix.mul_sub, Matrix.sub_mul]
  constructor
  · intro he
    refine ⟨funext fun i => (h i).trans (congrFun he (some i)), ?_⟩
    have ht := congrFun he none
    simp only [constraints, coeff, rhs] at ht
    linarith
  · rintro ⟨hm, ht⟩
    funext j
    cases j with
    | none => simp only [constraints, coeff, rhs]; linarith
    | some i => exact (h i).symm.trans (congrFun hm i)

/-- Equation (2) allows equality in its trace bound, hence *nonnegative* slack. -/
theorem scaled_feasibility_iff (V X : Sq ι) (z : ℝ) :
    Certificate V X z ↔ X.PosDef ∧ 0 < z ∧ z ≤ shiftCap ι ∧
      ∃ s : ℝ, 0 ≤ s ∧ constraints V ⟨X, z, s⟩ = rhs := by
  simp only [Certificate, constraints_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hm, ht⟩
    exact ⟨_, sub_nonneg.mpr ht, hm, add_sub_cancel _ _⟩
  · rintro ⟨s, hs, hm, ht⟩
    exact ⟨hm, by linarith⟩

theorem strict_slack_iff (V X : Sq ι) (z : ℝ) :
    (∃ s : ℝ, 0 < s ∧ constraints V ⟨X, z, s⟩ = rhs) ↔
      moments V (X - z • 1) = 1 ∧ X.trace < 4 + (Fintype.card ι + (1 : ℝ)) * z := by
  simp only [constraints_iff]
  constructor
  · rintro ⟨s, hs, hm, ht⟩
    exact ⟨hm, by linarith⟩
  · rintro ⟨hm, ht⟩
    exact ⟨_, sub_pos.mpr ht, hm, add_sub_cancel _ _⟩

theorem shifted_moment_iff {R : Sq ι} (hR : IsUnit R) (T : Sq ι) (z : ℝ) :
    Certificate (frame R) (whiten R T + z • 1) z ↔
      (whiten R T + z • 1).PosDef ∧ 0 < z ∧ z ≤ shiftCap ι ∧ T.diag = 1 ∧
      (whiten R T).trace ≤ 4 + z := by
  rw [Certificate, add_sub_cancel_right, diagonal_iff hR, trace_add, trace_smul, trace_one,
    smul_eq_mul]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem comparator_slack {V W : Sq ι} (hm : moments V W = 1) (ht : W.trace ≤ 3)
    {z : ℝ} (hz : 0 ≤ z) :
    0 < 4 + z - W.trace ∧ constraints V ⟨W + z • 1, z, 4 + z - W.trace⟩ = rhs := by
  rw [constraints_iff, add_sub_cancel_right, trace_add, trace_smul, trace_one, smul_eq_mul]
  exact ⟨by linarith, hm, by ring⟩

theorem comparator_certificate {V W : Sq ι} (hw : W.PosSemidef)
    (hm : moments V W = 1) (ht : W.trace ≤ 3) {z : ℝ} (hz : 0 < z) (hc : z ≤ shiftCap ι) :
    Certificate V (W + z • 1) z := by
  obtain ⟨hs, he⟩ := comparator_slack hm ht hz.le
  exact (scaled_feasibility_iff _ _ _).mpr
    ⟨PosDef.posSemidef_add hw (PosDef.one.smul hz), hz, hc, _, hs.le, he⟩

/-- Moving to a larger admissible shift preserves the very same `W`, hence
also the rounded word. No strict slack is required at the trace boundary. -/
theorem Certificate.raise {V X : Sq ι} {z t : ℝ} (h : Certificate V X z)
    (hzt : z ≤ t) (ht : t ≤ shiftCap ι) :
    Certificate V (X + (t - z) • 1) t := by
  refine ⟨h.1.add_posSemidef (PosSemidef.one.smul (sub_nonneg.mpr hzt)),
    h.2.1.trans_le hzt, ht, ?_, ?_⟩
  · rw [show X + (t - z) • 1 - t • 1 = X - z • 1 by rw [sub_smul]; abel]
    exact h.2.2.2.1
  · rw [trace_add, trace_smul, trace_one, smul_eq_mul]
    linarith [h.2.2.2.2]

theorem feasible_iff_at_cap (V : Sq ι) :
    (∃ X z, Certificate V X z) ↔ ∃ X, Certificate V X (shiftCap ι) := by
  constructor
  · rintro ⟨X, z, h⟩
    exact ⟨_, h.raise h.2.2.1 le_rfl⟩
  · rintro ⟨X, h⟩
    exact ⟨X, _, h⟩

/-! ### Rank-one normals and the minimum-norm starting point -/

def synth (V : Sq ι) (q : ι → ℝ) : Sq ι := V * diagonal q * Vᵀ

theorem synth_rankOne (V : Sq ι) (q : ι → ℝ) :
    synth V q = ∑ i, q i • vecMulVec (V.col i) (V.col i) := by
  ext j k
  rw [synth, mul_apply]
  simp only [mul_diagonal, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, col_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem synth_symm (V : Sq ι) (q : ι → ℝ) : (synth V q)ᵀ = synth V q := by
  simp [synth, Matrix.mul_assoc]

theorem synth_pairing (V W : Sq ι) (q : ι → ℝ) :
    (synth V q * W).trace = q ⬝ᵥ moments V W := by
  have he : (synth V q * W).trace = (diagonal q * (Vᵀ * W * V)).trace := by
    simp only [synth, Matrix.mul_assoc]
    rw [trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  rw [he]
  simp only [trace, moments, diag_apply, diagonal_mul, dotProduct]

theorem moments_synth (V U : Sq ι) (q : ι → ℝ) :
    moments V (synth U q) = ((Vᵀ * U) ⊙ (Vᵀ * U)) *ᵥ q := by
  have he : Vᵀ * synth U q * V = (Vᵀ * U) * diagonal q * (Vᵀ * U)ᵀ := by
    simp [synth, Matrix.mul_assoc]
  funext i
  rw [moments, he, diag_apply, mul_apply]
  simp only [mul_diagonal, transpose_apply, mulVec, dotProduct, hadamard_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

def frobSq (A : Sq ι) : ℝ := (Aᵀ * A).trace

omit [DecidableEq ι] in
theorem frobSq_eq (A : Sq ι) : frobSq A = ∑ i, ∑ j, (A j i) ^ 2 := by
  simp [frobSq, trace, mul_apply, sq]

omit [DecidableEq ι] in
theorem frobSq_nonneg (A : Sq ι) : 0 ≤ frobSq A := by
  rw [frobSq_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

omit [DecidableEq ι] in
theorem frobSq_zero {A : Sq ι} : frobSq A = 0 ↔ A = 0 := by
  simpa only [frobSq, conjTranspose_eq_transpose_of_trivial] using
    (trace_conjTranspose_mul_self_eq_zero_iff (A := A))

theorem solve_spec {P : Sq ι} (hP : P.PosDef) (y : ι → ℝ) : P *ᵥ P⁻¹ *ᵥ y = y := by
  rw [mulVec_mulVec, P.mul_nonsing_inv (isUnit_iff_isUnit_det P |>.mp hP.isUnit), one_mulVec]

theorem unique_solve {P : Sq ι} (hP : P.PosDef) (y : ι → ℝ) :
    ∃! q, P *ᵥ q = y :=
  ⟨_, solve_spec hP y, fun _ hq => hP.mulVec_injective (hq.trans (solve_spec hP y).symm)⟩

def initialGram (V : Sq ι) : Sq ι := (Vᵀ * V) ⊙ (Vᵀ * V)

theorem initialGram_posDef {V : Sq ι} (hV : IsUnit V) : (initialGram V).PosDef := by
  have h : (Vᵀ * V).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self V (mulVec_injective_of_isUnit hV)
  exact h.hadamard h

theorem minimum_norm {V : Sq ι} {q : ι → ℝ} (hq : initialGram V *ᵥ q = 1) :
    moments V (synth V q) = 1 ∧
    ∀ W, moments V W = 1 → frobSq W = frobSq (synth V q) + frobSq (W - synth V q) := by
  have hm := (moments_synth V V q).trans hq
  refine ⟨hm, fun W hW => ?_⟩
  have ht : (Wᵀ * synth V q).trace = (synth V q * W).trace := by
    rw [← trace_transpose (Wᵀ * synth V q), transpose_mul, synth_symm, transpose_transpose]
  simp only [frobSq, transpose_sub, synth_symm, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, ht, synth_pairing, hm, hW]
  ring

omit [DecidableEq ι] in
theorem frobSq_rankOne (u : ι → ℝ) : frobSq (vecMulVec u u) = (vecMulVec u u).trace ^ 2 := by
  have hs : (vecMulVec u u)ᵀ = vecMulVec u u := by ext; exact mul_comm _ _
  rw [frobSq, hs, vecMulVec_mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, sq]

theorem valid_initial_norm {V : Sq ι} {q : ι → ℝ} {u : ι → ℝ}
    (hq : initialGram V *ᵥ q = 1) (hm : moments V (vecMulVec u u) = 1)
    (ht : (vecMulVec u u).trace ≤ 3) : frobSq (synth V q) ≤ 3 ^ 2 := by
  have h0 : 0 ≤ (vecMulVec u u).trace := by rw [trace_vecMulVec]; exact normSq_nonneg u
  have hn := (minimum_norm hq).2 _ hm
  nlinarith [frobSq_rankOne u, frobSq_nonneg (vecMulVec u u - synth V q)]

/-! ### Eliminating all matrix unknowns -/

/-- The block adjoint of the affine constraints' linear part. -/
def adjoint (V : Sq ι) (q : Option ι → ℝ) : Block ι :=
  ⟨synth V (q ∘ some) + q none • 1, -(q ⬝ᵥ coeff V), q none⟩

theorem adjoint_identity (V : Sq ι) (q : Option ι → ℝ) (Y : Block ι) :
    q ⬝ᵥ constraints V Y =
      ((adjoint V q).X * Y.X).trace + (adjoint V q).z * Y.z + (adjoint V q).s * Y.s := by
  have hc : ∑ i, q (some i) * (Y.z * coeff V (some i)) =
      (∑ i, q (some i) * coeff V (some i)) * Y.z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [adjoint, Matrix.add_mul, Matrix.smul_mul, one_mul, trace_add, trace_smul,
    smul_eq_mul, synth_pairing, dotProduct, Fintype.sum_option, constraints, mul_sub,
    Finset.sum_sub_distrib, hc, Function.comp_apply]
  ring

def sandwich (Z A : Block ι) : Block ι :=
  ⟨Z.X * A.X * Z.X, Z.z ^ 2 * A.z, Z.s ^ 2 * A.s⟩

def traceColumn (V X : Sq ι) : ι → ℝ := ((X * V)ᵀ * (X * V)).diag

def core (V : Sq ι) (Z : Block ι) : Sq (Option ι) :=
  of fun i j => match i, j with
    | some a, some b => ((Vᵀ * Z.X * V) a b) ^ 2
    | some a, none => traceColumn V Z.X a
    | none, some b => traceColumn V Z.X b
    | none, none => frobSq Z.X + Z.s ^ 2

/-- (4): a bordered entrywise square and one outer product. -/
def newtonMatrix (V : Sq ι) (Z : Block ι) : Sq (Option ι) :=
  core V Z + Z.z ^ 2 • vecMulVec (coeff V) (coeff V)

def newtonRhs (V : Sq ι) (Z : Block ι) (μ : ℝ) : Option ι → ℝ :=
  rhs + (μ * Z.z ^ 2) • coeff V

theorem update_matrix (V : Sq ι) (Z : Block ι) (q : Option ι → ℝ) (hX : Z.Xᵀ = Z.X) :
    (sandwich Z (adjoint V q)).X =
      synth (Z.X * V) (q ∘ some) + q none • (Z.X * Z.X) := by
  simp [sandwich, adjoint, synth, Matrix.mul_add, Matrix.add_mul, hX, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem core_some (V : Sq ι) (Z : Block ι) (q : Option ι → ℝ) (i : ι) :
    (core V Z *ᵥ q) (some i) = traceColumn V Z.X i * q none +
      (((Vᵀ * Z.X * V) ⊙ (Vᵀ * Z.X * V)) *ᵥ (q ∘ some)) i := by
  simp only [core, mulVec, dotProduct, Fintype.sum_option, of_apply, sq,
    hadamard_apply, Function.comp_apply]

omit [DecidableEq ι] in
theorem core_none (V : Sq ι) (Z : Block ι) (q : Option ι → ℝ) :
    (core V Z *ᵥ q) none =
      (frobSq Z.X + Z.s ^ 2) * q none + (q ∘ some) ⬝ᵥ traceColumn V Z.X := by
  rw [dotProduct_comm (q ∘ some)]
  simp only [core, mulVec, dotProduct, Fintype.sum_option, of_apply, Function.comp_apply]

omit [DecidableEq ι] in
theorem rankOne_mulVec (c q : ι → ℝ) : vecMulVec c c *ᵥ q = (q ⬝ᵥ c) • c := by
  rw [vecMulVec_mulVec, dotProduct_comm q]
  funext i
  exact mul_comm _ _

theorem newtonMatrix_mulVec (V : Sq ι) (Z : Block ι) (q : Option ι → ℝ)
    (hX : Z.Xᵀ = Z.X) :
    newtonMatrix V Z *ᵥ q = constraints V (sandwich Z (adjoint V q)) := by
  have hm : moments V (Z.X * Z.X) = traceColumn V Z.X := by
    simp [moments, traceColumn, hX, Matrix.mul_assoc]
  have ha : moments V (sandwich Z (adjoint V q)).X =
      ((Vᵀ * Z.X * V) ⊙ (Vᵀ * Z.X * V)) *ᵥ (q ∘ some) + q none • traceColumn V Z.X := by
    rw [update_matrix V Z q hX, Matrix.mul_assoc Vᵀ Z.X V, ← moments_synth, ← hm]
    simp [moments, Matrix.mul_add, Matrix.add_mul]
  have ht : (synth (Z.X * V) (q ∘ some)).trace = (q ∘ some) ⬝ᵥ traceColumn V Z.X := by
    simpa [moments, traceColumn] using synth_pairing (Z.X * V) 1 (q ∘ some)
  rw [newtonMatrix, add_mulVec, smul_mulVec, rankOne_mulVec]
  funext j
  cases j with
  | some i =>
    simp only [Pi.add_apply, core_some, Pi.smul_apply, smul_eq_mul, constraints, ha]
    simp only [sandwich, adjoint]
    ring
  | none =>
    simp only [Pi.add_apply, core_none, Pi.smul_apply, smul_eq_mul, constraints,
      update_matrix V Z q hX, trace_add, ht, trace_smul, frobSq, hX]
    simp only [sandwich, adjoint]
    ring

def dual (V : Sq ι) (μ : ℝ) (q : Option ι → ℝ) : Block ι :=
  let A := adjoint V q
  { A with z := μ + A.z }

def displacement (Z S : Block ι) : Block ι :=
  let D := sandwich Z S
  ⟨Z.X - D.X, Z.z - D.z, Z.s - D.s⟩

/-- `Z - Z (μ C_z + L* q) Z`, before imposing tangency. -/
def direction (V : Sq ι) (Z : Block ι) (μ : ℝ) (q : Option ι → ℝ) : Block ι :=
  displacement Z (dual V μ q)

theorem direction_eq (V : Sq ι) (Z : Block ι) (μ : ℝ) (q : Option ι → ℝ)
    (hX : Z.Xᵀ = Z.X) :
    direction V Z μ q =
      ⟨Z.X - (synth (Z.X * V) (q ∘ some) + q none • (Z.X * Z.X)),
       Z.z - Z.z ^ 2 * (μ - q ⬝ᵥ coeff V), Z.s - Z.s ^ 2 * q none⟩ := by
  apply Block.ext
  · exact congrArg (Z.X - ·) (update_matrix V Z q hX)
  · simp only [direction, displacement, sandwich, dual, adjoint, sub_eq_add_neg]
  · rfl

omit [DecidableEq ι] in
theorem tangent_iff (V : Sq ι) (D : Block ι) :
    constraints V D = 0 ↔ moments V D.X = D.z • (Vᵀ * V).diag ∧
      D.X.trace + D.s = (Fintype.card ι + (1 : ℝ)) * D.z := by
  constructor
  · intro h
    exact ⟨funext fun i => sub_eq_zero.mp (congrFun h (some i)),
      (sub_eq_zero.mp (congrFun h none)).trans (mul_comm _ _)⟩
  · rintro ⟨hm, ht⟩
    funext i
    cases i with
    | none => exact sub_eq_zero.mpr (ht.trans (mul_comm _ _))
    | some i => exact sub_eq_zero.mpr (congrFun hm i)

theorem reduced_iff (V : Sq ι) (Z : Block ι) (μ : ℝ) (q : Option ι → ℝ)
    (hX : Z.Xᵀ = Z.X) (hZ : constraints V Z = rhs) :
    constraints V (direction V Z μ q) = 0 ↔ newtonMatrix V Z *ᵥ q = newtonRhs V Z μ := by
  have he : constraints V (direction V Z μ q) = newtonRhs V Z μ - newtonMatrix V Z *ᵥ q := by
    rw [newtonMatrix_mulVec V Z q hX, newtonRhs, ← hZ]
    funext j
    cases j <;>
      simp only [constraints, direction, displacement, dual, sandwich, moments, Matrix.mul_sub, Matrix.sub_mul,
        diag_apply, Matrix.sub_apply, trace_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] <;> ring
  rw [he, sub_eq_zero, eq_comm]

private theorem sandwich_trace {X A : Sq ι} (hX : X.PosDef) (hA : Aᵀ = A) :
    0 ≤ (A * (X * A * X)).trace ∧ ((A * (X * A * X)).trace = 0 → A = 0) := by
  obtain ⟨R, hR, hr⟩ := factor_of_posDef hX
  have hw : (whiten R A)ᵀ = whiten R A := by simp [whiten, hA, Matrix.mul_assoc]
  have ht : frobSq (whiten R A) = (A * (X * A * X)).trace := by
    rw [frobSq, hw, show whiten R A * whiten R A = R * (A * ((Rᵀ * R) * A)) * Rᵀ by
      simp only [whiten, Matrix.mul_assoc]]
    rw [trace_mul_cycle, hr, trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  rw [← ht]
  refine ⟨frobSq_nonneg _, fun he => ?_⟩
  rw [← unwhiten_whiten hR A, frobSq_zero.mp he]
  simp [whiten]

private theorem adjoint_ne_zero {V : Sq ι} (hV : IsUnit V)
    {q : Option ι → ℝ} (hq : q ≠ 0) (hs : (adjoint V q).s = 0) :
    (adjoint V q).X ≠ 0 := by
  change q none = 0 at hs
  intro he
  simp only [adjoint, hs, zero_smul, add_zero, synth] at he
  have hd : diagonal (q ∘ some) = 0 := by
    have hVt : IsUnit Vᵀ := by simpa using hV
    apply hV.mul_left_cancel
    apply hVt.mul_right_cancel
    rw [he, mul_zero, zero_mul]
  apply hq
  funext i
  cases i with
  | none => exact hs
  | some j => simpa using congrArg (fun M : Sq ι => M j j) hd

omit [DecidableEq ι] in
theorem newtonMatrix_symm (V : Sq ι) (Z : Block ι) (hX : Z.Xᵀ = Z.X) :
    (newtonMatrix V Z).IsHermitian := by
  have h : (Vᵀ * Z.X * V)ᵀ = Vᵀ * Z.X * V := by simp [hX, Matrix.mul_assoc]
  apply isHermitian_iff_isSymm.mpr
  unfold IsSymm newtonMatrix
  rw [transpose_add, transpose_smul]
  congr 1
  · ext i j
    cases i <;> cases j <;> try rfl
    exact congrArg (fun t : ℝ => t ^ 2) (Matrix.ext_iff.mpr h _ _)
  · ext i j
    simp only [Matrix.smul_apply, transpose_apply, vecMulVec_apply]
    rw [mul_comm (coeff V j) (coeff V i)]

theorem newtonMatrix_posDef {V : Sq ι} {Z : Block ι} (hV : IsUnit V)
    (hX : Z.X.PosDef) (hs : Z.s ≠ 0) : (newtonMatrix V Z).PosDef := by
  have hx := (isHermitian_iff_isSymm.mp hX.isHermitian).eq
  apply PosDef.of_dotProduct_mulVec_pos (newtonMatrix_symm V Z hx)
  intro q hq
  rw [star_trivial, newtonMatrix_mulVec V Z q hx, adjoint_identity]
  let A := adjoint V q
  have ha : A.Xᵀ = A.X := by simp [A, adjoint, synth_symm]
  obtain ⟨hn, hz⟩ := sandwich_trace hX ha
  change 0 < (A.X * (Z.X * A.X * Z.X)).trace + A.z * (Z.z ^ 2 * A.z) +
    A.s * (Z.s ^ 2 * A.s)
  rw [show A.z * (Z.z ^ 2 * A.z) = (Z.z * A.z) ^ 2 by ring,
    show A.s * (Z.s ^ 2 * A.s) = (Z.s * A.s) ^ 2 by ring]
  by_cases h : A.s = 0
  · have hp := lt_of_le_of_ne' hn (mt hz (adjoint_ne_zero hV hq h))
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp (sq_nonneg _)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (add_nonneg hn (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero hs h))

/-- Every interior point of (3) has a unique tangent Newton multiplier for any
weight. Its matrix step uses `update_matrix`, not a solve on pairs of indices. -/
theorem unique_newton_multiplier {V : Sq ι} {Z : Block ι} (hV : IsUnit V)
    (hX : Z.X.PosDef) (hs : 0 < Z.s) (hZ : constraints V Z = rhs) (μ : ℝ) :
    ∃! q, constraints V (direction V Z μ q) = 0 := by
  have hx := (isHermitian_iff_isSymm.mp hX.isHermitian).eq
  simp only [reduced_iff V Z μ _ hx hZ]
  exact unique_solve (newtonMatrix_posDef hV hX hs.ne') _

/-- Equation (4) and its exact equivalence to the tangent equations, written
entirely with matrix operations. `none` indexes the last row and column. -/
theorem bordered_newton {V X : Matrix ι ι ℝ} {z s : ℝ} (μ : ℝ)
    (hV : IsUnit V) (hX : X.PosDef) (hs : 0 < s)
    (hm : (Vᵀ * (X - z • 1) * V).diag = 1)
    (ht : X.trace + s = 4 + (Fintype.card ι + (1 : ℝ)) * z) :
    let c := fun i : Option ι => i.elim (Fintype.card ι + (1 : ℝ)) (Vᵀ * V).diag
    let G := Vᵀ * X * V
    let g := ((X * V)ᵀ * (X * V)).diag
    let H : Matrix (Option ι) (Option ι) ℝ :=
      (of fun i j => i.elim (j.elim ((Xᵀ * X).trace + s ^ 2) g)
        (fun a => j.elim (g a) (fun b => G a b ^ 2))) + z ^ 2 • vecMulVec c c
    let b := (fun i : Option ι => i.elim 4 (fun _ => (1 : ℝ))) + (μ * z ^ 2) • c
    H.PosDef ∧ (∃! q, H *ᵥ q = b) ∧ ∀ q : Option ι → ℝ,
      let dX := X - (X * V * diagonal (q ∘ some) * (X * V)ᵀ + q none • (X * X))
      let dz := z - z ^ 2 * (μ - q ⬝ᵥ c)
      let ds := s - s ^ 2 * q none
      H *ᵥ q = b ↔ (Vᵀ * dX * V).diag = dz • (Vᵀ * V).diag ∧
        dX.trace + ds = (Fintype.card ι + (1 : ℝ)) * dz := by
  intro c G g H b
  let Z : Block ι := ⟨X, z, s⟩
  have hc : c = coeff V := by funext i; cases i <;> rfl
  have hH : H = newtonMatrix V Z := by
    unfold H newtonMatrix
    rw [hc]
    congr 1
    ext i j
    cases i <;> cases j <;> rfl
  have hb : b = newtonRhs V Z μ := by
    unfold b newtonRhs
    rw [hc]
    congr 1
    funext i
    cases i <;> rfl
  have hp := newtonMatrix_posDef (Z := Z) hV hX hs.ne'
  have hx := (isHermitian_iff_isSymm.mp hX.isHermitian).eq
  have hZ : constraints V Z = rhs := (constraints_iff V X z s).mpr ⟨hm, ht⟩
  rw [hH, hb, hc]
  refine ⟨hp, unique_solve hp _, fun q => ?_⟩
  rw [← reduced_iff V Z μ q hx hZ, tangent_iff, direction_eq V Z μ q hx]
  rfl

/-! ### Short-path invariant

The trace of `(I - X S)²` is the squared Frobenius norm of the symmetric
scaled residual. Working with traces avoids selecting compatible square roots
at successive steps. -/

open Real

omit [DecidableEq ι] in
theorem frob_cauchy (A B : Sq ι) : (Aᵀ * B).trace ^ 2 ≤ frobSq A * frobSq B := by
  rw [frobSq_eq, frobSq_eq]
  simpa only [trace, diag_apply, mul_apply, transpose_apply, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι × ι => A i.2 i.1) (fun i : ι × ι => B i.2 i.1)

omit [DecidableEq ι] in
theorem frobSq_mul (A B : Sq ι) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  rw [frobSq_eq, frobSq_eq, frobSq_eq]
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A j k ^ 2) * ∑ k, B k i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq _ (A j) (fun k => B k i)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k => A j k ^ 2)]

theorem trace_sq_le (A : Sq ι) : A.trace ^ 2 ≤ Fintype.card ι * frobSq A := by
  simpa [frobSq] using frob_cauchy 1 A

theorem shift_posDef {A : Sq ι} (hA : Aᵀ = A) {z : ℝ} (hz : 0 < z)
    (ha : frobSq A < z ^ 2) : (A + z • 1).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (show (A + z • 1)ᵀ = A + z • 1 by simp [hA]))
  intro u hu
  have hn : 0 < u ⬝ᵥ u := lt_of_le_of_ne' (normSq_nonneg _) (mt dotProduct_self_eq_zero.mp hu)
  have h := (frob_cauchy A (vecMulVec u u)).trans_lt
    (mul_lt_mul_of_pos_right ha (by rw [frobSq_rankOne, trace_vecMulVec]; positivity))
  rw [hA, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (A *ᵥ u), frobSq_rankOne,
    trace_vecMulVec, ← mul_pow] at h
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [(abs_lt_of_sq_lt_sq' h (mul_pos hz hn).le).1]

theorem whiten_posDef {R : Sq ι} (hR : IsUnit R) (A : Sq ι) :
    (whiten R A).PosDef ↔ A.PosDef := by
  simpa only [whiten, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.IsUnit.posDef_star_right_conjugate_iff (x := A) hR

private theorem whiten_shift {R : Sq ι} (hR : IsUnit R) (z : ℝ) (T : Sq ι) :
    whiten R (T + z • (R⁻¹ * (R⁻¹)ᵀ)) = whiten R T + z • 1 := by
  have hi : whiten R (R⁻¹ * (R⁻¹)ᵀ) = 1 := by simpa [whiten] using whiten_unwhiten hR 1
  unfold whiten at *
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hi]

/-- In unwhitened coordinates the shift is anisotropic. This equivalence
does not identify feasibility of the relaxation with a discrete word. -/
theorem unscaled_feasibility_iff {R : Sq ι} (hR : IsUnit R) (z : ℝ) :
    (∃ X, Certificate (frame R) X z) ↔ 0 < z ∧ z ≤ shiftCap ι ∧
      ∃ T : Sq ι, T.diag = 1 ∧ (T + z • (R⁻¹ * (R⁻¹)ᵀ)).PosDef ∧
        (whiten R T).trace ≤ 4 + z := by
  constructor
  · rintro ⟨X, hX⟩
    let T := whiten R⁻¹ (X - z • 1)
    have ht : whiten R T + z • 1 = X := by rw [show T = _ from rfl, whiten_unwhiten hR,
      sub_add_cancel]
    rw [← ht, shifted_moment_iff hR] at hX
    exact ⟨hX.2.1, hX.2.2.1, T, hX.2.2.2.1, (whiten_posDef hR _).mp
      (by rw [whiten_shift hR]; exact hX.1), hX.2.2.2.2⟩
  · rintro ⟨hz, hc, T, hd, hp, ht⟩
    refine ⟨_, (shifted_moment_iff hR T z).mpr ⟨?_, hz, hc, hd, ht⟩⟩
    rw [← whiten_shift hR, whiten_posDef hR]
    exact hp

/-- Equation (2) for the pinned dimensions. For any factor in (1), the
perturbation on the original moment matrix is `z` times the inverse Gram. -/
theorem pinned_feasibility_iff {n : ℕ} (hn : 3 ≤ n)
    {R : Matrix (Option (Fin (n - 3))) (Option (Fin (n - 3))) ℝ}
    (hR : IsUnit R) (z : ℝ) :
    (∃ X : Matrix (Option (Fin (n - 3))) (Option (Fin (n - 3))) ℝ,
      X.PosDef ∧ 0 < z ∧ z ≤ 1 / ((n : ℝ) - 2) ∧
      (R⁻¹ * (X - z • 1) * (R⁻¹)ᵀ).diag = 1 ∧ X.trace ≤ 4 + ((n : ℝ) - 1) * z) ↔
      0 < z ∧ z ≤ 1 / ((n : ℝ) - 2) ∧
      ∃ T : Matrix (Option (Fin (n - 3))) (Option (Fin (n - 3))) ℝ,
        T.diag = 1 ∧ (T + z • (Rᵀ * R)⁻¹).PosDef ∧ (Rᵀ * R * T).trace ≤ 4 + z := by
  have hc : (Fintype.card (Option (Fin (n - 3))) : ℝ) + 1 = n - 1 := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  have he (T) : (whiten R T).trace = (Rᵀ * R * T).trace := trace_mul_cycle _ _ _
  simpa only [Certificate, (dimensions hn).1, hc, moments, frame, transpose_transpose,
    he, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv] using unscaled_feasibility_iff hR z

/-- The entire feasibility test (1)–(2) in the original coordinates. The
last diagonal entry contributes one to the trace, leaving `3 + 1/(n-2)`.
The perturbation is the inverse Gram, not an isotropic shift of `T`. -/
theorem trial_feasibility_iff {n : ℕ} (hn : 3 ≤ n)
    {B : Matrix (Fin n) (Fin (n - 3)) ℝ} {y : Fin n → ℝ} {a : Fin (n - 3) → ℝ}
    {r k : ℝ} (hk : 0 < k) {R : Sq (Option (Fin (n - 3)))}
    (hR : Rᵀ * R = trialGram B y a r k) :
    (∃ X z, Certificate (frame R) X z) ↔
      let c := 1 / ((n : ℝ) - 2)
      let C := appendMinus B y
      let D := appendMinus (1 : Sq (Fin (n - 3))) a
      ∃ T : Sq (Option (Fin (n - 3))), T.diag = 1 ∧
        (T + c • (trialGram B y a r k)⁻¹).PosDef ∧
        (C * T * Cᵀ).trace / r ^ 2 + (D * T * Dᵀ).trace / (4 * k) ≤ 3 + c := by
  have hu := isUnit_of_factor (trialGram_posDef B y a hk) hR
  have hc : 0 < 1 / ((n : ℝ) - 2) := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  rw [feasible_iff_at_cap, unscaled_feasibility_iff hu, (dimensions hn).1]
  simp only [hc, le_refl, true_and, ← hR, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  refine exists_congr fun T => and_congr_right fun hd => and_congr_right fun _ => ?_
  have ht : T none none = 1 := congrFun hd none
  rw [trial_trace hR, ht]
  constructor <;> intro h <;> linarith

/-- Scaling from physical units to normalized units preserves feasibility
at *each* shift, even if the two factorizations use different frames. -/
theorem rescaled_trial_iff {B : Matrix m p ℝ} {y : m → ℝ} {a : p → ℝ}
    {r k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) {R S : Sq (Option p)}
    (hR : Rᵀ * R = trialGram B y a r k)
    (hS : Sᵀ * S = trialGram (t • B) (t • y) a (t * r) k) (z : ℝ) :
    (∃ X, Certificate (frame S) X z) ↔ ∃ X, Certificate (frame R) X z := by
  rw [trialGram_rescale _ _ _ _ _ ht] at hS
  have hp := trialGram_posDef B y a (r := r) hk
  have hi : S⁻¹ * (S⁻¹)ᵀ = R⁻¹ * (R⁻¹)ᵀ := by
    simpa only [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv] using
      congrArg Inv.inv (hS.trans hR.symm)
  have he (T : Sq (Option p)) : (whiten S T).trace = (whiten R T).trace := by
    rw [whiten, whiten, trace_mul_cycle, trace_mul_cycle R, hR, hS]
  rw [unscaled_feasibility_iff (isUnit_of_factor hp hS),
    unscaled_feasibility_iff (isUnit_of_factor hp hR), hi]
  simp only [he]

/-- A pointwise version of (1)--(2) in matrix notation. The factor on the
left uses physical residual units. The right side has neither `ρ` nor a
free shift, and keeps the same moment `T`, including on the trace boundary. -/
theorem scaled_moment_iff {n : ℕ} (hn : 3 ≤ n)
    (B : Matrix (Fin n) (Fin (n - 3)) ℝ) (y : Fin n → ℝ) (a : Fin (n - 3) → ℝ)
    (r : ℝ) {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (R T : Matrix (Option (Fin (n - 3))) (Option (Fin (n - 3))) ℝ) :
    let C := of fun i (j : Option (Fin (n - 3))) => j.elim (-y i) (B i)
    let D := of fun i (j : Option (Fin (n - 3))) =>
      j.elim (-a i) ((1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) i)
    let e : Option (Fin (n - 3)) → ℝ := Pi.single none 1
    let P := (r ^ 2)⁻¹ • (Cᵀ * C) + (4 * k)⁻¹ • (Dᵀ * D) + vecMulVec e e
    let c := 1 / ((n : ℝ) - 2)
    Rᵀ * R = ((√ρ * r) ^ 2)⁻¹ • ((√ρ • C)ᵀ * (√ρ • C)) +
      (4 * k)⁻¹ • (Dᵀ * D) + vecMulVec e e →
    ((∃ z : ℝ, 0 < z ∧ z ≤ c ∧ T.diag = 1 ∧ (R * T * Rᵀ + z • 1).PosDef ∧
        (R * T * Rᵀ + z • 1).trace ≤ 4 + ((n : ℝ) - 1) * z) ↔
      T.diag = 1 ∧ (T + c • P⁻¹).PosDef ∧
        (C * T * Cᵀ).trace / r ^ 2 + (D * T * Dᵀ).trace / (4 * k) ≤ 3 + c) := by
  intro C D e P c hR
  have hC : C = appendMinus B y := by ext i j; cases j <;> rfl
  have hD : D = appendMinus 1 a := by ext i j; cases j <;> rfl
  have hp : P = trialGram B y a r k := by unfold P; rw [hC, hD]; rfl
  have hg : Rᵀ * R = trialGram B y a r k := by
    have h : √ρ • C = appendMinus (√ρ • B) (√ρ • y) := by
      rw [hC]
      ext i j
      cases j <;> simp [appendMinus]
    rw [hR, h, hD, ← trialGram_rescale B y a r k (Real.sqrt_pos.mpr hρ).ne']
    rfl
  have hu := isUnit_of_factor (trialGram_posDef B y a hk) hg
  have hpos : (T + c • P⁻¹).PosDef ↔ (R * T * Rᵀ + c • 1).PosDef := by
    rw [hp, ← hg, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      ← whiten_posDef hu, whiten_shift hu]
    rfl
  have hc : 0 < c := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_pos.mpr (by linarith)
  have hdim : (Fintype.card (Option (Fin (n - 3))) : ℝ) = n - 2 := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  have htr := trial_trace hg T
  rw [← hC, ← hD, whiten] at htr
  simp only [hpos, trace_add, trace_smul, trace_one, smul_eq_mul, hdim, htr]
  constructor
  · rintro ⟨z, _, hz, hd, hx, ht⟩
    have he : T none none = 1 := congrFun hd none
    refine ⟨hd, ?_, by linarith⟩
    have := hx.add_posSemidef (PosSemidef.one.smul (sub_nonneg.mpr hz))
    rwa [add_assoc, ← add_smul, add_sub_cancel] at this
  · rintro ⟨hd, hx, ht⟩
    have he : T none none = 1 := congrFun hd none
    exact ⟨c, hc, le_rfl, hd, hx, by linarith⟩

def barrier (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι + (2 : ℝ)

def residualSq (Z S : Block ι) : ℝ :=
  ((1 - Z.X * S.X) ^ 2).trace + (1 - Z.z * S.z) ^ 2 + (1 - Z.s * S.s) ^ 2

def residualTrace (Z S : Block ι) : ℝ :=
  (1 - Z.X * S.X).trace + (1 - Z.z * S.z) + (1 - Z.s * S.s)

def afterStep (Z S : Block ι) : Block ι :=
  let D := displacement Z S
  ⟨Z.X + D.X, Z.z + D.z, Z.s + D.s⟩

def Positive (Z : Block ι) : Prop := Z.X.PosDef ∧ 0 < Z.z ∧ 0 < Z.s

def Centered (V : Sq ι) (μ : ℝ) (Z : Block ι) : Prop :=
  Positive Z ∧ constraints V Z = rhs ∧
    ∃ q, residualSq Z (dual V μ q) ≤ (2 / 25) ^ 2

theorem dual_symm (V : Sq ι) (μ : ℝ) (q : Option ι → ℝ) :
    (dual V μ q).Xᵀ = (dual V μ q).X := by simp [dual, adjoint, synth_symm]

private theorem residual_similarity {R X : Sq ι} (hR : IsUnit R) (hr : Rᵀ * R = X)
    (A : Sq ι) (k : ℕ) :
    ((1 - X * A) ^ k).trace = ((1 - whiten R A) ^ k).trace := by
  have he : (1 - X * A) * Rᵀ = Rᵀ * (1 - whiten R A) := by
    simp [whiten, ← hr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hp : (1 - X * A) ^ k * Rᵀ = Rᵀ * (1 - whiten R A) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, he, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have ht := (isUnit_iff_isUnit_det Rᵀ).mp (by simpa using hR)
  rw [← Rᵀ.mul_nonsing_inv_cancel_right ((1 - X * A) ^ k) ht, hp,
    trace_mul_cycle, Rᵀ.nonsing_inv_mul ht, one_mul]

private theorem error_symm (R : Sq ι) {A : Sq ι} (hA : Aᵀ = A) :
    (1 - whiten R A)ᵀ = 1 - whiten R A := by simp [whiten, hA, Matrix.mul_assoc]

theorem residual_factored {R : Sq ι} {Z S : Block ι} (hR : IsUnit R) (hr : Rᵀ * R = Z.X)
    (hs : S.Xᵀ = S.X) :
    residualSq Z S = frobSq (1 - whiten R S.X) +
      (1 - Z.z * S.z) ^ 2 + (1 - Z.s * S.s) ^ 2 := by
  rw [residualSq, residual_similarity hR hr, frobSq, error_symm R hs, sq]

private theorem offset_sq (E : Sq ι) (u : ℝ) :
    0 ≤ frobSq E - 2 * u * E.trace + Fintype.card ι * u ^ 2 := by
  have h := frobSq_nonneg (E - u • 1)
  simp only [frobSq, transpose_sub, transpose_smul, transpose_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, trace_sub, trace_smul,
    trace_transpose, trace_one, smul_eq_mul] at h
  unfold frobSq
  linarith

theorem residualTrace_bound {Z S : Block ι} (hX : Z.X.PosDef) (hs : S.Xᵀ = S.X) :
    residualTrace Z S ^ 2 ≤ barrier ι * residualSq Z S := by
  obtain ⟨R, hR, hr⟩ := factor_of_posDef hX
  have ht := residual_similarity hR hr S.X 1
  simp only [pow_one] at ht
  rw [residualTrace, ht, residual_factored hR hr hs, barrier]
  let E := 1 - whiten R S.X
  let u := 1 - Z.z * S.z
  let v := 1 - Z.s * S.s
  nlinarith only [trace_sq_le E, offset_sq E u, offset_sq E v, sq_nonneg (u - v)]

private theorem scalar_positive {z a : ℝ} (hz : 0 < z) (he : (1 - z * a) ^ 2 < 1) :
    0 < a ∧ 0 < z + (z - z ^ 2 * a) := by
  obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq'
    (show (1 - z * a) ^ 2 < (1 : ℝ) ^ 2 by simpa using he) zero_le_one
  refine ⟨pos_of_mul_pos_right (by linarith : 0 < z * a) hz.le, ?_⟩
  nlinarith [mul_pos hz (show 0 < 2 - z * a by linarith)]

theorem step_positive {Z S : Block ι} (hz : Positive Z) (hs : S.Xᵀ = S.X)
    (he : residualSq Z S < 1) : Positive S ∧ Positive (afterStep Z S) := by
  obtain ⟨R, hR, hr⟩ := factor_of_posDef hz.1
  rw [residual_factored hR hr hs] at he
  let E := 1 - whiten R S.X
  have hE : frobSq E < (1 : ℝ) ^ 2 := by
    unfold E
    linarith [sq_nonneg (1 - Z.z * S.z), sq_nonneg (1 - Z.s * S.s)]
  have hsym : Eᵀ = E := error_symm R hs
  have ha : (whiten R S.X).PosDef := by
    have hneg : frobSq (-E) < (1 : ℝ) ^ 2 := by simpa [frobSq] using hE
    have h := shift_posDef (show (-E)ᵀ = -E by simp [hsym]) zero_lt_one hneg
    simpa [E, neg_sub] using h
  have hb : (afterStep Z S).X.PosDef := by
    have hrt : IsUnit Rᵀ := by simpa using hR
    have h : (afterStep Z S).X = whiten Rᵀ (E + (1 : ℝ) • 1) := by
      simp [afterStep, displacement, sandwich, E, whiten, ← hr, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, add_comm]
    rw [h, whiten_posDef hrt]
    exact shift_posDef hsym zero_lt_one hE
  have h₁ := scalar_positive (a := S.z) hz.2.1 (by
    linarith [frobSq_nonneg (1 - whiten R S.X), sq_nonneg (1 - Z.s * S.s)])
  have h₂ := scalar_positive (a := S.s) hz.2.2 (by
    linarith [frobSq_nonneg (1 - whiten R S.X), sq_nonneg (1 - Z.z * S.z)])
  exact ⟨⟨(whiten_posDef hR _).mp ha, h₁.1, h₂.1⟩, hb, h₁.2, h₂.2⟩

/-- Reuse the same dual multiplier. The new residual is the square of
the old one up to similarity, hence its squared norm drops quadratically. -/
theorem residual_after_step {Z S : Block ι} (hX : Z.X.PosDef) (hs : S.Xᵀ = S.X) :
    residualSq (afterStep Z S) S ≤ residualSq Z S ^ 2 := by
  obtain ⟨R, hR, hr⟩ := factor_of_posDef hX
  let E := 1 - whiten R S.X
  have hE : Eᵀ = E := error_symm R hs
  have hm : 1 - (afterStep Z S).X * S.X = (1 - Z.X * S.X) ^ 2 := by
    simp only [afterStep, displacement, sandwich]
    noncomm_ring
  have ht : ((1 - (afterStep Z S).X * S.X) ^ 2).trace = frobSq (E * E) := by
    rw [hm, ← pow_mul, residual_similarity hR hr, frobSq, transpose_mul, hE, pow_mul, sq, sq]
  have hu : 1 - (afterStep Z S).z * S.z = (1 - Z.z * S.z) ^ 2 := by
    simp only [afterStep, displacement, sandwich]; ring
  have hv : 1 - (afterStep Z S).s * S.s = (1 - Z.s * S.s) ^ 2 := by
    simp only [afterStep, displacement, sandwich]; ring
  rw [residual_factored hR hr hs, residualSq, ht, hu, hv]
  let u := (1 - Z.z * S.z) ^ 2
  let v := (1 - Z.s * S.s) ^ 2
  have h₁ : 0 ≤ u := sq_nonneg _
  have h₂ : 0 ≤ v := sq_nonneg _
  have h₃ := frobSq_nonneg E
  nlinarith only [frobSq_mul E E, mul_nonneg h₁ h₂, mul_nonneg h₃ h₁, mul_nonneg h₃ h₂]

theorem dual_pairing (V : Sq ι) (μ : ℝ) (q : Option ι → ℝ) (Y : Block ι) :
    ((dual V μ q).X * Y.X).trace + (dual V μ q).z * Y.z + (dual V μ q).s * Y.s =
      μ * Y.z + q ⬝ᵥ constraints V Y := by
  rw [adjoint_identity]
  simp only [dual]
  ring

private theorem trace_quadratic (X A : Sq ι) :
    ((1 - X * A) ^ 2).trace =
      Fintype.card ι - 2 * (A * X).trace + (A * (X * (A * X))).trace := by
  simp only [sq, Matrix.sub_mul, Matrix.mul_sub, mul_one, one_mul, trace_sub, trace_one,
    Matrix.mul_assoc]
  rw [trace_mul_comm X A, trace_mul_comm X (A * (X * A)), Matrix.mul_assoc, Matrix.mul_assoc]
  ring

private theorem trace_difference (X A B : Sq ι) :
    ((1 - X * B) ^ 2).trace = ((1 - X * A) ^ 2).trace -
      2 * ((B - A) * (X - X * A * X)).trace + ((B - A) * (X * (B - A) * X)).trace := by
  have he := trace_mul_comm (A * X) (B * X)
  simp only [trace_quadratic, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at *
  linarith

/-- Orthogonality to the affine normals makes the constrained Newton
multiplier the minimum residual multiplier. -/
theorem tangent_minimizes {V : Sq ι} {Z : Block ι} {μ : ℝ} {q : Option ι → ℝ}
    (hx : Z.X.PosDef) (ht : constraints V (direction V Z μ q) = 0) (p : Option ι → ℝ) :
    residualSq Z (dual V μ q) ≤ residualSq Z (dual V μ p) := by
  let A := dual V μ q
  let B := dual V μ p
  let D := direction V Z μ q
  have ho : ((B.X - A.X) * D.X).trace + (B.z - A.z) * D.z + (B.s - A.s) * D.s = 0 := by
    have h₁ := dual_pairing V μ p D
    have h₂ := dual_pairing V μ q D
    change constraints V D = 0 at ht
    rw [ht, dotProduct_zero] at h₁ h₂
    rw [Matrix.sub_mul, trace_sub]
    linarith
  have hsym : (B.X - A.X)ᵀ = B.X - A.X := by simp [B, A, dual_symm]
  have hn := (sandwich_trace hx hsym).1
  change ((B.X - A.X) * (Z.X - Z.X * A.X * Z.X)).trace +
    (B.z - A.z) * (Z.z - Z.z ^ 2 * A.z) + (B.s - A.s) * (Z.s - Z.s ^ 2 * A.s) = 0 at ho
  change residualSq Z A ≤ residualSq Z B
  rw [residualSq, residualSq, trace_difference Z.X A.X B.X]
  nlinarith only [ho, hn, sq_nonneg (Z.z * (B.z - A.z)), sq_nonneg (Z.s * (B.s - A.s))]

def increment (ι : Type*) [Fintype ι] : ℝ := 3 / (20 * √(barrier ι))

private theorem dual_scale (V : Sq ι) (μ t : ℝ) (p : Option ι → ℝ) :
    dual V (t * μ) (t • p) =
      ⟨t • (dual V μ p).X, t * (dual V μ p).z, t * (dual V μ p).s⟩ := by
  apply Block.ext
  · rw [dual, dual, adjoint, adjoint]
    simp only [synth, show (t • p) ∘ some = t • (p ∘ some) from rfl, diagonal_smul,
      Matrix.mul_smul, Matrix.smul_mul, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul]
  · simp only [dual, adjoint, smul_dotProduct, smul_eq_mul]
    ring
  · rfl

private theorem residual_scaling (Z S : Block ι) (a : ℝ) :
    residualSq Z ⟨(1 + a) • S.X, (1 + a) * S.z, (1 + a) * S.s⟩ =
      (1 + a) ^ 2 * residualSq Z S - 2 * a * (1 + a) * residualTrace Z S +
        a ^ 2 * barrier ι := by
  simp only [residualSq, residualTrace, barrier, Matrix.mul_smul, sq, Matrix.mul_sub,
    Matrix.sub_mul, one_mul, mul_one, Matrix.smul_mul, trace_sub, trace_one, trace_smul,
    smul_eq_mul]
  ring

theorem weight_increase {V : Sq ι} {Z : Block ι} {μ : ℝ} {p : Option ι → ℝ}
    (hx : Z.X.PosDef) (hp : residualSq Z (dual V μ p) ≤ (2 / 25) ^ 2) :
    residualSq Z (dual V ((1 + increment ι) * μ) ((1 + increment ι) • p)) ≤ (6 / 25) ^ 2 := by
  let a := increment ι
  let t := √(barrier ι)
  have hν : 2 ≤ barrier ι := by unfold barrier; simp
  have ht : 6 / 5 ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have hts : t ^ 2 = barrier ι := Real.sq_sqrt (by linarith)
  have ht0 : 0 < t := by linarith
  have ha : 0 < a := div_pos (by norm_num) (mul_pos (by norm_num) ht0)
  have he : a * t = 3 / 20 := by
    change 3 / (20 * t) * t = _
    field_simp
  have ha' : a ≤ 1 / 8 := by nlinarith
  have htrace : -(2 / 25 * t) ≤ residualTrace Z (dual V μ p) := by
    apply (abs_le_of_sq_le_sq' _ (by positivity : 0 ≤ 2 / 25 * t)).1
    rw [mul_pow, hts, mul_comm]
    exact (residualTrace_bound hx (dual_symm _ _ _)).trans
      (mul_le_mul_of_nonneg_left hp (by linarith))
  rw [dual_scale, residual_scaling]
  calc
    _ ≤ (1 + a) ^ 2 * (2 / 25) ^ 2 - 2 * a * (1 + a) * (-(2 / 25 * t)) +
        a ^ 2 * barrier ι := by
      exact add_le_add_left (sub_le_sub (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (mul_le_mul_of_nonneg_left htrace (by positivity))) _
    _ = ((1 + a) * (2 / 25) + a * t) ^ 2 := by rw [← hts]; ring
    _ ≤ _ := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      linarith

omit [DecidableEq ι] in
theorem after_constraints (V : Sq ι) (Z S : Block ι) :
    constraints V (afterStep Z S) = constraints V Z + constraints V (displacement Z S) := by
  funext i
  cases i <;> simp only [constraints, afterStep, moments, Matrix.mul_add, Matrix.add_mul,
    diag_apply, Matrix.add_apply, trace_add, Pi.add_apply] <;> ring

def multiplier (V : Sq ι) (Z : Block ι) (μ : ℝ) : Option ι → ℝ :=
  (newtonMatrix V Z)⁻¹ *ᵥ newtonRhs V Z μ

def newtonStep (V : Sq ι) (Z : Block ι) (μ : ℝ) : Block ι :=
  afterStep Z (dual V μ (multiplier V Z μ))

/-! ### The full primal Newton problem -/

/-- Hessian times the displacement plus the barrier gradient and normal.
Here `D` is a free matrix and two free scalars, not a pre-eliminated step. -/
def Stationary (V : Sq ι) (Z : Block ι) (μ : ℝ) (D : Block ι) (q : Option ι → ℝ) : Prop :=
  Z.X⁻¹ * D.X * Z.X⁻¹ + (dual V μ q).X = Z.X⁻¹ ∧
  D.z / Z.z ^ 2 + (dual V μ q).z = Z.z⁻¹ ∧
  D.s / Z.s ^ 2 + (dual V μ q).s = Z.s⁻¹

theorem stationary_iff (V : Sq ι) {Z : Block ι} (hZ : Positive Z)
    (μ : ℝ) (D : Block ι) (q : Option ι → ℝ) :
    Stationary V Z μ D q ↔ D = direction V Z μ q := by
  obtain ⟨hx, hz, hs⟩ := hZ
  have hu := (isUnit_iff_isUnit_det _).mp hx.isUnit
  have hd : Stationary V Z μ (direction V Z μ q) q := by
    simp only [Stationary, direction, displacement, sandwich]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_sub, Matrix.sub_mul, Z.X.nonsing_inv_mul hu,
        ← Matrix.mul_assoc Z.X⁻¹, ← Matrix.mul_assoc Z.X⁻¹, Z.X.nonsing_inv_mul hu,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc, Z.X.mul_nonsing_inv hu,
        Matrix.mul_one, sub_add_cancel]
    · field_simp
      ring
    · field_simp
      ring
  constructor
  · rintro ⟨hm, h₁, h₂⟩
    apply Block.ext
    · exact hx.inv.isUnit.mul_left_cancel
        (hx.inv.isUnit.mul_right_cancel (add_right_cancel (hm.trans hd.1.symm)))
    · exact (div_left_inj' (pow_ne_zero 2 hz.ne')).mp (add_right_cancel (h₁.trans hd.2.1.symm))
    · exact (div_left_inj' (pow_ne_zero 2 hs.ne')).mp (add_right_cancel (h₂.trans hd.2.2.symm))
  · rintro rfl
    exact hd

/-- Both directions of elimination, including the matrix stationarity
equation. `Option ι` has exactly `n - 1` elements by `dimensions`. -/
theorem newton_kkt_iff {V : Sq ι} {Z : Block ι} (hv : IsUnit V) (hz : Positive Z)
    (he : constraints V Z = rhs) (μ : ℝ) (D : Block ι) (q : Option ι → ℝ) :
    Stationary V Z μ D q ∧ constraints V D = 0 ↔
      D = direction V Z μ (multiplier V Z μ) ∧ q = multiplier V Z μ := by
  have hp := newtonMatrix_posDef hv hz.1 hz.2.2.ne'
  have hx := (isHermitian_iff_isSymm.mp hz.1.isHermitian).eq
  have hs : newtonMatrix V Z *ᵥ multiplier V Z μ = newtonRhs V Z μ := solve_spec hp _
  rw [stationary_iff V hz]
  constructor
  · rintro ⟨rfl, ht⟩
    rw [reduced_iff V Z μ q hx he] at ht
    have hq := hp.mulVec_injective (ht.trans hs.symm)
    exact ⟨by rw [hq], hq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, (reduced_iff V Z μ _ hx he).mpr hs⟩

/-- Twice the local quadratic of `μ z - log det X - log z - log s`, up
to an additive constant independent of the direction. -/
def quadratic (Z : Block ι) (μ : ℝ) (D : Block ι) : ℝ :=
  ((1 - Z.X⁻¹ * D.X) ^ 2).trace + (1 - Z.z⁻¹ * D.z) ^ 2 +
    (1 - Z.s⁻¹ * D.s) ^ 2 + 2 * μ * D.z

private theorem scalar_difference {x a b s : ℝ} (h : a / x ^ 2 + s = x⁻¹) :
    (1 - x⁻¹ * b) ^ 2 =
      (1 - x⁻¹ * a) ^ 2 - 2 * s * (b - a) + ((b - a) / x) ^ 2 := by
  rw [show s = x⁻¹ - a / x ^ 2 by linarith]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem quadratic_gap {V : Sq ι} {Z D E : Block ι} {μ : ℝ} {q : Option ι → ℝ}
    (h : Stationary V Z μ D q) (hd : constraints V D = 0) (he : constraints V E = 0) :
    quadratic Z μ E - quadratic Z μ D =
      ((E.X - D.X) * (Z.X⁻¹ * (E.X - D.X) * Z.X⁻¹)).trace +
        ((E.z - D.z) / Z.z) ^ 2 + ((E.s - D.s) / Z.s) ^ 2 := by
  have h₁ := dual_pairing V μ q D
  have h₂ := dual_pairing V μ q E
  rw [hd, dotProduct_zero] at h₁
  rw [he, dotProduct_zero] at h₂
  have hx : Z.X⁻¹ - Z.X⁻¹ * D.X * Z.X⁻¹ = (dual V μ q).X := by
    exact sub_eq_of_eq_add' h.1.symm
  rw [quadratic, quadratic, trace_difference _ D.X E.X, hx, trace_mul_comm (E.X - D.X),
    Matrix.mul_sub, trace_sub, scalar_difference h.2.1, scalar_difference h.2.2]
  linarith only [h₁, h₂]

/-- The reduced solve is the unique minimizer among *all* symmetric
tangent displacements, not only those given by the rank-one formula. -/
theorem newton_minimum {V : Sq ι} {Z : Block ι} (hv : IsUnit V) (hz : Positive Z)
    (he : constraints V Z = rhs) (μ : ℝ) :
    let D := direction V Z μ (multiplier V Z μ)
    D.Xᵀ = D.X ∧ constraints V D = 0 ∧ ∀ E : Block ι, E.Xᵀ = E.X → constraints V E = 0 →
      quadratic Z μ D ≤ quadratic Z μ E ∧ (quadratic Z μ D = quadratic Z μ E → E = D) := by
  intro D
  obtain ⟨hs, ht⟩ := (newton_kkt_iff hv hz he μ D (multiplier V Z μ)).mpr ⟨rfl, rfl⟩
  have hx := (isHermitian_iff_isSymm.mp hz.1.isHermitian).eq
  have hd : D.Xᵀ = D.X := by
    simp [D, direction_eq _ _ _ _ hx, synth_symm, hx]
  refine ⟨hd, ht, fun E hE hE' => ?_⟩
  have hg := quadratic_gap hs ht hE'
  obtain ⟨hm, hzero⟩ := sandwich_trace hz.1.inv
    (show (E.X - D.X)ᵀ = E.X - D.X by rw [transpose_sub, hE, hd])
  have h₁ := sq_nonneg ((E.z - D.z) / Z.z)
  have h₂ := sq_nonneg ((E.s - D.s) / Z.s)
  refine ⟨by linarith, fun heq => Block.ext (sub_eq_zero.mp (hzero (by linarith))) ?_ ?_⟩
  · have h : ((E.z - D.z) / Z.z) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp h)).resolve_right hz.2.1.ne')
  · have h : ((E.s - D.s) / Z.s) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp h)).resolve_right hz.2.2.ne')

section Derivatives

open scoped Matrix.Norms.Frobenius Topology

private theorem det_line (A : Sq ι) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let P := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det
  have he : (fun t : ℝ => (1 + t • A).det) = fun t => P.eval t := by
    funext t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [one_apply]
    rw [mul_comm t]
    split <;> simp
  rw [he]
  simpa only [P, Matrix.derivative_det_one_add_X_smul] using P.hasDerivAt 0

private theorem log_det_line (X D : Sq ι) (t : ℝ) (hu : IsUnit (X + t • D)) :
    HasDerivAt (fun r : ℝ => log (X + r • D).det) (((X + t • D)⁻¹ * D).trace) t := by
  let Y := X + t • D
  let A := Y⁻¹ * D
  have hy := (isUnit_iff_isUnit_det Y).mp hu
  have he (r : ℝ) : X + r • D = Y * (1 + (r - t) • A) := by
    rw [Matrix.mul_add, mul_one, Matrix.mul_smul, show A = _ from rfl, ← Matrix.mul_assoc,
      Y.mul_nonsing_inv hy, one_mul, sub_smul]
    unfold Y
    abel
  have hd : HasDerivAt (fun r : ℝ => (X + r • D).det) (Y.det * A.trace) t := by
    simp_rw [he, det_mul]
    have h := (det_line A).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
    rw [mul_one] at h
    exact h.const_mul _
  simpa only [Y, mul_div_cancel_left₀ _ hy.ne_zero] using hd.log hy.ne_zero

private theorem trace_inv_line {X : Sq ι} (hu : IsUnit X) (D : Sq ι) :
    HasDerivAt (fun t : ℝ => ((X + t • D)⁻¹ * D).trace) (-((X⁻¹ * D) ^ 2).trace) 0 := by
  have hd : HasDerivAt (fun t : ℝ => X + t • D) D 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add X
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have hr : HasDerivAt (fun t : ℝ => (X + t • D)⁻¹) (-(X⁻¹ * D * X⁻¹)) 0 := by
    simpa [Function.comp_def, nonsing_inv_eq_ringInverse, ← Ring.inverse_unit hu.unit,
      hu.unit_spec] using! hi.comp_hasDerivAt_of_eq 0 hd (by simp)
  let L := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have ht := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hr.mul_const D)
  change HasDerivAt _ ((-(X⁻¹ * D * X⁻¹)) * D).trace _ at ht
  rw [Matrix.neg_mul, trace_neg, Matrix.mul_assoc (X⁻¹ * D), ← sq] at ht
  exact ht

def barrierLine (Z : Block ι) (μ : ℝ) (D : Block ι) (t : ℝ) : ℝ :=
  μ * (Z.z + t * D.z) - log (Z.X + t • D.X).det - log (Z.z + t * D.z) - log (Z.s + t * D.s)

private theorem barrier_deriv (Z : Block ι) (μ : ℝ) (D : Block ι) (t : ℝ)
    (hx : IsUnit (Z.X + t • D.X)) (hz : Z.z + t * D.z ≠ 0) (hs : Z.s + t * D.s ≠ 0) :
    HasDerivAt (barrierLine Z μ D)
      (μ * D.z - ((Z.X + t • D.X)⁻¹ * D.X).trace -
        D.z / (Z.z + t * D.z) - D.s / (Z.s + t * D.s)) t := by
  have h (a b : ℝ) : HasDerivAt (fun r : ℝ => a + r * b) b t :=
    (hasDerivAt_mul_const b).const_add a
  exact ((((h _ _).const_mul μ).sub (log_det_line _ _ t hx)).sub
    ((h _ _).log hz)).sub ((h _ _).log hs)

/-- The quadratic minimized above is exactly the directional Taylor model
of the log-determinant barrier, including the two scalar blocks. -/
theorem quadratic_eq_derivatives {Z : Block ι} (hz : Positive Z) (μ : ℝ) (D : Block ι) :
    quadratic Z μ D = barrier ι + 2 * deriv (barrierLine Z μ D) 0 +
      deriv (deriv (barrierLine Z μ D)) 0 := by
  have hd := (barrier_deriv Z μ D 0 (by simpa using hz.1.isUnit)
    (by simpa using hz.2.1.ne') (by simpa using hz.2.2.ne')).deriv
  have h (a b : ℝ) (ha : 0 < a) :
      HasDerivAt (fun t : ℝ => b / (a + t * b)) (-(b ^ 2) / a ^ 2) 0 := by
    have hb : HasDerivAt (fun t : ℝ => a + t * b) b 0 := (hasDerivAt_mul_const b).const_add a
    simpa [sq] using (hasDerivAt_const (0 : ℝ) b).fun_div hb (by simpa using ha.ne')
  have h₂ : HasDerivAt (deriv (barrierLine Z μ D))
      (0 - -((Z.X⁻¹ * D.X) ^ 2).trace - -(D.z ^ 2) / Z.z ^ 2 - -(D.s ^ 2) / Z.s ^ 2) 0 := by
    refine ((((hasDerivAt_const 0 (μ * D.z)).sub (trace_inv_line hz.1.isUnit D.X)).sub
      (h _ D.z hz.2.1)).sub (h _ D.s hz.2.2)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => (Z.X + t • D.X).det) 0 := by fun_prop
    have he (a b : ℝ) (ha : 0 < a) : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * b ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => a + t * b) 0 by fun_prop).eventually_ne (by simpa using ha.ne')
    filter_upwards [hc.eventually_ne (by simpa using hz.1.det_pos.ne'),
      he _ D.z hz.2.1, he _ D.s hz.2.2] with t ht h₁ h₂
    exact (barrier_deriv Z μ D t ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
      h₁ h₂).deriv
  rw [h₂.deriv, hd]
  simp only [quadratic, barrier, zero_smul, zero_mul, add_zero, sq, Matrix.sub_mul,
    Matrix.mul_sub, one_mul, mul_one, trace_sub, trace_one, div_eq_mul_inv, mul_inv]
  ring

end Derivatives

private theorem newton_taylor {V : Sq ι} {Z : Block ι} (hv : IsUnit V) (hz : Positive Z)
    (he : constraints V Z = rhs) (μ : ℝ) :
    let D := direction V Z μ (multiplier V Z μ)
    let model := fun E => 2 * deriv (barrierLine Z μ E) 0 + deriv (deriv (barrierLine Z μ E)) 0
    D.Xᵀ = D.X ∧ constraints V D = 0 ∧
      ∀ E, E.Xᵀ = E.X → constraints V E = 0 → E ≠ D → model D < model E := by
  obtain ⟨hs, ht, hmin⟩ := newton_minimum hv hz he μ
  refine ⟨hs, ht, fun E hE htE hne => ?_⟩
  obtain ⟨hle, heq⟩ := hmin E hE htE
  have hlt := lt_of_le_of_ne hle (mt heq hne)
  rw [quadratic_eq_derivatives hz, quadratic_eq_derivatives hz, add_assoc, add_assoc] at hlt
  exact lt_of_add_lt_add_left hlt

/-- Equation (4) directly against the derivatives of the barrier. The
comparison is with every symmetric tangent triple, not merely with other
directions produced by elimination. The statement uses only Mathlib. -/
theorem bordered_newton_minimum {n : ℕ} (hn : Fintype.card ι + 2 = n)
    {V X : Matrix ι ι ℝ} {z s : ℝ} (μ : ℝ) (hV : IsUnit V) (hX : X.PosDef)
    (hz : 0 < z) (hs : 0 < s) (hm : (Vᵀ * (X - z • 1) * V).diag = 1)
    (ht : X.trace + s = 4 + (Fintype.card ι + (1 : ℝ)) * z) :
    let c := fun i : Option ι => i.elim (Fintype.card ι + (1 : ℝ)) (Vᵀ * V).diag
    let G := Vᵀ * X * V
    let g := ((X * V)ᵀ * (X * V)).diag
    let H : Matrix (Option ι) (Option ι) ℝ :=
      (of fun i j => i.elim (j.elim ((Xᵀ * X).trace + s ^ 2) g)
        (fun a => j.elim (g a) (fun b => G a b ^ 2))) + z ^ 2 • vecMulVec c c
    let b := (fun i : Option ι => i.elim 4 (fun _ => (1 : ℝ))) + (μ * z ^ 2) • c
    let tangent := fun (D : Matrix ι ι ℝ) (u v : ℝ) =>
      Dᵀ = D ∧ (Vᵀ * D * V).diag = u • (Vᵀ * V).diag ∧
        D.trace + v = (Fintype.card ι + (1 : ℝ)) * u
    let model := fun (D : Matrix ι ι ℝ) (u v : ℝ) =>
      let f := fun t : ℝ => μ * (z + t * u) - log (X + t • D).det - log (z + t * u) - log (s + t * v)
      2 * deriv f 0 + deriv (deriv f) 0
    Fintype.card (Option ι) = n - 1 ∧ H.PosDef ∧ (∃! q, H *ᵥ q = b) ∧
      ∀ q, H *ᵥ q = b →
        let dX := X - (X * V * diagonal (q ∘ some) * (X * V)ᵀ + q none • (X * X))
        let dz := z - z ^ 2 * (μ - q ⬝ᵥ c)
        let ds := s - s ^ 2 * q none
        tangent dX dz ds ∧ ∀ D u v, tangent D u v → (D, u, v) ≠ (dX, dz, ds) →
          model dX dz ds < model D u v := by
  intro c G g H b tangent model
  obtain ⟨hp, hu, he⟩ := bordered_newton μ hV hX hs hm ht
  refine ⟨by rw [Fintype.card_option]; omega, hp, hu, ?_⟩
  intro q hq dX dz ds
  let Z : Block ι := ⟨X, z, s⟩
  have hZ : Positive Z := ⟨hX, hz, hs⟩
  have hb : constraints V Z = rhs := (constraints_iff _ _ _ _).mpr ⟨hm, ht⟩
  have hc : coeff V = c := by funext i; cases i <;> rfl
  have hd : direction V Z μ q = ⟨dX, dz, ds⟩ := by
    rw [direction_eq V Z μ q (isHermitian_iff_isSymm.mp hX.isHermitian).eq, hc]
    rfl
  have htq : constraints V (direction V Z μ q) = 0 := by
    rw [hd, tangent_iff]
    exact (he q).mp hq
  have hq' := ((newton_kkt_iff hV hZ hb μ _ q).mp
    ⟨(stationary_iff V hZ μ _ q).mpr rfl, htq⟩).2
  have h := newton_taylor hV hZ hb μ
  dsimp only at h
  rw [← hq', hd] at h
  refine ⟨⟨h.1, (tangent_iff V _).mp h.2.1⟩, fun D u v hD hne => ?_⟩
  exact h.2.2 ⟨D, u, v⟩ hD.1 ((tangent_iff V _).mpr hD.2)
    (fun h => hne (congrArg (fun E => (E.X, E.z, E.s)) h))

theorem centered_step {V : Sq ι} {Z : Block ι} {μ : ℝ} (hV : IsUnit V)
    (hc : Centered V μ Z) :
    Centered V ((1 + increment ι) * μ) (newtonStep V Z ((1 + increment ι) * μ)) := by
  obtain ⟨hz, hZ, p, hp⟩ := hc
  let μ' := (1 + increment ι) * μ
  let q := multiplier V Z μ'
  let S := dual V μ' q
  have ht : constraints V (direction V Z μ' q) = 0 := by
    rw [reduced_iff _ _ _ _ (isHermitian_iff_isSymm.mp hz.1.isHermitian).eq hZ]
    exact solve_spec (newtonMatrix_posDef hV hz.1 hz.2.2.ne') _
  have he : residualSq Z S ≤ (6 / 25) ^ 2 :=
    (tangent_minimizes hz.1 ht _).trans (weight_increase hz.1 hp)
  have hsym : S.Xᵀ = S.X := dual_symm _ _ _
  have hpos := step_positive hz hsym (by linarith : residualSq Z S < 1)
  refine ⟨hpos.2, ?_, q, (residual_after_step hz.1 hsym).trans ?_⟩
  · change constraints V (afterStep Z S) = rhs
    change constraints V (displacement Z S) = 0 at ht
    rw [after_constraints, ht, add_zero, hZ]
  · have hn : 0 ≤ residualSq Z S := by
      obtain ⟨R, hR, hr⟩ := factor_of_posDef hz.1
      rw [residual_factored hR hr hsym]
      exact add_nonneg (add_nonneg (frobSq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    nlinarith

/-! ### Explicit initial point, induction and stopping -/

def seed (V : Sq ι) : Sq ι := synth V ((initialGram V)⁻¹ *ᵥ 1)

def startShift (ι : Type*) [Fintype ι] : ℝ :=
  100 * (7 + 3 * √(Fintype.card ι : ℝ))

def startPoint (W : Sq ι) : Block ι :=
  ⟨W + startShift ι • 1, startShift ι, 4 + startShift ι - W.trace⟩

def pathWeight (ι : Type*) [Fintype ι] (j : ℕ) : ℝ :=
  barrier ι / startShift ι * (1 + increment ι) ^ j

def path (V : Sq ι) : ℕ → Block ι
  | 0 => startPoint (seed V)
  | j + 1 => newtonStep V (path V j) (pathWeight ι (j + 1))

/-! ### Independence of the factor used in the implementation -/

section Rotation

variable {Q : Sq ι}

private def rotate (Q : Sq ι) (Z : Block ι) : Block ι :=
  ⟨whiten Q Z.X, Z.z, Z.s⟩

private theorem rotated_gram (hQ : Qᵀ * Q = 1) (A B : Sq ι) :
    (Q * A)ᵀ * (Q * B) = Aᵀ * B := by
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ, hQ, mul_one]

private theorem rotated_mul (hQ : Qᵀ * Q = 1) (A B : Sq ι) :
    whiten Q A * (Q * B) = Q * (A * B) := by
  rw [whiten, Matrix.mul_assoc (Q * A), ← Matrix.mul_assoc Qᵀ, hQ, one_mul, Matrix.mul_assoc]

private theorem whiten_product (hQ : Qᵀ * Q = 1) (A B : Sq ι) :
    whiten Q A * whiten Q B = whiten Q (A * B) := by
  change whiten Q A * (Q * B * Qᵀ) = _
  rw [← Matrix.mul_assoc, rotated_mul hQ, whiten]

private theorem rotated_trace (hQ : Qᵀ * Q = 1) (A : Sq ι) :
    (whiten Q A).trace = A.trace := by
  rw [whiten, trace_mul_cycle, hQ, one_mul]

private theorem rotated_frob (hQ : Qᵀ * Q = 1) (A : Sq ι) :
    frobSq (whiten Q A) = frobSq A := by
  have he : (whiten Q A)ᵀ = whiten Q Aᵀ := by simp [whiten, Matrix.mul_assoc]
  rw [frobSq, he, whiten_product hQ, rotated_trace hQ, frobSq]

private theorem rotated_synth (Q V : Sq ι) (q : ι → ℝ) :
    synth (Q * V) q = whiten Q (synth V q) := by
  simp [synth, whiten, Matrix.mul_assoc]

private theorem rotated_seed (hQ : Qᵀ * Q = 1) (V : Sq ι) :
    seed (Q * V) = whiten Q (seed V) := by
  simp only [seed, initialGram, rotated_gram hQ, rotated_synth Q V]

private theorem rotated_coeff (hQ : Qᵀ * Q = 1) (V : Sq ι) : coeff (Q * V) = coeff V := by
  funext i
  cases i <;> simp only [coeff, rotated_gram hQ]

theorem rotated_newtonMatrix (hQ : Qᵀ * Q = 1) (V : Sq ι) (Z : Block ι) :
    newtonMatrix (Q * V) ⟨whiten Q Z.X, Z.z, Z.s⟩ = newtonMatrix V Z := by
  rw [newtonMatrix, newtonMatrix, rotated_coeff hQ]
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp only [core, of_apply, traceColumn, Matrix.mul_assoc (Q * V)ᵀ,
      rotated_mul hQ, rotated_gram hQ, rotated_frob hQ, Matrix.mul_assoc Vᵀ]

private theorem rotated_shift (hQ : Qᵀ * Q = 1) (t : ℝ) :
    whiten Q (t • 1) = t • 1 := by
  rw [whiten, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hQ]

omit [DecidableEq ι] in
private theorem whiten_add (Q A B : Sq ι) : whiten Q (A + B) = whiten Q A + whiten Q B := by
  simp only [whiten, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq ι] in
private theorem whiten_sub (Q A B : Sq ι) : whiten Q (A - B) = whiten Q A - whiten Q B := by
  simp only [whiten, Matrix.mul_sub, Matrix.sub_mul]

private theorem rotated_step (hQ : Qᵀ * Q = 1) (V : Sq ι) (Z : Block ι) (μ : ℝ) :
    newtonStep (Q * V) (rotate Q Z) μ = rotate Q (newtonStep V Z μ) := by
  have hq : multiplier (Q * V) (rotate Q Z) μ = multiplier V Z μ := by
    simp only [multiplier, rotate, rotated_newtonMatrix hQ, newtonRhs, rotated_coeff hQ]
  rw [newtonStep, hq, newtonStep]
  apply Block.ext <;>
    simp only [rotate, afterStep, displacement, sandwich, dual, adjoint, rotated_coeff hQ,
      rotated_synth Q V, whiten_add, whiten_sub, rotated_shift hQ, ← whiten_product hQ]

private theorem rotated_path (hQ : Qᵀ * Q = 1) (V : Sq ι) (j : ℕ) :
    path (Q * V) j = rotate Q (path V j) := by
  induction j with
  | zero =>
    simp only [path, rotate, startPoint, rotated_seed hQ, rotated_trace hQ, whiten_add,
      rotated_shift hQ]
  | succ j ih => rw [path, path, ih, rotated_step hQ]

/-- The seed test, scalar stop test and unwhitened moment agree for
*every* factor of the same Gram. Thus a charged Schur factor can replace
the abstract square root without changing a single trial decision. -/
theorem factor_path_eq {R S : Sq ι} (hr : IsUnit R) (he : Sᵀ * S = Rᵀ * R) (j : ℕ) :
    frobSq (seed (frame S)) = frobSq (seed (frame R)) ∧
    (path (frame S) j).z = (path (frame R) j).z ∧
    whiten S⁻¹ ((path (frame S) j).X - (path (frame S) j).z • 1) =
      whiten R⁻¹ ((path (frame R) j).X - (path (frame R) j).z • 1) := by
  let Q := S * R⁻¹
  have hu := (isUnit_iff_isUnit_det _).mp hr
  have hQ : Qᵀ * Q = 1 := by
    rw [show Q = _ from rfl, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, he,
      Matrix.mul_assoc Rᵀ, R.mul_nonsing_inv hu, mul_one, ← transpose_mul,
      R.mul_nonsing_inv hu, transpose_one]
  have hs : S = Q * R := by rw [show Q = _ from rfl, Matrix.mul_assoc, R.nonsing_inv_mul hu, mul_one]
  have hv : frame S = Q * frame R := by
    rw [frame, frame, hs, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hQ, transpose_mul,
      transpose_transpose]
  have hback (T : Sq ι) : whiten S⁻¹ (whiten Q T) = whiten R⁻¹ T := by
    have h : S⁻¹ * Q = R⁻¹ := by
      rw [hs, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hQ, Matrix.mul_assoc, hQ, mul_one]
    rw [show whiten S⁻¹ (whiten Q T) = whiten (S⁻¹ * Q) T by
      simp [whiten, Matrix.mul_assoc], h]
  rw [hv, rotated_seed hQ, rotated_frob hQ, rotated_path hQ]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [rotate, whiten_sub Q, rotated_shift hQ] using
    hback ((path (frame R) j).X - (path (frame R) j).z • 1)

end Rotation

/-! ### The differenced, separately normalized basis of §3 -/

namespace Differenced

variable (e : ι) (a b : ι → ℝ)

/-- Keep the pivot and trace equations. Subtract the pivot from every
other diagonal equation before scaling. -/
def offset : Option ι → ℝ
  | none => 0
  | some i => if i = e then 0 else 1

def scale : Option ι → ℝ
  | none => 1
  | some i => a i * b i

def changeRows : Sq (Option ι) :=
  of fun i => scale a b i •
    (Pi.single i 1 - (offset e i) ^ 2 • (Pi.single (some e) 1 : Option ι → ℝ))

theorem changeRows_apply (x : Option ι → ℝ) (i : Option ι) :
    (changeRows e a b *ᵥ x) i = scale a b i * (x i - offset e i ^ 2 * x (some e)) := by
  simp only [changeRows, mulVec, of_apply, smul_dotProduct, sub_dotProduct,
    single_dotProduct, smul_eq_mul, one_mul]

theorem changeRows_unit (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    IsUnit (changeRows e a b) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  have ht (i : Option ι) := congrFun h i
  simp only [changeRows_apply] at ht
  have hs (i : Option ι) : scale a b i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some i => exact mul_ne_zero (ha i) (hb i)
  have hi (i) := mul_left_cancel₀ (hs i) (ht i)
  have he : x (some e) = y (some e) := by simpa [offset] using hi (some e)
  rw [he] at hi
  exact funext fun i => sub_left_inj.mp (hi i)

def factor (V : Sq ι) (t : ℝ) : Sq ι :=
  of fun j i => a i * (V j i + t * offset e (some i) * V j e)

omit [Fintype ι] in
theorem factor_col (V : Sq ι) (t : ℝ) (i : ι) :
    (factor e a V t).col i = a i • (V.col i + (t * offset e (some i)) • V.col e) := rfl

/-- Neither the sum nor the difference used for normalization can vanish.
At the pivot both factors use the original column. -/
theorem normalize {V : Sq ι} (hv : IsUnit V) (t : ℝ) :
    let u := fun i => V.col i + (t * offset e (some i)) • V.col e
    let w := fun i => (√(normSq (u i)))⁻¹
    (∀ i, w i ≠ 0) ∧ ∀ i, normSq ((factor e w V t).col i) = 1 := by
  intro u w
  have hp (i : ι) : 0 < normSq (u i) := by
    refine lt_of_le_of_ne' (normSq_nonneg _) (mt dotProduct_self_eq_zero.mp ?_)
    intro h
    have hi : Pi.single i 1 + (t * offset e (some i)) • (Pi.single e 1 : ι → ℝ) = 0 :=
      mulVec_injective_of_isUnit hv (by
        rw [mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one, mulVec_zero]
        exact h)
    by_cases he : i = e <;> simpa [offset, Pi.single_apply, he] using congrFun hi i
  refine ⟨fun i => inv_ne_zero (Real.sqrt_pos.mpr (hp i)).ne', fun i => ?_⟩
  rw [factor_col]
  change normSq (w i • u i) = 1
  rw [normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, show w i = (√(normSq (u i)))⁻¹ from rfl, inv_pow, Real.sq_sqrt (hp i).le]
  exact inv_mul_cancel₀ (hp i).ne'

private theorem entry (X : Sq (Option ι)) (i j : Option ι) :
    (changeRows e a b * X * (changeRows e a b)ᵀ) i j =
      scale a b i * scale a b j *
        (X i j - offset e i ^ 2 * X (some e) j - offset e j ^ 2 * X i (some e) +
          offset e i ^ 2 * offset e j ^ 2 * X (some e) (some e)) := by
  rw [mul_mul_apply, transpose_transpose]
  have row (k) : changeRows e a b k = scale a b k •
      (Pi.single k 1 - offset e k ^ 2 • (Pi.single (some e) 1 : Option ι → ℝ)) := rfl
  simp only [row, mulVec_smul, mulVec_sub, mulVec_single_one,
    smul_dotProduct, sub_dotProduct, single_dotProduct, Pi.smul_apply, Pi.sub_apply,
    col_apply, smul_eq_mul]
  ring

private theorem cross (V X : Sq ι) (t u : ℝ) (i j : ι) :
    let G := Vᵀ * X * V
    let s := t * offset e (some i)
    let r := u * offset e (some j)
    ((factor e a V t)ᵀ * X * factor e b V u) i j =
      a i * b j * (G i j + s * G e j + r * G i e + s * r * G e e) := by
  have h (L R : Sq ι) (i j : ι) :
      (Lᵀ * X * R) i j = L.col i ⬝ᵥ X *ᵥ R.col j := mul_mul_apply _ _ _ _ _
  simp only [h, factor_col, mulVec_smul, mulVec_add, smul_dotProduct, add_dotProduct,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  ring

private theorem trace_entry (V X : Sq ι) (i : ι) :
    ((X * factor e a V 1)ᵀ * (X * factor e b V (-1))) i i =
      a i * b i * (traceColumn V X i - offset e (some i) ^ 2 * traceColumn V X e) := by
  let G := (X * V)ᵀ * (X * V)
  have hg : Gᵀ = G := by simp [G]
  have h : (Vᵀ * (Xᵀ * X) * V) = G := by simp [G, Matrix.mul_assoc]
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Xᵀ, cross, h]
  change _ = a i * b i * (G i i - _ * G e e)
  rw [show G e i = G i e from Matrix.ext_iff.mpr hg i e]
  ring

def polarizedCore (L R : Sq ι) (Z : Block ι) : Sq (Option ι) :=
  let g := ((Z.X * L)ᵀ * (Z.X * R)).diag
  let H := (1 / 2 : ℝ) • (((Lᵀ * Z.X * L) ⊙ (Rᵀ * Z.X * R)) +
    ((Lᵀ * Z.X * R) ⊙ (Rᵀ * Z.X * L)))
  of fun i j => i.elim (j.elim (frobSq Z.X + Z.s ^ 2) g) (fun k => j.elim (g k) (H k))

private theorem core_eq (V : Sq ι) (Z : Block ι) :
    polarizedCore (factor e a V 1) (factor e b V (-1)) Z =
      changeRows e a b * core V Z * (changeRows e a b)ᵀ := by
  ext i j
  rw [entry]
  cases i <;> cases j <;>
    simp only [polarizedCore, Option.elim, of_apply, diag_apply, trace_entry, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, hadamard_apply, cross, core, scale, offset] <;> ring

def polarizedCoeff (L R : Sq ι) (i : Option ι) : ℝ :=
  i.elim (Fintype.card ι + (1 : ℝ)) (Lᵀ * R).diag

private theorem coeff_eq (V : Sq ι) :
    polarizedCoeff (factor e a V 1) (factor e b V (-1)) = changeRows e a b *ᵥ coeff V := by
  funext i
  rw [changeRows_apply]
  cases i with
  | none => simp [polarizedCoeff, scale, offset, coeff]
  | some i => simpa [polarizedCoeff, traceColumn, coeff, scale] using trace_entry e a b V 1 i

/-- The new system has the same size and gives exactly the old Newton
direction after mapping multipliers back. No perturbation or conditioning
assumption is made, even for nearly coincident whitened columns. -/
theorem polarized_newton {V : Sq ι} {Z : Block ι} (hv : IsUnit V) (hz : Positive Z)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (μ : ℝ) :
    let L := factor e a V 1
    let R := factor e b V (-1)
    let c := polarizedCoeff L R
    let H := polarizedCore L R Z + Z.z ^ 2 • vecMulVec c c
    let r := (fun i : Option ι => i.elim (4 : ℝ) (fun j => if j = e then a j * b j else 0)) +
      (μ * Z.z ^ 2) • c
    H.PosDef ∧ (∃! q, H *ᵥ q = r) ∧
      ∀ q, H *ᵥ q = r ↔ (changeRows e a b)ᵀ *ᵥ q = multiplier V Z μ := by
  intro L R c H r
  let A := changeRows e a b
  have hu : IsUnit A := changeRows_unit e a b ha hb
  have hc : c = A *ᵥ coeff V := coeff_eq e a b V
  have hH : H = whiten A (newtonMatrix V Z) := by
    have ho (x : Option ι → ℝ) : whiten A (Z.z ^ 2 • vecMulVec x x) =
        Z.z ^ 2 • vecMulVec (A *ᵥ x) (A *ᵥ x) := by
      rw [← whiten_rankOne, whiten, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    unfold H L R
    rw [core_eq, hc, newtonMatrix, whiten_add, ho]
    rfl
  have hr : r = A *ᵥ newtonRhs V Z μ := by
    unfold r
    rw [hc, newtonRhs, mulVec_add, mulVec_smul]
    congr 1
    funext i
    rw [show A = _ from rfl, changeRows_apply]
    cases i with
    | none => simp [rhs, scale, offset]
    | some i => by_cases he : i = e <;> simp [he, rhs, scale, offset]
  have hp := newtonMatrix_posDef hv hz.1 hz.2.2.ne'
  have hpos : H.PosDef := hH.symm ▸ (whiten_posDef hu _).mpr hp
  refine ⟨hpos, unique_solve hpos _, fun q => ?_⟩
  rw [hH, hr, whiten, ← mulVec_mulVec, ← mulVec_mulVec,
    (mulVec_injective_of_isUnit hu).eq_iff]
  exact ⟨fun h => hp.mulVec_injective (h.trans (solve_spec hp _).symm),
    fun h => by rw [h]; exact solve_spec hp _⟩

end Differenced

private theorem start_dual (V : Sq ι) (z : ℝ) :
    dual V (barrier ι / z) (Pi.single none z⁻¹) = ⟨z⁻¹ • 1, z⁻¹, z⁻¹⟩ := by
  have h : (Pi.single none z⁻¹ : Option ι → ℝ) ∘ some = 0 := by funext i; simp
  apply Block.ext
  · simp [dual, adjoint, h, synth]
  · simp [dual, adjoint, single_dotProduct, barrier, coeff]
    ring
  · simp [dual, adjoint]

private theorem start_residual (V W : Sq ι) (hw : Wᵀ = W) :
    residualSq (startPoint W) (dual V (barrier ι / startShift ι)
        (Pi.single none (startShift ι)⁻¹)) =
      (frobSq W + (W.trace - 4) ^ 2) / startShift ι ^ 2 := by
  let z := startShift ι
  have hz : 0 < z := by unfold z startShift; positivity
  have he : 1 - (W + z • 1) * (z⁻¹ • 1) = -(z⁻¹ • W) := by
    rw [Matrix.mul_smul, mul_one, smul_add, smul_smul, inv_mul_cancel₀ hz.ne', one_smul]
    abel
  rw [start_dual, residualSq, startPoint]
  change ((1 - (W + z • 1) * (z⁻¹ • 1)) ^ 2).trace + (1 - z * z⁻¹) ^ 2 +
      (1 - (4 + z - W.trace) * z⁻¹) ^ 2 = (frobSq W + (W.trace - 4) ^ 2) / z ^ 2
  rw [he, neg_sq, sq (z⁻¹ • W), Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, frobSq, hw]
  field_simp
  ring

private theorem seed_trace_bound {W : Sq ι} (h : frobSq W ≤ (301 / 100) ^ 2) :
    |W.trace| ≤ 301 / 100 * √(Fintype.card ι : ℝ) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact (trace_sq_le W).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem start_centered {V W : Sq ι} (hw : Wᵀ = W) (hm : moments V W = 1)
    (hf : frobSq W ≤ (301 / 100) ^ 2) :
    Centered V (barrier ι / startShift ι) (startPoint W) := by
  have htr := abs_le.mp (seed_trace_bound hf)
  have hd := Real.sqrt_nonneg (Fintype.card ι : ℝ)
  have hz : 0 < startShift ι := by unfold startShift; positivity
  have hp : frobSq W < startShift ι ^ 2 := by unfold startShift; nlinarith
  have hs : 0 < 4 + startShift ι - W.trace := by unfold startShift; linarith
  refine ⟨⟨shift_posDef hw hz hp, hz, hs⟩, ?_, Pi.single none (startShift ι)⁻¹, ?_⟩
  · rw [startPoint, constraints_iff, add_sub_cancel_right, trace_add, trace_smul, trace_one,
      smul_eq_mul]
    exact ⟨hm, by ring⟩
  · rw [start_residual _ _ hw]
    have he : (W.trace - 4) ^ 2 ≤ (301 / 100 * √(Fintype.card ι : ℝ) + 4) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have h₀ : (frobSq W + (W.trace - 4) ^ 2) / startShift ι ^ 2 < (11 / 1000) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      unfold startShift
      nlinarith
    linarith

/-- The induction also covers invalid trials that pass the norm cutoff. -/
theorem path_centered {V : Sq ι} (hV : IsUnit V) (hf : frobSq (seed V) ≤ (301 / 100) ^ 2)
    (j : ℕ) : Centered V (pathWeight ι j) (path V j) := by
  induction j with
  | zero =>
    rw [path, pathWeight, pow_zero, mul_one]
    exact start_centered (synth_symm _ _)
      (minimum_norm (solve_spec (initialGram_posDef hV) 1)).1 hf
  | succ j ih =>
    have h : pathWeight ι (j + 1) = (1 + increment ι) * pathWeight ι j := by
      simp only [pathWeight, pow_succ]; ring
    rw [path, h]
    exact centered_step hV ih

/-- The direction computed at every iteration after passing the seed test
is the unique minimizer of the actual directional Taylor model on the slice.
This also covers trials for which no discrete comparator exists. -/
theorem pinned_newton_step {n : ℕ} (hn : 3 ≤ n) {V : Sq (Option (Fin (n - 3)))}
    (hv : IsUnit V) (hf : frobSq (seed V) ≤ (301 / 100) ^ 2) (j : ℕ) :
    let Z := path V j
    let μ := pathWeight (Option (Fin (n - 3))) (j + 1)
    let D := direction V Z μ (multiplier V Z μ)
    let model := fun E => 2 * deriv (barrierLine Z μ E) 0 + deriv (deriv (barrierLine Z μ E)) 0
    Fintype.card (Option (Option (Fin (n - 3)))) = n - 1 ∧
      (newtonMatrix V Z).PosDef ∧ path V (j + 1) = ⟨Z.X + D.X, Z.z + D.z, Z.s + D.s⟩ ∧
      D.Xᵀ = D.X ∧ constraints V D = 0 ∧
      ∀ E, E.Xᵀ = E.X → constraints V E = 0 → E ≠ D → model D < model E := by
  intro Z μ D model
  obtain ⟨hz, he, _⟩ := path_centered hv hf j
  exact ⟨(dimensions hn).2, newtonMatrix_posDef hv hz.1 hz.2.2.ne', rfl,
    newton_taylor hv hz he μ⟩

private theorem trace_nonneg {X W : Sq ι} (hx : X.PosDef) (hw : W.PosSemidef) :
    0 ≤ (X * W).trace := by
  obtain ⟨R, _, hr⟩ := factor_of_posDef hx
  have h := (hw.mul_mul_conjTranspose_same R).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle, hr] at h
  exact h

/-- Weak duality only needs a *closed* comparator. -/
theorem centered_gap {V W : Sq ι} {Z : Block ι} {μ : ℝ} (hc : Centered V μ Z)
    (hw : W.PosSemidef) (hm : moments V W = 1) (ht : W.trace ≤ 3) :
    μ * Z.z ≤ 2 * barrier ι := by
  obtain ⟨hz, hZ, q, hq⟩ := hc
  let S := dual V μ q
  have hs : S.Xᵀ = S.X := dual_symm _ _ _
  have hp : Positive S := (step_positive hz hs (by linarith : residualSq Z S < 1)).1
  have hν : 2 ≤ barrier ι := by unfold barrier; simp
  have hr : -(barrier ι) ≤ residualTrace Z S := by
    apply (abs_le_of_sq_le_sq' _ (by linarith : 0 ≤ barrier ι)).1
    apply (residualTrace_bound hz.1 hs).trans
    change residualSq Z S ≤ _ at hq
    nlinarith
  have hq0 : 0 ≤ q ⬝ᵥ rhs := by
    let Y : Block ι := ⟨W, 0, 4 - W.trace⟩
    have hy : constraints V Y = rhs := by
      rw [show Y = ⟨W, 0, 4 - W.trace⟩ from rfl, constraints_iff]
      simp [hm]
    have h := dual_pairing V μ q Y
    rw [hy] at h
    change (S.X * W).trace + S.z * 0 + S.s * (4 - W.trace) = μ * 0 + _ at h
    linarith [trace_nonneg hp.1 hw, mul_nonneg hp.2.2.le (by linarith : 0 ≤ 4 - W.trace)]
  have he := dual_pairing V μ q Z
  rw [hZ] at he
  rw [residualTrace, trace_sub, trace_one, trace_mul_comm Z.X] at hr
  unfold barrier at hr ⊢
  linarith

theorem valid_path {V : Sq ι} {u : ι → ℝ} (hV : IsUnit V)
    (hm : moments V (vecMulVec u u) = 1) (ht : (vecMulVec u u).trace ≤ 3)
    (j : ℕ) : Centered V (pathWeight ι j) (path V j) ∧
      pathWeight ι j * (path V j).z ≤ 2 * barrier ι := by
  have hf : frobSq (seed V) ≤ 3 ^ 2 :=
    valid_initial_norm (solve_spec (initialGram_posDef hV) 1) hm ht
  have hc := path_centered hV (by linarith) j
  have hw : (vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star u
  exact ⟨hc, centered_gap hc hw hm ht⟩

theorem valid_trial_stops [Nonempty ι] {V : Sq ι} {u : ι → ℝ} (hV : IsUnit V)
    (hm : moments V (vecMulVec u u) = 1) (ht : (vecMulVec u u).trace ≤ 3)
    {j : ℕ} (hj : 2 * (Fintype.card ι : ℝ) * barrier ι ≤ pathWeight ι j) :
    Certificate V (path V j).X (path V j).z := by
  obtain ⟨⟨hz, he, _⟩, hgap⟩ := valid_path hV hm ht j
  refine (scaled_feasibility_iff _ _ _).mpr ⟨hz.1, hz.2.1, ?_, _, hz.2.2.le, he⟩
  rw [shiftCap, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by unfold barrier; positivity : 0 < 2 * barrier ι)
  linarith only [hgap, mul_le_mul_of_nonneg_right hj hz.2.1.le]

theorem halving_certificate {B : Matrix m p ℝ} {y : m → ℝ} {x a : p → ℝ} {r k : ℝ}
    {R : Sq (Option p)} (hR : Rᵀ * R = trialGram B y a r k) (hx : Signs x) (ha : Signs a)
    (hr : 0 < r) (hk : 0 < k) (hres : normSq (B *ᵥ x - y) ≤ r ^ 2)
    (hd : (hammingDist x a : ℝ) ≤ k) {j : ℕ}
    (hj : 2 * (Fintype.card (Option p) : ℝ) * barrier (Option p) ≤ pathWeight (Option p) j) :
    Certificate (frame R) (path (frame R) j).X (path (frame R) j).z := by
  have hu := isUnit_of_factor (trialGram_posDef B y a hk) hR
  obtain ⟨_, hm, ht⟩ := word_comparator hR hx ha hr hk hres hd
  rw [wordLift, whiten_rankOne] at hm ht
  exact valid_trial_stops (frame_isUnit hu) hm ht hj

end MimoAllSNR.ScaledNewton
