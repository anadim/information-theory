import MimoAllSNR.ShrinkingRelaxation
import MimoAllSNR.ScaledNewton
import MimoAllSNR.GaussianTails
import MimoAllSNR.GenieBound

/-! The signed linear lift of `cubic`, §6. `none` is the last coordinate.
All matrix norms below are Frobenius norms. No positivity is imposed on the
solution of the diagonal equations. -/

noncomputable section

open Matrix Finset MimoAllSNR.ScaledNewton
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.Tail

variable {p n : ℕ} {ρ : ℝ}

section Ridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frobenius_sq (U : Matrix κ ι ℝ) : ‖U‖ ^ 2 = ∑ i, ∑ j, U j i ^ 2 := by
  change ‖WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => U j i))‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
  exact sum_congr rfl fun j _ => EuclideanSpace.real_norm_sq_eq _

theorem frobenius_sq_trace (U : Matrix κ ι ℝ) : ‖U‖ ^ 2 = (Uᵀ * U).trace := by
  rw [frobenius_sq]
  simp [trace, mul_apply, sq]

theorem frobenius_outer (v : κ → ℝ) (w : ι → ℝ) :
    ‖vecMulVec v w‖ = ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), frobenius_sq, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [vecMulVec_apply, mul_pow, Finset.sum_mul]

variable [DecidableEq ι]

def ridgeGram (C : Matrix κ ι ℝ) (ρ : ℝ) : Sq ι := Cᵀ * C + ρ⁻¹ • (1 : Sq ι)

theorem ridge_posDef (C : Matrix κ ι ℝ) (hρ : 0 < ρ) : (ridgeGram C ρ).PosDef := by
  refine PosDef.posSemidef_add ?_ (PosDef.one.smul (inv_pos.mpr hρ))
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C

def ridgeFactor (C : Matrix κ ι ℝ) (hρ : 0 < ρ) : Sq ι :=
  Classical.choose (factor_of_posDef (ridge_posDef C hρ))

theorem ridgeFactor_spec (C : Matrix κ ι ℝ) (hρ : 0 < ρ) :
    IsUnit (ridgeFactor C hρ) ∧ (ridgeFactor C hρ)ᵀ * ridgeFactor C hρ = ridgeGram C ρ :=
  Classical.choose_spec (factor_of_posDef (ridge_posDef C hρ))

/-- The diagonal Gram solve has only `card ι` rows, not one per matrix entry. -/
def signedSolve (C : Matrix κ ι ℝ) (hρ : 0 < ρ) : Sq ι :=
  let R := ridgeFactor C hρ
  let V := frame R
  let q := (initialGram V)⁻¹ *ᵥ (1 : ι → ℝ)
  whiten R⁻¹ (synth V q)

/-- Eliminating the factor shows that the signed solution does not depend
on any choice of square root of the ridge Gram. -/
theorem signedSolve_formula (C : Matrix κ ι ℝ) (hρ : 0 < ρ) :
    let U := (ridgeGram C ρ)⁻¹
    signedSolve C hρ = U * diagonal ((U ⊙ U)⁻¹ *ᵥ (1 : ι → ℝ)) * U := by
  intro U
  let R := ridgeFactor C hρ
  have hu : U = R⁻¹ * R⁻¹ᵀ := by
    unfold U
    rw [← (ridgeFactor_spec C hρ).2, Matrix.mul_inv_rev, transpose_nonsing_inv]
  simp only [hu, signedSolve, initialGram, frame, synth, whiten, transpose_transpose,
    Matrix.mul_assoc, R]

theorem measurable_signedSolve (hρ : 0 < ρ) :
    Measurable (fun C : Matrix κ ι ℝ => signedSolve C hρ) := by
  let U := fun C : Matrix κ ι ℝ => (ridgeGram C ρ)⁻¹
  have hu : Measurable U := measurable_matrix_inverse.comp
    (show Continuous (fun C : Matrix κ ι ℝ => ridgeGram C ρ) by unfold ridgeGram; fun_prop).measurable
  have hg : Measurable fun C => U C ⊙ U C := Matrix.measurable_iff.mpr fun _ _ =>
    hu.eval_matrix.mul hu.eval_matrix
  have hd : Continuous fun P : Sq ι => diagonal (P *ᵥ (1 : ι → ℝ)) := by fun_prop
  simp_rw [signedSolve_formula]
  exact measurable_matrix_product
    (measurable_matrix_product hu (hd.measurable.comp (measurable_matrix_inverse.comp hg))) hu

theorem signedSolve_spec (C : Matrix κ ι ℝ) (hρ : 0 < ρ) :
    (signedSolve C hρ)ᵀ = signedSolve C hρ ∧ (signedSolve C hρ).diag = 1 ∧
    ∀ T : Sq ι, T.diag = 1 →
      ‖whiten (ridgeFactor C hρ) (signedSolve C hρ)‖ ≤ ‖whiten (ridgeFactor C hρ) T‖ := by
  let R := ridgeFactor C hρ
  have hR : IsUnit R := (ridgeFactor_spec C hρ).1
  let V := frame R
  let q := (initialGram V)⁻¹ *ᵥ (1 : ι → ℝ)
  have hG := (initialGram_posDef (frame_isUnit hR)).isUnit
  have hq : initialGram V *ᵥ q = 1 := by
    unfold q
    rw [mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]
  have hm := minimum_norm hq
  have hw : whiten R (signedSolve C hρ) = synth V q := whiten_unwhiten hR _
  refine ⟨?_, (diagonal_iff hR _).mp (by rw [hw]; exact hm.1), ?_⟩
  · change (whiten R⁻¹ (synth V q))ᵀ = whiten R⁻¹ (synth V q)
    simp only [whiten, transpose_mul, transpose_transpose, synth_symm, Matrix.mul_assoc]
  · intro T hT
    rw [hw]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [frobenius_sq_trace, frobenius_sq_trace]
    exact (le_add_of_nonneg_right (frobSq_nonneg _)).trans_eq
      (hm.2 _ ((diagonal_iff hR T).mpr hT)).symm

theorem ridge_identity {C : Matrix κ ι ℝ} {R : Sq ι}
    (hR : Rᵀ * R = ridgeGram C ρ) (U : Sq ι) :
    ‖R * U‖ ^ 2 = ‖C * U‖ ^ 2 + ρ⁻¹ * ‖U‖ ^ 2 := by
  rw [frobenius_sq_trace, frobenius_sq_trace, frobenius_sq_trace, transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, ridgeGram, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    transpose_mul]
  simp only [Matrix.mul_assoc]

theorem ridge_bounds {C : Matrix κ ι ℝ} {R T : Sq ι} {A : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hR : Rᵀ * R = ridgeGram C ρ) (hW : ‖whiten R T‖ ≤ A / ρ) :
    ‖T‖ ≤ A ∧ ‖C * T‖ ≤ A / Real.sqrt ρ := by
  have ha (U : Sq ι) : ‖U‖ ^ 2 ≤ ρ * ‖R * U‖ ^ 2 := by
    rw [ridge_identity hR, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hu := ha (R * T)ᵀ
  rw [frobenius_norm_transpose, ← frobenius_norm_transpose (R * (R * T)ᵀ),
    transpose_mul, transpose_transpose] at hu
  have hb : ‖R * T‖ ^ 2 ≤ A ^ 2 / ρ := calc
    _ ≤ ρ * ‖whiten R T‖ ^ 2 := hu
    _ ≤ ρ * (A / ρ) ^ 2 := by gcongr
    _ = _ := by field_simp
  constructor
  · apply le_of_sq_le_sq _ hA
    exact (ha T).trans ((mul_le_mul_of_nonneg_left hb hρ.le).trans_eq
      (mul_div_cancel₀ _ hρ.ne'))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hρ.le]
    rw [ridge_identity hR] at hb
    exact (le_add_of_nonneg_right (by positivity)).trans hb

end Ridge

def design (B : Mat n p) (y : Vec n) : Matrix (Fin n) (Option (Fin p)) ℝ :=
  appendMinus B (fun i => y i)

def pairs (T : Lift p) : Mat p p := T.submatrix some some

theorem comparator_norm {B : Mat n p} {y : Vec n} {R : Lift p}
    (hR : Rᵀ * R = ridgeGram (design B y) ρ) (x : Word p) :
    ‖whiten R (wordLift (signs x))‖ =
      ‖y - B.toEuclideanLin (signal x)‖ ^ 2 + ρ⁻¹ * (p + 1) := by
  let v := augment (signs x)
  have h1 : v ⬝ᵥ v = (p : ℝ) + 1 := by
    simp [dotProduct, Fintype.sum_option, v, augment, signs, ← sq, add_comm]
  have h2 : design B y *ᵥ v = fun i => (B.toEuclideanLin (signal x) - y) i := by
    rw [design, appendMinus_mulVec, show v none = 1 from rfl, one_smul]
    rfl
  have h : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) =
      (design B y *ᵥ v) ⬝ᵥ (design B y *ᵥ v) + ρ⁻¹ * (p + 1) := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hR, ridgeGram, add_mulVec,
      dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, h1,
      ← mulVec_mulVec, dotProduct_transpose_mulVec]
  rw [wordLift, whiten_rankOne, frobenius_outer, ← sq, EuclideanSpace.real_norm_sq_eq,
    norm_sub_rev, EuclideanSpace.real_norm_sq_eq]
  rw [h2] at h
  simpa only [dotProduct, ← sq, WithLp.ofLp_toLp] using h

theorem signedSolve_bounds (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (x : Word p) {D : ℝ}
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ D / Real.sqrt ρ) :
    let T := signedSolve (design B y) hρ
    ‖T‖ ≤ D ^ 2 + (p + 1) ∧ ‖design B y * T‖ ≤ (D ^ 2 + (p + 1)) / Real.sqrt ρ := by
  let C := design B y
  have hR := (ridgeFactor_spec C hρ).2
  refine ridge_bounds hρ (by positivity) hR ?_
  refine ((signedSolve_spec C hρ).2.2 _ (wordLift_diagonal (sign_entries x))).trans ?_
  have hn := pow_le_pow_left₀ (norm_nonneg _) noise 2
  rw [div_pow, Real.sq_sqrt hρ.le] at hn
  rw [comparator_norm hR x, add_div, div_eq_inv_mul (p + 1 : ℝ)]
  exact add_le_add_left hn _

theorem lift_block_norm {T : Lift p} (hs : Tᵀ = T) (hd : T.diag = 1) :
    ‖T‖ ^ 2 = ‖pairs T‖ ^ 2 + 2 * ‖euclid (estimate T)‖ ^ 2 + 1 := by
  have h0 : T none none = 1 := congrFun hd none
  have ht (i : Fin p) : T none (some i) = T (some i) none := congrFun (congrFun hs (some i)) none
  simp only [frobenius_sq, Fintype.sum_option, h0, ht, sum_add_distrib, pairs,
    submatrix_apply, euclid_sq, estimate]
  ring

theorem design_block_norm (B : Mat n p) (y : Vec n) {T : Lift p}
    (hs : Tᵀ = T) (hd : T.diag = 1) :
    ‖design B y * T‖ ^ 2 =
      ‖B.toEuclideanLin (euclid (estimate T)) - y‖ ^ 2 +
      ‖B * pairs T - vecMulVec (fun i => y i) (estimate T)‖ ^ 2 := by
  have h0 : T none none = 1 := congrFun hd none
  have ht (i : Fin p) : T none (some i) = T (some i) none := congrFun (congrFun hs (some i)) none
  have hv (i : Fin n) (j : Option (Fin p)) :
      (design B y * T) i j = (B *ᵥ (fun k => T (some k) j)) i - y i * T none j := by
    simp only [design, appendMinus, mul_apply, Fintype.sum_option, of_apply, mulVec, dotProduct]
    ring
  rw [frobenius_sq, Fintype.sum_option, EuclideanSpace.real_norm_sq_eq, frobenius_sq]
  simp only [hv, h0, mul_one, ht]
  rfl

structure SignedFit (B : Mat n p) (y : Vec n) (m : Fin p → ℝ) (X : Mat p p) (A E : ℝ) :
    Prop where
  symm : Xᵀ = X
  unitDiag : ∀ i, X i i = 1
  vector : ‖euclid m‖ ≤ A
  matrix : ‖X‖ ≤ A
  residual : ‖B.toEuclideanLin (euclid m) - y‖ ≤ E
  products : ‖B * X - vecMulVec (fun i => y i) m‖ ≤ E

theorem signedSolve_fit (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (x : Word p) {D : ℝ}
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ D / Real.sqrt ρ) :
    let T := signedSolve (design B y) hρ
    SignedFit B y (estimate T) (pairs T) (D ^ 2 + (p + 1)) ((D ^ 2 + (p + 1)) / Real.sqrt ρ) := by
  let T := signedSolve (design B y) hρ
  obtain ⟨hs, hd, _⟩ := signedSolve_spec (design B y) hρ
  obtain ⟨hA, hE⟩ := signedSolve_bounds B y hρ x noise
  have h₁ := lift_block_norm hs hd
  have h₂ := design_block_norm B y hs hd
  refine ⟨?_, fun i => congrFun hd (some i), ?_, ?_, ?_, ?_⟩
  · ext i j
    exact congrFun (congrFun hs (some i)) (some j)
  · refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hA
    rw [h₁]
    nlinarith [sq_nonneg ‖pairs T‖]
  · refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hA
    rw [h₁]
    linarith [sq_nonneg ‖euclid (estimate T)‖]
  · refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hE
    rw [h₂]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hE
    rw [h₂]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem centered_split (x : Word p) (m : Fin p → ℝ) (X : Mat p p) :
    centered x m X = (1 / 4 : ℝ) •
      ((X - vecMulVec (signs x) m) + vecMulVec (signs x - m) (signs x)) := by
  ext i j
  simp only [centered_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, vecMulVec_apply, Pi.sub_apply, signs]
  ring

theorem centered_channel (B : Mat n p) (x : Word p) (m : Fin p → ℝ) (X : Mat p p) (y : Vec n) :
    B * centered x m X = (1 / 4 : ℝ) •
      ((B * X - vecMulVec (fun i => y i) m) +
        vecMulVec (fun i => (y - B.toEuclideanLin (signal x)) i) m +
        vecMulVec (fun i => (B.toEuclideanLin (signal x) - B.toEuclideanLin (euclid m)) i)
          (signs x)) := by
  rw [centered_split, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, mul_vecMulVec,
    mul_vecMulVec, mulVec_sub]
  have h : (fun i => (y - B.toEuclideanLin (signal x)) i) =
      (fun i => y i) - B *ᵥ signs x := rfl
  rw [h, sub_vecMulVec (fun i => y i), sub_add_sub_cancel]
  rfl

def liftBudget (s A E N : ℝ) : ℝ := (N + E) / 2 + (E + N * A + (N + E) * s) / 4

theorem centered_bounds (B : Mat n p) (x : Word p) (m : Fin p → ℝ) (X : Mat p p) (y : Vec n)
    {s A E N : ℝ} (hx : ‖signal x‖ ≤ s) (hm : ‖euclid m‖ ≤ A)
    (hn : ‖y - B.toEuclideanLin (signal x)‖ ≤ N)
    (hr : ‖B.toEuclideanLin (euclid m) - y‖ ≤ E)
    (hq : ‖B * X - vecMulVec (fun i => y i) m‖ ≤ E) :
    ‖B.toEuclideanLin (euclid (discrepancy x m))‖ + ‖B * centered x m X‖ ≤
      liftBudget s A E N := by
  have hd : ‖B.toEuclideanLin (signal x) - B.toEuclideanLin (euclid m)‖ ≤ N + E := by
    rw [norm_sub_rev] at hn hr
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add hn hr)
  apply add_le_add
  · change ‖B.toEuclideanLin ((1 / 2 : ℝ) • (signal x - euclid m))‖ ≤ _
    rw [map_smul, map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · rw [centered_channel B x m X y, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), one_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hq ?_)) ?_)) (by norm_num)
    · rw [frobenius_outer]
      exact mul_le_mul hn hm (norm_nonneg _) ((norm_nonneg _).trans hn)
    · rw [frobenius_outer]
      exact mul_le_mul hd hx (norm_nonneg _) ((norm_nonneg _).trans hd)

/-- A signed diagonal witness is a channel-only obstruction. In particular
it does not assume that `Y` or its Schur complement is positive. -/
def SignedWitness (B : Mat n p) (x : Word p) (K η : ℝ) : Prop :=
  ∃ (d : Fin p → ℝ) (Y : Mat p p), Yᵀ = Y ∧ (∀ i, Y i i = sign (x i) * d i) ∧
    1 / 2 ≤ ‖euclid d‖ ∧ ‖euclid d‖ + ‖Y‖ ≤ K ∧
    ‖B.toEuclideanLin (euclid d)‖ + ‖B * Y‖ ≤ η

theorem psd_energy_bound (B : Mat n p) {P : Mat p p} (hp : P.PosSemidef) :
    ‖P‖ ≤ P.trace ∧ ‖B * P‖ ^ 2 ≤ energy B P * P.trace := by
  obtain ⟨U, rfl⟩ := Shifted.psd_factor hp
  have ht : (U * Uᵀ).trace = ‖U‖ ^ 2 := by rw [trace_mul_comm, frobenius_sq_trace]
  have he : energy B (U * Uᵀ) = ‖B * U‖ ^ 2 := by
    rw [energy, ← Matrix.mul_assoc B U, Matrix.mul_assoc (B * U), ← transpose_mul,
      trace_mul_comm, frobenius_sq_trace]
  rw [ht, he, ← Matrix.mul_assoc B U]
  constructor
  · simpa only [frobenius_norm_transpose, sq] using frobenius_norm_mul U Uᵀ
  · simpa only [frobenius_norm_transpose, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul (B * U) Uᵀ) 2

/-- A failed halving also gives a signed linear obstruction. The price of
forgetting the two PSD parts is polynomial in dimension, so this reduction
is useful at very small radii, not throughout the moderate branch. -/
theorem Shifted.Witness.signed {B : Mat n p} {x : Word p} {k : ℕ} {u : ℝ}
    (hw : Shifted.Witness B x k u) (hk : 2 ≤ k) (hkn : k ≤ n) (hu : 0 ≤ u) :
    SignedWitness B x (64 * n) (64 * n * u) := by
  obtain ⟨d, P, N, hp, hn, hdiag, hlow, hhigh, hd, ht, he, _⟩ := hw
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn' := hk'.trans hkn'
  rw [trace_add] at ht
  rw [show energy B (P + N) = energy B P + energy B N by
    simp only [energy, Matrix.mul_add, Matrix.add_mul, trace_add]] at he
  have hP := psd_energy_bound B hp
  have hN := psd_energy_bound B hn
  have hmul {Q : Mat p p} (hq : Q.PosSemidef) (ht' : Q.trace ≤ 28 * n)
      (he' : energy B Q ≤ 35 * u ^ 2 / 2) : ‖B * Q‖ ≤ 23 * n * u := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (psd_energy_bound B hq).2.trans ((mul_le_mul he' ht' hq.trace_nonneg
      (by positivity)).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right (show 490 * (n : ℝ) ≤ 529 * n ^ 2 by
      nlinarith) (sq_nonneg u)]
  have h₁ := hmul hp (by linarith [hn.trace_nonneg]) (by linarith [energy_nonneg B hn])
  have h₂ := hmul hn (by linarith [hp.trace_nonneg]) (by linarith [energy_nonneg B hp])
  refine ⟨d, P - N, ?_, hdiag, ?_, ?_, ?_⟩
  · rw [transpose_sub, (isHermitian_iff_isSymm.mp hp.isHermitian).eq,
      (isHermitian_iff_isSymm.mp hn.isHermitian).eq]
  · nlinarith [norm_nonneg (euclid d)]
  · have h : ‖euclid d‖ ≤ 20 * n := le_of_sq_le_sq (by nlinarith) (by positivity)
    linarith only [h, norm_sub_le P N, hP.1, hN.1, ht, hkn', hn']
  · have h : ‖B.toEuclideanLin (euclid d)‖ ≤ 16 * u :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg u]) (by positivity)
    rw [Matrix.mul_sub]
    linarith only [h, norm_sub_le (B * P) (B * N), h₁, h₂, hu,
      mul_le_mul_of_nonneg_right hn' hu]

theorem SignedFit.witness {B : Mat n p} {y : Vec n} {m : Fin p → ℝ} {X : Mat p p}
    {A E s N K η : ℝ} (hf : SignedFit B y m X A E) {x : Word p}
    (hx : ‖signal x‖ ≤ s) (hn : ‖y - B.toEuclideanLin (signal x)‖ ≤ N)
    (hK : liftBudget s A A s ≤ K) (hη : liftBudget s A E N ≤ η)
    (herr : rounding m ≠ x) : SignedWitness B x K η := by
  refine ⟨discrepancy x m, centered x m X, ?_, centered_diag x m hf.unitDiag,
    discrepancy_large_of_error herr, ?_,
    (centered_bounds B x m X y hx hf.vector hn hf.residual hf.products).trans hη⟩
  · simp only [centered, transpose_add, transpose_vecMulVec, transpose_smul, transpose_sub, hf.symm]
  · have hI (v : Vec p) : (1 : Mat p p).toEuclideanLin v = v := by
      ext i
      change ((1 : Mat p p) *ᵥ (fun j => v j)) i = _
      rw [one_mulVec]
    have h := centered_bounds (1 : Mat p p) x m X 0 hx hf.vector
      (by simpa only [hI, zero_sub, norm_neg] using hx)
      (by simpa only [hI, sub_zero] using hf.vector)
      (by change ‖(1 : Mat p p) * X - vecMulVec (0 : Fin p → ℝ) m‖ ≤ A
          simpa using hf.matrix)
    rw [hI, one_mul] at h
    exact h.trans hK

def signedWord (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) : Word p :=
  rounding (estimate (signedSolve (design B y) hρ))

theorem measurable_signedWord (hρ : 0 < ρ) :
    Measurable (fun t : Mat n p × Vec n => signedWord t.1 t.2 hρ) := by
  have hd : Measurable (fun t : Mat n p × Vec n => design t.1 t.2) := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    cases j with
    | none => exact (show Measurable (fun t : Mat n p × Vec n => t.2 i) by fun_prop).neg
    | some j => exact measurable_fst.eval_matrix
  have he : Measurable (estimate (p := p)) :=
    Measurable.of_eval fun _ => Matrix.measurable_apply
  exact measurable_rounding.comp (he.comp ((measurable_signedSolve hρ).comp hd))

theorem SignedFit.exact {B : Mat n p} {y : Vec n} {m : Fin p → ℝ} {X : Mat p p}
    {A E N : ℝ} (hf : SignedFit B y m X A E) (x : Word p)
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ N)
    (gap : N + E < B.toEuclideanLin.singularValues (p - 1)) :
    rounding m = x := by
  by_contra h
  have hd : 1 / 2 ≤ ‖euclid (discrepancy x m)‖ := discrepancy_large_of_error h
  have hg := (mul_le_mul_of_nonneg_left hd
    (B.toEuclideanLin.singularValues_nonneg (p - 1))).trans (smallest_gain _ _)
  rw [discrepancy_channel B x m y, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hg
  have hr : ‖y - B.toEuclideanLin (euclid m)‖ ≤ E := by
    rw [norm_sub_rev]
    exact hf.residual
  linarith [norm_sub_le (y - B.toEuclideanLin (euclid m)) (y - B.toEuclideanLin (signal x))]

/-- A direct, solver-independent sufficient condition for the rounded lift alone. -/
theorem signedWord_exact (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (x : Word p) {D : ℝ}
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ D / Real.sqrt ρ)
    (gap : (D + (D ^ 2 + (p + 1))) / Real.sqrt ρ < B.toEuclideanLin.singularValues (p - 1)) :
    signedWord B y hρ = x :=
  (signedSolve_fit B y hρ x noise).exact x noise (by rwa [← add_div])

/-! ### The extreme branch -/

def noiseCutoff (n : ℕ) (ρ : ℝ) := ρ ^ (1 / (10000 * (n : ℝ)) : ℝ)

theorem noiseCutoff_ge_one (hρ : 0 < ρ) (h : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    1 ≤ noiseCutoff n ρ := by
  have h1 : 1 < ρ :=
    (Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) hρ).mp ((by positivity : 0 ≤ (n : ℝ) ^ 6).trans_lt h)
  exact Real.one_le_rpow h1.le (by positivity)

private theorem budget_bound {s A t M : ℝ} (hs : 1 ≤ s) (hA : 0 ≤ A) (ht : t ≤ A)
    (ha : s * A ≤ M) (hn : t * A ≤ M) : liftBudget s A A t ≤ 2 * M := by
  have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ s by linarith)
  unfold liftBudget
  linarith [mul_le_mul_of_nonneg_right hs hA]

theorem extreme_budgets {D : ℝ} (hD : 1 ≤ D) (hdim : p + 3 = n) (hρ : 0 < ρ) :
    let A := D ^ 2 + (p + 1 : ℝ)
    liftBudget (p + 1) A A (p + 1) ≤ 2 * (n : ℝ) ^ 2 * D ^ 2 ∧
    liftBudget (p + 1) A (A / Real.sqrt ρ) (D / Real.sqrt ρ) ≤
      2 * (n : ℝ) ^ 2 * D ^ 3 / Real.sqrt ρ := by
  let A := D ^ 2 + (p + 1 : ℝ)
  have hn : (p : ℝ) + 3 = n := by exact_mod_cast hdim
  have hs : (1 : ℝ) ≤ n := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : A ≤ (n : ℝ) * D ^ 2 := by
    unfold A
    have h2 : 1 ≤ D ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) p),
      congrArg (fun a => a * D ^ 2) hn]
  have hs' : 1 ≤ (p : ℝ) + 1 := by simp
  have h₂ : ((p : ℝ) + 1) * A ≤ (n : ℝ) ^ 2 * D ^ 2 := by
    rw [sq (n : ℝ), mul_assoc]
    exact mul_le_mul (by linarith) h₁ hA (by positivity)
  have h₃ : ((p : ℝ) + 1) * A ≤ (n : ℝ) ^ 2 * D ^ 3 :=
    h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by decide)) (by positivity))
  have h₄ : D * A ≤ (n : ℝ) ^ 2 * D ^ 3 := calc
    _ ≤ D * (n * D ^ 2) := mul_le_mul_of_nonneg_left h₁ (by linarith)
    _ = n * D ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  constructor
  · rw [mul_assoc 2]
    exact budget_bound hs' hA (by nlinarith) h₂ h₂
  · have hh := budget_bound hs' hA (show D ≤ A by unfold A; nlinarith) h₃ h₄
    refine le_trans (b := liftBudget (p + 1) A A D / Real.sqrt ρ) ?_ ?_
    · dsimp only [liftBudget, A]
      exact le_of_eq (by ring)
    · rw [mul_assoc 2]
      exact div_le_div_of_nonneg_right hh (by positivity)

def extremeBranch (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) : Finset (Word p) :=
  insert (signedWord B y hρ) (terminalList B y)

theorem card_extremeBranch (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) :
    (extremeBranch B y hρ).card ≤ p + 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_terminalList B y) 1)

def ExtremeObstruction (B : Mat n p) (x : Word p) (ρ : ℝ) : Prop :=
  let D := noiseCutoff n ρ
  B.toEuclideanLin.singularValues (p - 2) ≤ 8 * D ^ 3 / Real.sqrt ρ ∧
    SignedWitness B x (2 * (n : ℝ) ^ 2 * D ^ 2) (2 * (n : ℝ) ^ 2 * D ^ 3 / Real.sqrt ρ)

/-- The same channel obstruction covers every unsuccessful halving level
when the trial envelope is within twice the signed noise cutoff. -/
theorem Shifted.Witness.extremeObstruction {B : Mat n p} {x : Word p} {k : ℕ} {u : ℝ}
    (hw : Shifted.Witness B x k u) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : 256 ≤ n)
    (hu : 0 ≤ u) (hd : 1 ≤ noiseCutoff n ρ) (hr : u ≤ 2 * noiseCutoff n ρ / Real.sqrt ρ)
    (h₂ : B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u) : ExtremeObstruction B x ρ := by
  let D := noiseCutoff n ρ
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 64 * (n : ℝ) * 2 ≤ 2 * n ^ 2 := by nlinarith
  have hd₃ : D ≤ D ^ 3 := le_self_pow₀ hd (by decide)
  obtain ⟨d, Y, hy, hdiag, hl, hA, he⟩ := hw.signed hk hkn hu
  refine ⟨h₂.trans ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans ?_),
    d, Y, hy, hdiag, hl, hA.trans ?_, he.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_)⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hd₃]) (Real.sqrt_nonneg _)
  · exact (show 64 * (n : ℝ) ≤ 2 * n ^ 2 by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd))
  · rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul hc hd₃ (by linarith) (by positivity))
      (Real.sqrt_nonneg _)

private theorem SignedFit.extreme_list {B : Mat n p} {y : Vec n} {m : Fin p → ℝ}
    {X : Mat p p} {A : ℝ} (hf : SignedFit B y m X A (A / Real.sqrt ρ))
    (x : Word p) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ)
    (hA : A ≤ noiseCutoff n ρ ^ 2 + (p + 1))
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ noiseCutoff n ρ / Real.sqrt ρ)
    (good : ¬ExtremeObstruction B x ρ) :
    x ∈ insert (rounding m) (terminalList B y) := by
  let D := noiseCutoff n ρ
  have hD : 1 ≤ D := noiseCutoff_ge_one hρ hext
  have hE := div_le_div_of_nonneg_right hA (Real.sqrt_nonneg ρ)
  have hf' : SignedFit B y m X (D ^ 2 + (p + 1)) ((D ^ 2 + (p + 1)) / Real.sqrt ρ) :=
    ⟨hf.symm, hf.unitDiag, hf.vector.trans hA, hf.matrix.trans hA,
      hf.residual.trans hE, hf.products.trans hE⟩
  by_contra h
  have hm := mt mem_insert.mpr h
  have herr : rounding m ≠ x := fun he => hm (.inl he.symm)
  have hx : ‖signal x‖ ≤ (p : ℝ) + 1 := by
    have he : ‖signal x‖ ^ 2 = p := signs_sq x
    nlinarith
  obtain ⟨hK, hη⟩ := extreme_budgets hD hdim hρ
  apply good
  refine ⟨?_, hf'.witness hx noise hK hη herr⟩
  have h₂ : B.toEuclideanLin.singularValues (p - 2) ≤ 4 * (D / Real.sqrt ρ) := by
    by_contra! hgap
    exact hm (.inr (terminal_exact B y x noise fun _ => hgap))
  rw [← mul_div_assoc] at h₂
  refine h₂.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hd : D ≤ D ^ 3 := by simpa using pow_le_pow_right₀ hD (show 1 ≤ 3 by decide)
  change 4 * D ≤ 8 * D ^ 3
  linarith

/-- The joint event needed for the sharp tail estimate. The channel condition
is independent of `y`, the lift and the sweep. The cutoff alone cannot imply
pointwise recovery for arbitrary noise and channel. -/
theorem extreme_exact (B : Mat n p) (y : Vec n) (x : Word p) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ)
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ noiseCutoff n ρ / Real.sqrt ρ)
    (good : ¬ExtremeObstruction B x ρ) :
    x ∈ extremeBranch B y hρ :=
  (signedSolve_fit B y hρ x noise).extreme_list x hdim hρ hext le_rfl noise good

theorem pinned_extreme_exact (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p)) (x : Word (3 + p))
    (hρ : 0 < ρ) (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ)
    (noise : ‖y - A.toEuclideanLin (signal x)‖ ≤ noiseCutoff (3 + p) ρ / Real.sqrt ρ)
    (good : ¬ExtremeObstruction (A.submatrix id (Fin.natAdd 3))
      (fun j => x (Fin.natAdd 3 j)) ρ) :
    x ∈ pinUnion (fun c => extremeBranch (A.submatrix id (Fin.natAdd 3)) (pinData A y c) hρ) := by
  apply mem_pinUnion
  refine extreme_exact _ _ _ (by omega) hρ hext ?_ good
  rw [show (A.submatrix id (Fin.natAdd 3)).toEuclideanLin = freeChannel A from rfl,
    true_pins_residual]
  exact noise

/-! ### Gaussian input: unconditional absolute error and the sharper reduction -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def normalizedChannel (H : Fin n → Vec p) : Mat n p :=
  Matrix.of fun i j => H i j / Real.sqrt n

theorem normalizedChannel_apply (H : Fin n → Vec p) (v : Vec p) :
    (normalizedChannel H).toEuclideanLin v =
      (Real.sqrt n)⁻¹ • GaussianTails.channel H v := by
  ext i
  change (∑ j, H i j / Real.sqrt n * v j) = (Real.sqrt n)⁻¹ * ⟪v, H i⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem normalized_gain (H : Fin n → Vec p) (hn : 0 < n) (hp : 0 < p) :
    (GaussianTails.channel H).toLinearMap.singularValues (p - 1) ≤
      Real.sqrt n * (normalizedChannel H).toEuclideanLin.singularValues (p - 1) := by
  obtain ⟨v, hv, hg⟩ := GaussianTails.singular_direction (normalizedChannel H).toEuclideanLin
    (show p - 1 < p by omega)
  have hs := smallest_gain (GaussianTails.channel H).toLinearMap v
  rw [hv, mul_one] at hs
  rw [← hg, normalizedChannel_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact hs

def normalizedData (B : Mat n p) (x : Word p) (w : Vec n) (ρ : ℝ) : Vec n :=
  B.toEuclideanLin (signal x) + (Real.sqrt ρ)⁻¹ • w

theorem normalized_noise (B : Mat n p) (x : Word p) (w : Vec n) (ρ : ℝ) :
    ‖normalizedData B x w ρ - B.toEuclideanLin (signal x)‖ = ‖w‖ / Real.sqrt ρ := by
  rw [normalizedData, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_eq_inv_mul]

private theorem failure_union {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {failure : α × β → Prop} {bad : Set α} {noise : Set β} {r s : ℝ}
    (hb : μ.real bad ≤ r) (hw : ν.real noise ≤ s)
    (recover : ∀ H w, H ∉ bad → w ∉ noise → ¬failure (H, w)) :
    (μ.prod ν).real {z | failure z} ≤ r + s := by
  refine le_trans (measureReal_mono (s₂ := (bad ×ˢ Set.univ) ∪ (Set.univ ×ˢ noise)) ?_)
    ((measureReal_union_le _ _).trans ?_)
  · rintro ⟨H, w⟩ hf
    by_cases hH : H ∈ bad
    · exact Or.inl ⟨hH, trivial⟩
    · exact Or.inr ⟨trivial, not_not.mp fun h => recover H w hH h hf⟩
  · rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
      one_mul, mul_one]
    exact add_le_add hb hw

def gainCutoff (p : ℕ) (D ρ : ℝ) : ℝ := (D + (D ^ 2 + (p + 1))) / Real.sqrt ρ

def lowGain (n p : ℕ) (ρ : ℝ) : Set (Fin n → Vec p) :=
  {H | (normalizedChannel H).toEuclideanLin.singularValues (p - 1) ≤
    gainCutoff p (noiseCutoff n ρ) ρ}

theorem lowGain_bound (hp : 0 < p) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    let D := noiseCutoff n ρ
    let δ := gainCutoff p D ρ
    (GaussianTails.rows n p).real (lowGain n p ρ) ≤
      5 ^ p * (Real.exp (-((Real.sqrt n * D) ^ 2) / 4) * Real.sqrt 2 ^ n) +
      (1 + 2 / (δ / (2 * D))) ^ p * (Real.exp (n / 2) * (2 * δ) ^ n) := by
  let D := noiseCutoff n ρ
  let δ := gainCutoff p D ρ
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (noiseCutoff_ge_one hρ hext)
  have hδ : 0 < δ := by unfold δ gainCutoff; positivity
  have hscale : 2 * (Real.sqrt n * D) * (δ / (2 * D)) ≤ Real.sqrt n * δ := by
    apply le_of_eq
    field_simp
  refine le_trans (measureReal_mono ?_) (GaussianTails.singular_lower n
    (show p - 1 < p by omega) hδ (show 0 < δ / (2 * D) by positivity) (by positivity) hscale)
  intro H hH
  exact (normalized_gain H (by omega) hp).trans (mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg _))

private theorem signedWord_failure_of_lowGain (x : Word p) (hρ : 0 < ρ) {r : ℝ}
    (hb : (GaussianTails.rows n p).real (lowGain n p ρ) ≤ r) :
    ((GaussianTails.rows n p).prod (stdGaussian (Vec n))).real
      {z | let B := normalizedChannel z.1
           signedWord B (normalizedData B x z.2 ρ) hρ ≠ x} ≤
      r + Real.exp (-(noiseCutoff n ρ ^ 2) / 4) * Real.sqrt 2 ^ n := by
  refine failure_union hb (GaussianTails.norm_sq_upper n _) ?_
  intro H w hg hw hf
  apply hf
  refine signedWord_exact _ _ hρ x (D := noiseCutoff n ρ) ?_ (lt_of_not_ge hg)
  rw [normalized_noise]
  exact div_le_div_of_nonneg_right (le_of_sq_le_sq (lt_of_not_ge hw).le
    (by unfold noiseCutoff; positivity)) (Real.sqrt_nonneg _)

/-- An unconditional, finite-dimensional bound on the *rounded lift itself*
in the true pin branch. This net bound is for absolute error, not the
genie-relative rate, which requires the joint signed witness estimate. -/
theorem gaussian_signedWord_failure (x : Word p) (hp : 0 < p) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    let D := noiseCutoff n ρ
    let δ := gainCutoff p D ρ
    ((GaussianTails.rows n p).prod (stdGaussian (Vec n))).real
      {z | let B := normalizedChannel z.1
           signedWord B (normalizedData B x z.2 ρ) hρ ≠ x} ≤
      5 ^ p * (Real.exp (-((Real.sqrt n * D) ^ 2) / 4) * Real.sqrt 2 ^ n) +
      (1 + 2 / (δ / (2 * D))) ^ p * (Real.exp (n / 2) * (2 * δ) ^ n) +
      Real.exp (-(D ^ 2) / 4) * Real.sqrt 2 ^ n :=
  signedWord_failure_of_lowGain x hρ (lowGain_bound hp hdim hρ hext)

/-! The extra three rows leave three powers of the small-ball radius after
the sphere net. On the extreme branch this already bounds *absolute* error
by a multiple of `1 / ρ`, without any signed small-ball hypothesis. -/

private theorem cutoff_root (hn : 0 < n) (hρ : 0 < ρ) :
    noiseCutoff n ρ ^ (5000 * n) = Real.sqrt ρ := by
  rw [noiseCutoff, ← Real.rpow_mul_natCast hρ.le, Real.sqrt_eq_rpow]
  congr 1
  push_cast
  field_simp
  ring

theorem extreme_scale (hn : 16 ≤ n) (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    65536 * (n : ℝ) ≤ noiseCutoff n ρ ∧ noiseCutoff n ρ ^ (5000 * n) = Real.sqrt ρ := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  constructor
  · have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hρ).mp hext.le
    calc
      _ ≤ (2 : ℝ) ^ 16 * 2 ^ n := by
        rw [show (2 : ℝ) ^ 16 = 65536 by norm_num]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast n.lt_two_pow_self.le) (by norm_num)
      _ = (2 : ℝ) ^ ((16 : ℝ) + n) := by
        rw [← pow_add, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) ^ 6)) ^ (1 / (10000 * (n : ℝ)) : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        have h₄ := pow_le_pow_left₀ (by norm_num) hn' 4
        nlinarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (n : ℝ))]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
  · exact cutoff_root (by omega) hρ

private theorem exponential_cost {m : ℕ} {D s : ℝ} (hn : 16 ≤ n) (hm : m ≤ n)
    (hρ : 0 < ρ) (hD : 65536 * (n : ℝ) ≤ D) (hr : D ^ (5000 * n) = Real.sqrt ρ)
    (hs : D ^ 2 ≤ s) :
    5 ^ m * (Real.exp (-s / 4) * Real.sqrt 2 ^ n) ≤ 1 / ρ := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hD₀ : 0 < D := by linarith
  have hρ' : ρ = D ^ (10000 * n) := by
    rw [show 10000 * n = 5000 * n * 2 by omega, pow_mul, hr, Real.sq_sqrt hρ.le]
  have h₁ : (5 : ℝ) ^ m ≤ D ^ n :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hm).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) n)
  have h₂ : Real.sqrt 2 ^ n ≤ D ^ n :=
    pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr ⟨hD₀.le, by nlinarith⟩) n
  rw [le_div_iff₀ hρ, neg_div, Real.exp_neg,
    show 5 ^ m * ((Real.exp (s / 4))⁻¹ * Real.sqrt 2 ^ n) * ρ =
      (5 ^ m * Real.sqrt 2 ^ n * ρ) / Real.exp (s / 4) by ring,
    div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ D ^ n * D ^ n * ρ := by gcongr
    _ = D ^ (10002 * n) := by rw [hρ', ← pow_add, ← pow_add]; congr 1; omega
    _ ≤ Real.exp (s / 4) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      push_cast
      have hl := Real.log_le_sub_one_of_pos hD₀
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_right hD hD₀.le]

private theorem volume_cost {D : ℝ} (hD : 6 ≤ D) :
    Real.exp ((n : ℝ) / 2) * (2 : ℝ) ^ n ≤ D ^ n := by
  rw [div_eq_mul_one_div, Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [Real.exp_one_lt_three, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)]

private theorem three_power_cost {D : ℝ} {k : ℕ} (hρ : 0 < ρ) (hD : 1 ≤ D)
    (hr : D ^ (5000 * n) = Real.sqrt ρ) (hk : k ≤ 5000 * n) :
    D ^ k / Real.sqrt ρ ^ 3 ≤ 1 / ρ := by
  rw [show Real.sqrt ρ ^ 3 = Real.sqrt ρ * ρ by
    rw [pow_succ, Real.sq_sqrt hρ.le, mul_comm], div_mul_eq_div_div, div_le_div_iff_of_pos_right hρ,
    div_le_iff₀ (by positivity), one_mul, ← hr]
  exact pow_le_pow_right₀ hD hk

private theorem net_cost {D : ℝ} (hn : 16 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hD : 65536 * (n : ℝ) ≤ D) (hr : D ^ (5000 * n) = Real.sqrt ρ) :
    let δ := gainCutoff p D ρ
    (1 + 2 / (δ / (2 * D))) ^ p * (Real.exp (n / 2) * (2 * δ) ^ n) ≤ 1 / ρ := by
  let δ := gainCutoff p D ρ
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (p : ℝ) + 3 = n := by exact_mod_cast hdim
  have hD₀ : 0 < D := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hδ : 0 < δ := by unfold δ gainCutoff; positivity
  have hδ₁ : δ ≤ D ^ 3 / Real.sqrt ρ := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ D by linarith) (sq_nonneg D)]
  have hδ₂ : δ ≤ 1 := hδ₁.trans ((div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul, ← hr]; exact pow_le_pow_right₀ hD₁ (by omega)))
  have hsum : δ + 4 * D ≤ D ^ 2 := by nlinarith
  have hv : Real.exp ((n : ℝ) / 2) * (2 : ℝ) ^ n ≤ D ^ n := volume_cost (by linarith)
  calc
    _ = (δ + 4 * D) ^ p * (Real.exp (n / 2) * 2 ^ n) * δ ^ 3 := by
      rw [show 1 + 2 / (δ / (2 * D)) = (δ + 4 * D) / δ by field_simp; ring,
        div_pow, mul_pow, show δ ^ n = δ ^ p * δ ^ 3 by rw [← pow_add, hdim]]
      field_simp
    _ ≤ (D ^ 2) ^ p * D ^ n * (D ^ 3 / Real.sqrt ρ) ^ 3 := by gcongr
    _ = D ^ (2 * p + n + 9) / Real.sqrt ρ ^ 3 := by
      rw [div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, ← pow_add, ← pow_add]
    _ ≤ _ := three_power_cost hρ hD₁ hr (by omega)

theorem extreme_lowGain (hn : 16 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    (GaussianTails.rows n p).real (lowGain n p ρ) ≤ 2 / ρ := by
  let D := noiseCutoff n ρ
  obtain ⟨hd, hr⟩ := extreme_scale hn hρ hext
  have hs : D ^ 2 ≤ (Real.sqrt n * D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (show 1 ≤ n by omega))
  refine (lowGain_bound (by omega) hdim hρ hext).trans ?_
  exact (add_le_add (exponential_cost hn (show p ≤ n by omega) hρ hd hr hs)
    (net_cost hn hdim hρ hd hr)).trans_eq (by ring)

theorem extreme_noise (hn : 16 ≤ n) (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    Real.exp (-(noiseCutoff n ρ ^ 2) / 4) * Real.sqrt 2 ^ n ≤ 1 / ρ := by
  obtain ⟨hd, hr⟩ := extreme_scale hn hρ hext
  simpa using exponential_cost hn (Nat.zero_le n) hρ hd hr le_rfl

theorem gaussian_signedWord_exact (x : Word p) (hn : 16 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    ((GaussianTails.rows n p).prod (stdGaussian (Vec n))).real
      {z | let B := normalizedChannel z.1
           signedWord B (normalizedData B x z.2 ρ) hρ ≠ x} ≤ 3 / ρ := by
  refine (signedWord_failure_of_lowGain x hρ (extreme_lowGain hn hdim hρ hext)).trans ?_
  exact (add_le_add_right (extreme_noise hn hρ hext) _).trans_eq (by ring)

/-! ### The square Gaussian experiment with all eight assignments -/

def rawRows (j : Fin p → Fin n) (H : Channel n) : Fin n → Vec p :=
  fun i => euclid (H i ∘ j)

theorem euclid_law (n : ℕ) :
    MeasurePreserving euclid (normalVec n) (stdGaussian (Vec n)) :=
  ⟨by unfold euclid; fun_prop, map_pi_eq_stdGaussian⟩

private theorem restrict_law {j : Fin p → Fin n} (hj : Function.Injective j) :
    MeasurePreserving (fun a : MimoAllSNR.Vec n => a ∘ j) (normalVec n) (normalVec p) := by
  have hi : iIndepFun (fun i (a : MimoAllSNR.Vec n) => a i) (normalVec n) :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  refine ⟨by unfold Function.comp; fun_prop, ?_⟩
  refine ((hi.precomp hj).map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i =>
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) (j i)).map_eq)

/-- Marginal law for any fixed column restriction. No conditioning on a pin
being correct, or on the output of an earlier stage, is involved. -/
theorem rawRows_law {j : Fin p → Fin n} (hj : Function.Injective j) :
    MeasurePreserving (rawRows j) (channelLaw n) (GaussianTails.rows n p) := by
  exact measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => stdGaussian (Vec p))
    (f := fun _ a => euclid (a ∘ j)) fun _ => (euclid_law p).comp (restrict_law hj)

theorem rawRows_noise_law {j : Fin p → Fin n} (hj : Function.Injective j) :
    MeasurePreserving (Prod.map (rawRows j) euclid) ((channelLaw n).prod (normalVec n))
      ((GaussianTails.rows n p).prod (stdGaussian (Vec n))) :=
  (rawRows_law hj).prod (euclid_law n)

private theorem preimage_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {f : α → β}
    (hf : MeasurePreserving f μ ν) (S : Set β) : μ.real (f ⁻¹' S) ≤ ν.real S := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (Measure.le_map_apply hf.measurable.aemeasurable S).trans_eq (by rw [hf.map_eq])

def scaledChannel (H : Channel n) : Mat n n := normalizedChannel (rawRows id H)

def scaledData (ρ : ℝ) (y : MimoAllSNR.Vec n) : Vec n := (Real.sqrt ρ)⁻¹ • euclid y

theorem measurable_scaledChannel : Measurable (scaledChannel (n := n)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  change Measurable fun H : Channel n => H i j / Real.sqrt n
  fun_prop

theorem measurable_scaledData (ρ : ℝ) : Measurable (scaledData (n := n) ρ) := by
  unfold scaledData euclid
  fun_prop

theorem scaled_observe (hρ : 0 < ρ) (H : Channel n) (x : Word n) (w : MimoAllSNR.Vec n) :
    scaledData ρ (observe ρ H x w) = normalizedData (scaledChannel H) x (euclid w) ρ := by
  ext i
  change (Real.sqrt ρ)⁻¹ * (Real.sqrt (ρ / n) * (∑ j, H i j * signVal (x j)) + w i) =
    (∑ j, H i j / Real.sqrt n * signVal (x j)) + (Real.sqrt ρ)⁻¹ * w i
  rw [Real.sqrt_div hρ.le, mul_add, ← mul_assoc, ← mul_div_assoc,
    inv_mul_cancel₀ (by positivity), Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def poorSeparation (x : Word n) (ρ : ℝ) : Set (Fin n → Vec n) :=
  {H | ∃ q : Word n, ‖GaussianTails.channel H (signal q - signal x)‖ <
    Real.sqrt n * (2 * noiseCutoff n ρ / Real.sqrt ρ) * ‖signal q - signal x‖}

theorem poorSeparation_bound (x : Word n) (hn : 16 ≤ n) (hρ : 0 < ρ)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    (GaussianTails.rows n n).real (poorSeparation x ρ) ≤ 1 / ρ := by
  let D := noiseCutoff n ρ
  obtain ⟨hd, hr⟩ := extreme_scale hn hρ hext
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 6 ≤ D := by unfold D; linarith
  have hD₀ : 0 < D := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hs : 1 ≤ Real.sqrt ρ := by rw [← hr]; exact one_le_pow₀ hD₁
  refine (GaussianTails.finite_gain n (fun q : Word n => signal q - signal x)
    (show 0 < 2 * D / Real.sqrt ρ by positivity)).trans ?_
  rw [show Fintype.card (Word n) = 2 ^ n by simp [Word], Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (Real.exp ((n : ℝ) / 2) * 2 ^ n) * (2 * D) ^ n / Real.sqrt ρ ^ n := by
      rw [div_pow]; ring
    _ ≤ D ^ n * (D ^ 2) ^ n / Real.sqrt ρ ^ 3 := by
      have hv : Real.exp ((n : ℝ) / 2) * (2 : ℝ) ^ n ≤ D ^ n := volume_cost hD
      have hm : 2 * D ≤ D ^ 2 := by nlinarith
      gcongr
      omega
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact three_power_cost hρ hD₁ hr (by omega)

theorem sign_distance {q x : Word n} (h : q ≠ x) : 2 ≤ ‖signal q - signal x‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h₁ := PiLp.norm_apply_le (signal q - signal x) i
  change ‖sign (q i) - sign (x i)‖ ≤ _ at h₁
  refine le_trans ?_ h₁
  cases hq : q i <;> cases hx : x i <;> norm_num [sign] <;> exact (hi (hq.trans hx.symm)).elim

theorem unique_by_separation (hn : 0 < n) (hρ : 0 < ρ) {H : Channel n} {x q : Word n}
    (hH : rawRows id H ∉ poorSeparation x ρ) {v : Vec n}
    (noise : ‖v - (scaledChannel H).toEuclideanLin (signal x)‖ ≤ noiseCutoff n ρ / Real.sqrt ρ)
    (better : ‖v - (scaledChannel H).toEuclideanLin (signal q)‖ ≤
      ‖v - (scaledChannel H).toEuclideanLin (signal x)‖) : q = x := by
  by_contra h
  let D := noiseCutoff n ρ
  have hD : 0 < D := by unfold D noiseCutoff; positivity
  have hsep : Real.sqrt n * (2 * D / Real.sqrt ρ) * ‖signal q - signal x‖ ≤
      ‖GaussianTails.channel (rawRows id H) (signal q - signal x)‖ :=
    le_of_not_gt fun h' => hH ⟨q, h'⟩
  have hl : 4 * D / Real.sqrt ρ ≤
      ‖(scaledChannel H).toEuclideanLin (signal q - signal x)‖ := by
    rw [scaledChannel, normalizedChannel_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * (2 * D / Real.sqrt ρ) * 2) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (sign_distance h) (by positivity)).trans hsep) (by positivity)
  rw [map_sub] at hl
  have hu := hl.trans (norm_sub_le_norm_sub_add_norm_sub _ v _)
  rw [norm_sub_rev _ v, mul_div_assoc] at hu
  linarith [show 0 < D / Real.sqrt ρ by positivity]

def extremeList (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (hρ : 0 < ρ) :=
  pinUnion fun c => extremeBranch (A.submatrix id (Fin.natAdd 3)) (pinData A v c) hρ

theorem card_extremeList (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (hρ : 0 < ρ) :
    (extremeList A v hρ).card ≤ 8 * (p + 2) :=
  card_pinUnion _ fun _ => card_extremeBranch _ _ _

private theorem measurable_liftList {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Mat (3 + p) (3 + p)} {v : Ω → Vec (3 + p)}
    (f : Mat (3 + p) p → Vec (3 + p) → Word p)
    (hf : Measurable fun z : Mat (3 + p) p × Vec (3 + p) => f z.1 z.2)
    (ha : Measurable A) (hv : Measurable v) :
    Measurable fun t => pinUnion fun c =>
      let B := (A t).submatrix id (Fin.natAdd 3)
      let y := pinData (A t) (v t) c
      insert (f B y) (terminalList B y) := by
  have hB : Measurable fun t => (A t).submatrix id (Fin.natAdd 3) :=
    Matrix.measurable_iff.mpr fun _ _ => ha.eval_matrix
  refine (measurable_of_finite (pinUnion (p := p))).comp (Measurable.of_eval fun c => ?_)
  have hy := (measurable_pinData (p := p) (n := 3 + p) c).comp (ha.prodMk hv)
  exact (measurable_of_finite fun s : Word p × Finset (Word p) => insert s.1 s.2).comp
    ((hf.comp (hB.prodMk hy)).prodMk (measurable_terminalList hB hy))

theorem measurable_extremeList {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat (3 + p) (3 + p)}
    {v : Ω → Vec (3 + p)} (hρ : 0 < ρ) (ha : Measurable A) (hv : Measurable v) :
    Measurable fun t => extremeList (A t) (v t) hρ :=
  measurable_liftList (fun B y => signedWord B y hρ) (measurable_signedWord hρ) ha hv

theorem nonempty_extremeList (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (hρ : 0 < ρ) :
    (extremeList A v hρ).Nonempty := by
  let c : Word 3 := fun _ => false
  let q := signedWord (A.submatrix id (Fin.natAdd 3)) (pinData A v c) hρ
  exact ⟨Fin.append c q, mem_biUnion.mpr ⟨c, mem_univ _, mem_image.mpr
    ⟨q, mem_insert_self _ _, rfl⟩⟩⟩

def extremeBest (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (hρ : 0 < ρ) : Word (3 + p) :=
  (exists_min_image (extremeList A v hρ) (fun q => ‖v - A.toEuclideanLin (signal q)‖)
    (nonempty_extremeList A v hρ)).choose

theorem extremeBest_le (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (hρ : 0 < ρ)
    {x : Word (3 + p)} (hx : x ∈ extremeList A v hρ) :
    ‖v - A.toEuclideanLin (signal (extremeBest A v hρ))‖ ≤ ‖v - A.toEuclideanLin (signal x)‖ :=
  (exists_min_image (extremeList A v hρ) (fun q => ‖v - A.toEuclideanLin (signal q)‖)
    (nonempty_extremeList A v hρ)).choose_spec.2 x hx

def extremeDecoder (p : ℕ) (hρ : 0 < ρ) : Detector (3 + p) := fun z =>
  extremeBest (scaledChannel z.1) (scaledData ρ z.2) hρ

theorem measurable_extremeDecoder (p : ℕ) (hρ : 0 < ρ) : Measurable (extremeDecoder p hρ) := by
  let A := fun z : Observation (3 + p) => scaledChannel z.1
  let v := fun z : Observation (3 + p) => scaledData ρ z.2
  have ha : Measurable A := measurable_scaledChannel.comp measurable_fst
  have hv : Measurable v := (measurable_scaledData ρ).comp measurable_snd
  have hL := measurable_extremeList hρ ha hv
  have hc (q : Word (3 + p)) : Measurable fun z => ‖v z - (A z).toEuclideanLin (signal q)‖ :=
    (hv.sub (measurable_matrix_apply ha (measurable_const (a := signal q)))).norm
  exact measurable_finite_choice (fun z => exists_min_image (extremeList (A z) (v z) hρ)
    (fun q => ‖v z - (A z).toEuclideanLin (signal q)‖) (nonempty_extremeList _ _ _)) fun q =>
      ((measurable_finset_mem q).comp hL).and (Measurable.forall fun r =>
        ((measurable_finset_mem r).comp hL).imp (measurableSet_setOfPred.mp
          (measurableSet_le (hc q) (hc r))))

theorem extremeDecoder_exact (x : Word (3 + p)) (H : Channel (3 + p))
    (w : MimoAllSNR.Vec (3 + p)) (hρ : 0 < ρ)
    (hgain : rawRows (Fin.natAdd 3) H ∉ lowGain (3 + p) p ρ)
    (hsep : rawRows id H ∉ poorSeparation x ρ) (hw : ‖euclid w‖ ≤ noiseCutoff (3 + p) ρ) :
    extremeDecoder p hρ (H, observe ρ H x w) = x := by
  let A := scaledChannel H
  let v := scaledData ρ (observe ρ H x w)
  have hnoise : ‖v - A.toEuclideanLin (signal x)‖ ≤ noiseCutoff (3 + p) ρ / Real.sqrt ρ := by
    unfold v A
    rw [scaled_observe hρ, normalized_noise]
    exact div_le_div_of_nonneg_right hw (Real.sqrt_nonneg _)
  refine unique_by_separation (by omega) hρ hsep hnoise (extremeBest_le A v hρ ?_)
  refine mem_pinUnion _ _ (mem_insert.mpr (.inl (signedWord_exact _ _ hρ _
    (D := noiseCutoff (3 + p) ρ) ?_ (lt_of_not_ge hgain)).symm))
  rw [← true_pins_residual A v x] at hnoise
  exact hnoise

private theorem model_noise_bound (n : ℕ) (D : ℝ) :
    (normalVec n).real {w | D ^ 2 ≤ ‖euclid w‖ ^ 2} ≤
      Real.exp (-(D ^ 2) / 4) * Real.sqrt 2 ^ n :=
  (preimage_bound (euclid_law n) {w | D ^ 2 ≤ ‖w‖ ^ 2}).trans (GaussianTails.norm_sq_upper n _)

/-- Uniform in the transmitted word, under the original `Model` law. This is
an absolute block-error bound for the residual winner across all eight lists. -/
theorem gaussian_extreme_exact (x : Word (3 + p)) (hn : 16 ≤ 3 + p)
    (hρ : 0 < ρ) (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | extremeDecoder p hρ (z.1, observe ρ z.1 x z.2) ≠ x} ≤ 4 / ρ := by
  have hb := (preimage_bound (rawRows_law (Fin.natAdd_injective p 3)) _).trans
    (extreme_lowGain hn (show p + 3 = 3 + p by omega) hρ hext)
  have hs := (preimage_bound (rawRows_law Function.injective_id) _).trans
    (poorSeparation_bound x hn hρ hext)
  have hw := (model_noise_bound _ _).trans (extreme_noise hn hρ hext)
  refine le_trans (failure_union ((measureReal_union_le _ _).trans (add_le_add hb hs)) hw ?_)
    (by apply le_of_eq; ring)
  intro H w hH hW hf
  exact hf (extremeDecoder_exact x H w hρ (fun h => hH (.inl h)) (fun h => hH (.inr h))
    (le_of_sq_le_sq (lt_of_not_ge hW).le (zero_le_one.trans (noiseCutoff_ge_one hρ hext))))

/-- Both risks are for the same Borel decoder. This does not replace the
sharper, genie-relative channel estimate. -/
theorem gaussian_extreme_risk (hn : 16 ≤ 3 + p) (hρ : 0 < ρ)
    (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ) :
    B ρ (extremeDecoder p hρ) ≤ P ρ (extremeDecoder p hρ) ∧
      P ρ (extremeDecoder p hρ) ≤ 4 / ρ := by
  have hm := measurable_extremeDecoder p hρ
  refine ⟨B_le_P (by omega) ρ hm, risk_le_of_word_integrals ρ (isLoss_block hm) fun x => ?_⟩
  let f := fun s : Channel (3 + p) × MimoAllSNR.Vec (3 + p) =>
    extremeDecoder p hρ (s.1, observe ρ s.1 x s.2)
  have hdata : Measurable fun s : Channel (3 + p) × MimoAllSNR.Vec (3 + p) =>
      (s.1, observe ρ s.1 x s.2) := by unfold observe MimoAllSNR.signal; fun_prop
  have hf : Measurable f := hm.comp hdata
  have he : MeasurableSet {s | f s ≠ x} := (measurableSet_eq_fun hf measurable_const).compl
  have h : ((channelLaw (3 + p)).prod (normalVec (3 + p))).real {s | f s ≠ x} ≤ 4 / ρ :=
    gaussian_extreme_exact x hn hρ hext
  rw [← integral_indicator_one he] at h
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun s => ?_))) h
  change miss (f s) x = _
  by_cases hs : f s = x <;> simp [miss, Set.indicator, hs]

private theorem lift_list_miss (x : Word (3 + p)) (hρ : 0 < ρ)
    (L : Mat (3 + p) (3 + p) → Vec (3 + p) → Finset (Word (3 + p)))
    (recover : ∀ (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p)),
      ‖y - A.toEuclideanLin (signal x)‖ ≤ noiseCutoff (3 + p) ρ / Real.sqrt ρ →
      ¬ExtremeObstruction (A.submatrix id (Fin.natAdd 3)) (fun j => x (Fin.natAdd 3 j)) ρ →
      x ∈ L A y) :
    let D := noiseCutoff (3 + p) ρ
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | x ∉ L (scaledChannel z.1) (scaledData ρ (observe ρ z.1 x z.2))} ≤
      (GaussianTails.rows (3 + p) p).real
        {H | ExtremeObstruction (normalizedChannel H) (fun j => x (Fin.natAdd 3 j)) ρ} +
      Real.exp (-(D ^ 2) / 4) * Real.sqrt 2 ^ (3 + p) := by
  refine failure_union (preimage_bound (rawRows_law (Fin.natAdd_injective p 3)) _)
    (model_noise_bound _ _) ?_
  intro H w hH hW hf
  apply hf
  refine recover _ _ ?_ hH
  rw [scaled_observe hρ, normalized_noise]
  exact div_le_div_of_nonneg_right (le_of_sq_le_sq (lt_of_not_ge hW).le
    (by unfold noiseCutoff; positivity)) (Real.sqrt_nonneg _)

/-- Separate reduction for the much sharper genie-relative target. Here the
exceptional channel event includes the diagonal equations and the `s₂` test;
the loss of the pinned sweep is not charged as a single low-gain event. -/
theorem extreme_list_miss (x : Word (3 + p)) (hρ : 0 < ρ)
    (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ) :
    let D := noiseCutoff (3 + p) ρ
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | x ∉ extremeList (scaledChannel z.1) (scaledData ρ (observe ρ z.1 x z.2)) hρ} ≤
      (GaussianTails.rows (3 + p) p).real
        {H | ExtremeObstruction (normalizedChannel H) (fun j => x (Fin.natAdd 3 j)) ρ} +
      Real.exp (-(D ^ 2) / 4) * Real.sqrt 2 ^ (3 + p) :=
  lift_list_miss x hρ (fun A y => extremeList A y hρ) (fun A y => pinned_extreme_exact A y x hρ hext)

/-! ### The two-branch list on physical observations -/

def shiftedBad (x : Word p) (n : ℕ) (ρ : ℝ) : Set ((Fin n → Vec p) × Vec n) :=
  {z | Shifted.Obstruction (normalizedChannel z.1) x (Shifted.noiseRadius n ρ ‖z.2‖)}

theorem shifted_list_miss (x : Word (3 + p)) (hρ : 0 < ρ)
    (a : Observation (3 + p) → Word 3 → Word p) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | let y := observe ρ z.1 x z.2
           x ∉ Shifted.pinned ρ (scaledChannel z.1) (scaledData ρ y) (a (z.1, y))} ≤
      ((GaussianTails.rows (3 + p) p).prod (stdGaussian (Vec (3 + p)))).real
        (shiftedBad (fun j => x (Fin.natAdd 3 j)) (3 + p) ρ) +
      Real.exp (-(((3 + p : ℕ) : ℝ) ^ 9) / 4) * Real.sqrt 2 ^ (3 + p) := by
  let H := rawRows (Fin.natAdd 3) (p := p)
  let μ := (channelLaw (3 + p)).prod (normalVec (3 + p))
  let E := (Prod.map H euclid) ⁻¹' shiftedBad (fun j => x (Fin.natAdd 3 j)) (3 + p) ρ
  let F := {z : Channel (3 + p) × MimoAllSNR.Vec (3 + p) |
    ((3 + p : ℕ) : ℝ) ^ 9 ≤ ‖euclid z.2‖ ^ 2}
  have hb := preimage_bound (rawRows_noise_law (Fin.natAdd_injective p 3))
    (shiftedBad (fun j => x (Fin.natAdd 3 j)) (3 + p) ρ)
  have hw : μ.real F ≤ Real.exp (-(((3 + p : ℕ) : ℝ) ^ 9) / 4) * Real.sqrt 2 ^ (3 + p) := by
    have ht : MeasurePreserving (fun z : Channel (3 + p) × MimoAllSNR.Vec (3 + p) =>
        euclid z.2) μ (stdGaussian (Vec (3 + p))) :=
      (euclid_law _).comp measurePreserving_snd
    exact (preimage_bound ht {w | ((3 + p : ℕ) : ℝ) ^ 9 ≤ ‖w‖ ^ 2}).trans
      (GaussianTails.norm_sq_upper _ _)
  refine (measureReal_mono (s₂ := E ∪ F) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hb hw))
  rintro ⟨G, w⟩ h
  by_contra he
  rw [Set.mem_union, not_or] at he
  apply h
  refine Shifted.pinned_exact _ _ _ _ x hρ (w := ‖euclid w‖) (lt_of_not_ge he.2).le ?_ he.1
  rw [scaled_observe hρ, normalized_noise]

def pinnedList (ρ : ℝ) (z : Observation (3 + p)) (a : Word 3 → Word p) :
    Finset (Word (3 + p)) :=
  if hρ : 0 < ρ then
    if ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ then
      extremeList (scaledChannel z.1) (scaledData ρ z.2) hρ
    else Shifted.pinned ρ (scaledChannel z.1) (scaledData ρ z.2) a
  else ∅

theorem measurable_pinnedList (ρ : ℝ) {a : Observation (3 + p) → Word 3 → Word p}
    (ha : Measurable a) : Measurable fun z => pinnedList ρ z (a z) := by
  have hA : Measurable fun z : Observation (3 + p) => scaledChannel z.1 :=
    measurable_scaledChannel.comp measurable_fst
  have hv : Measurable fun z : Observation (3 + p) => scaledData ρ z.2 :=
    (measurable_scaledData ρ).comp measurable_snd
  by_cases hρ : 0 < ρ
  · simp only [pinnedList, dite_eq_left hρ]
    by_cases he : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ
    · simp only [ite_eq_left he]
      exact measurable_extremeList hρ hA hv
    · simp only [ite_eq_right he]
      exact Shifted.measurable_pinned ρ hA hv ha
  · simp only [pinnedList, dite_eq_right hρ]
    exact measurable_const

theorem card_pinnedList (ρ : ℝ) (z : Observation (3 + p)) (a : Word 3 → Word p) :
    (pinnedList ρ z a).card ≤ 8 * ((1 + max 16 (4 * Nat.clog 2 (3 + p))) * (p + 1)) := by
  unfold pinnedList
  split
  · split
    · refine (card_extremeList _ _ _).trans (Nat.mul_le_mul_left _ ?_)
      refine le_trans (b := (1 + 16) * (p + 1)) (by omega) ?_
      gcongr
      exact le_max_left _ _
    · exact Shifted.card_pinned _ _ _ _
  · simp

def tailFailureBound (n : ℕ) (x : Word p) (ρ : ℝ) : ℝ :=
  if (n : ℝ) ^ 6 < Real.logb 2 ρ then
    (GaussianTails.rows n p).real {H | ExtremeObstruction (normalizedChannel H) x ρ} +
      Real.exp (-(noiseCutoff n ρ ^ 2) / 4) * Real.sqrt 2 ^ n
  else
    ((GaussianTails.rows n p).prod (stdGaussian (Vec n))).real (shiftedBad x n ρ) +
      Real.exp (-((n : ℝ) ^ 9) / 4) * Real.sqrt 2 ^ n

/-- Neither obstruction involves a solver output or the initial estimate.
The latter is allowed to depend on the entire observed channel and data. -/
theorem pinnedList_miss (x : Word (3 + p)) (hρ : 0 < ρ)
    (a : Observation (3 + p) → Word 3 → Word p) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | let obs := (z.1, observe ρ z.1 x z.2)
           x ∉ pinnedList ρ obs (a obs)} ≤
        tailFailureBound (3 + p) (fun j => x (Fin.natAdd 3 j)) ρ := by
  by_cases he : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ
  · simpa only [pinnedList, tailFailureBound, dite_eq_left hρ, ite_eq_left he]
      using extreme_list_miss x hρ he
  · simpa only [pinnedList, tailFailureBound, dite_eq_left hρ, ite_eq_right he]
      using shifted_list_miss x hρ a

/-! ### Paying for the signed net at extreme SNR (`cubic`, §6) -/

def signedNetCost (C n p : ℕ) (ρ : ℝ) : ℝ :=
  let D := noiseCutoff n ρ
  let w := D ^ 3 / Real.sqrt ρ
  (n : ℝ) ^ (C * n ^ 2) * w ^ 5 *
    (((C : ℝ) * n ^ 4 * D ^ 2) ^ 20 * w * (1 + |Real.log w|)) ^ p

/-- The signed small-ball estimate concerns only the channel. The Gaussian
noise tail is separate. `signedNetEstimate` proves it below with `C = 1`. -/
def SignedNetEstimate (C n : ℕ) (x : Word p) (ρ : ℝ) : Prop :=
  (GaussianTails.rows n p).real {H | ExtremeObstruction (normalizedChannel H) x ρ} ≤
    signedNetCost C n p ρ

private theorem cutoff_quadratic {C : ℕ} {D : ℝ} (hn : 256 ≤ n) (hc : 1 ≤ C)
    (h : (n : ℝ) ^ (C * n) ≤ D) : 65536 * (n : ℝ) ^ 2 ≤ D := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ) ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = (n : ℝ) ^ 4 := by ring
    _ ≤ (n : ℝ) ^ (C * n) :=
      pow_le_pow_right₀ (by linarith) (by have := Nat.mul_le_mul_right n hc; omega)
    _ ≤ _ := h

private theorem cutoff_powers {C : ℕ} (hn : 256 ≤ n) (hc : 1 ≤ C) (hc' : C ≤ n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    (n : ℝ) ^ (C * n) ≤ noiseCutoff n ρ ∧ 65536 * (n : ℝ) ^ 2 ≤ noiseCutoff n ρ := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have h : (n : ℝ) ^ (C * n) ≤ noiseCutoff n ρ := calc
    _ ≤ ((2 : ℝ) ^ n) ^ (n * n) := by
      refine (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (Nat.mul_le_mul_right n hc')).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast n.lt_two_pow_self.le) _
    _ = (2 : ℝ) ^ ((n : ℝ) ^ 3) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      ring_nf
    _ ≤ ((2 : ℝ) ^ ((n : ℝ) ^ 6)) ^ (1 / (10000 * (n : ℝ)) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (show 10000 ≤ (n : ℝ) ^ 2 by nlinarith)
        (show 0 ≤ (n : ℝ) ^ 4 by positivity)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      ((Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hρ).mp hext.le) (by positivity)
  exact ⟨h, cutoff_quadratic hn hc h⟩

theorem signedNetCost_bound {C : ℕ} (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hc : 1 ≤ C) (hc' : C ≤ n) (hρ : 0 < ρ)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    signedNetCost C n p ρ ≤ 1 / Real.sqrt ρ ^ (n + 1) := by
  let D := noiseCutoff n ρ
  let w := D ^ 3 / Real.sqrt ρ
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hD, hr⟩ := extreme_scale (by omega) hρ hext
  change 65536 * (n : ℝ) ≤ D at hD
  change D ^ (5000 * n) = Real.sqrt ρ at hr
  have hD₁ : 1 ≤ D := by linarith
  have hD₀ : 0 < D := by linarith
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := by
    unfold w
    rw [div_le_iff₀ (by positivity), one_mul, ← hr]
    exact pow_le_pow_right₀ hD₁ (by omega)
  have hl : 1 + |Real.log w| ≤ D ^ 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hw.le hw')]
    unfold w
    rw [Real.log_div (by positivity) (by positivity), ← hr, Real.log_pow, Real.log_pow]
    push_cast
    nlinarith [Real.log_nonneg hD₁, mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hD₀) (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hD hD₀.le]
  have hcount : (n : ℝ) ^ (C * n ^ 2) ≤ D ^ n := by
    rw [sq n, ← Nat.mul_assoc, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (cutoff_powers hn hc hc' hρ hext).1 n
  have hcoeff : ((C : ℝ) * n ^ 4 * D ^ 2) ^ 20 * w * (1 + |Real.log w|) ≤ D ^ 142 * w := by
    have hc₀ : (C : ℝ) ≤ n := by exact_mod_cast hc'
    have hnd : (n : ℝ) ≤ D := by linarith
    calc
      _ ≤ (D * D ^ 4 * D ^ 2) ^ 20 * w * D ^ 2 := by gcongr; linarith
      _ = _ := by ring
  calc
    _ ≤ D ^ n * w ^ 5 * (D ^ 142 * w) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcount (by positivity))
        (pow_le_pow_left₀ (by positivity) hcoeff _) (by positivity) (by positivity)
    _ = (D ^ n * (D ^ 142) ^ p) * (w ^ 5 * w ^ p) := by rw [mul_pow]; ring
    _ = D ^ (n + 142 * p + 3 * (5 + p)) / Real.sqrt ρ ^ (5 + p) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      unfold w
      rw [div_pow, ← pow_mul, ← mul_div_assoc, ← pow_add]
    _ ≤ D ^ (5000 * n) / Real.sqrt ρ ^ (5 + p) :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hD₁ (by omega)) (by positivity)
    _ = _ := by rw [hr, show 5 + p = n + 1 + 1 by omega, pow_succ _ (n + 1)]; field_simp

private theorem noise_sharp_of_cutoff (hn : 256 ≤ n) (hρ : 0 < ρ)
    (hd : 65536 * (n : ℝ) ^ 2 ≤ noiseCutoff n ρ) :
    Real.exp (-(noiseCutoff n ρ ^ 2) / 4) * Real.sqrt 2 ^ n ≤
      1 / Real.sqrt ρ ^ (n + 1) := by
  let D := noiseCutoff n ρ
  change 65536 * (n : ℝ) ^ 2 ≤ D at hd
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : 2 ≤ D := by nlinarith
  have hr : D ^ (5000 * n) = Real.sqrt ρ := cutoff_root (by omega) hρ
  have hd₀ : 0 < D := by linarith
  rw [le_div_iff₀ (by positivity), neg_div, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity),
    mul_one, ← hr]
  calc
    _ ≤ D ^ n * (D ^ (5000 * n)) ^ (n + 1) := by
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨hd₀.le, by nlinarith⟩
    _ = D ^ (n + 5000 * n * (n + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ Real.exp (D ^ 2 / 4) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      push_cast
      have h : (n : ℝ) + 5000 * n * (n + 1) ≤ D / 4 := by nlinarith
      exact (mul_le_mul h (Real.log_le_self hd₀.le) (Real.log_nonneg (by linarith)) (by positivity))
        |>.trans_eq (by ring)

theorem extreme_noise_sharp (hn : 256 ≤ n) (hρ : 0 < ρ)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    Real.exp (-(noiseCutoff n ρ ^ 2) / 4) * Real.sqrt 2 ^ n ≤
      1 / Real.sqrt ρ ^ (n + 1) :=
  noise_sharp_of_cutoff hn hρ (cutoff_powers hn le_rfl (by omega) hρ hext).2

theorem extreme_list_relative {C : ℕ} (x : Word (3 + p)) (hn : 256 ≤ 3 + p)
    (hc : 1 ≤ C) (hc' : C ≤ 3 + p) (hρ : 0 < ρ)
    (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ)
    (hnet : SignedNetEstimate C (3 + p) (fun j => x (Fin.natAdd 3 j)) ρ) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | x ∉ extremeList (scaledChannel z.1) (scaledData ρ (observe ρ z.1 x z.2)) hρ} ≤
        2 / Real.sqrt ρ ^ (3 + p + 1) := by
  refine (extreme_list_miss x hρ hext).trans ?_
  exact (add_le_add (le_trans hnet (signedNetCost_bound hn (by omega) hc hc' hρ hext))
    (extreme_noise_sharp hn hρ hext)).trans_eq (by ring)

/-! ### Two weak directions in a free bucket

A product of two sphere nets suffices at width at most `n / 3`. Use a fixed
orthonormal representative of each occupied cell, not its two possibly
nonorthogonal net centers. This avoids a Wishart density assumption. -/

section Buckets

open GaussianTails (channel rows)
open Real (exp)
open scoped Real

private def pairImage (v w r : Vec p) : Vec 2 := euclid ![⟪v, r⟫, ⟪w, r⟫]

private theorem pair_law {v w : Vec p} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v, w⟫ = 0) :
    MeasurePreserving (pairImage v w) (stdGaussian (Vec p)) (stdGaussian (Vec 2)) := by
  have hm : Measurable (pairImage v w) := by
    refine (euclid_law 2).measurable.comp (Measurable.of_eval fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have he (r : Vec p) : ⟪pairImage v w r, t⟫ = ⟪r, t 0 • v + t 1 • w⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm v r,
      real_inner_comm w r]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    rfl
  have hn : ‖t 0 • v + t 1 • w‖ = ‖t‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, ho, hv, hw, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp
  calc
    _ = charFun (stdGaussian (Vec p)) (t 0 • v + t 1 • w) := by
      rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      rw [he]
    _ = _ := by rw [charFun_stdGaussian, charFun_stdGaussian, hn]

private theorem pair_mgf (n : ℕ) {v w : Vec p} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v, w⟫ = 0) {t : ℝ} (ht : 2 * t < 1) :
    mgf (fun H => ‖channel H v‖ ^ 2 + ‖channel H w‖ ^ 2) (rows n p) t =
      ((√(1 - 2 * t))⁻¹ ^ 2) ^ n := by
  have he (H : Fin n → Vec p) : ‖channel H v‖ ^ 2 + ‖channel H w‖ ^ 2 =
      ∑ i, ‖pairImage v w (H i)‖ ^ 2 := by
    rw [show ‖channel H v‖ ^ 2 = ∑ i, ⟪v, H i⟫ ^ 2 from euclid_sq _,
      show ‖channel H w‖ ^ 2 = ∑ i, ⟪w, H i⟫ ^ 2 from euclid_sq _, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [pairImage, euclid_sq, Fin.sum_univ_two]
  have hm := pair_law hv hw ho
  have h := GaussianTails.norm_sq_mgf 2 ht
  rw [← hm.map_eq, mgf, integral_map hm.measurable.aemeasurable (by fun_prop)] at h
  rw [mgf, GaussianTails.rows]
  simp_rw [he, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun r => exp (t * ‖pairImage v w r‖ ^ 2)), Fintype.card_fin]
  exact congrArg (· ^ n) h

theorem pair_smallBall (n : ℕ) {v w : Vec p} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v, w⟫ = 0) {δ : ℝ} (hδ : 0 < δ) :
    (rows n p).real {H | ‖channel H v‖ ≤ √n * δ ∧ ‖channel H w‖ ≤ √n * δ} ≤
      (exp 1 * δ ^ 2) ^ n := by
  let t := -(2 * δ ^ 2)⁻¹
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have ht' : 0 < 1 - 2 * t := by linarith
  have h := pair_mgf n hv hw ho (t := t) (by linarith)
  have h' : 0 < mgf (fun H => ‖channel H v‖ ^ 2 + ‖channel H w‖ ^ 2) (rows n p) t := by
    rw [h]; positivity
  refine le_trans (measureReal_mono ?_)
    ((measure_le_le_exp_mul_mgf (2 * n * δ ^ 2) ht (mgf_pos_iff.mp h')).trans ?_)
  · intro H hH
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hH.1 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hH.2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h₁ h₂
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [h, show -t * (2 * n * δ ^ 2) = n * 1 by dsimp [t]; field_simp,
    Real.exp_nat_mul, ← mul_pow, ← Real.sqrt_inv, Real.sq_sqrt (by positivity)]
  gcongr
  apply (inv_le_iff_one_le_mul₀ ht').mpr
  dsimp [t]
  field_simp
  nlinarith [sq_nonneg δ]

private def pairCell (n : ℕ) (a δ ε : ℝ) (c : Vec p × Vec p) : Set (Fin n → Vec p) :=
  {H | ‖channel H‖ ≤ 2 * a ∧ ∃ v w : Vec p, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 ∧
    ‖v - c.1‖ ≤ ε ∧ ‖w - c.2‖ ≤ ε ∧ ‖channel H v‖ ≤ √n * δ ∧ ‖channel H w‖ ≤ √n * δ}

private theorem pair_cell_bound (n : ℕ) {a δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hscale : 4 * a * ε ≤ √n * δ) (c : Vec p × Vec p) :
    (rows n p).real (pairCell n a δ ε c) ≤ (exp 1 * (2 * δ) ^ 2) ^ n := by
  by_cases hc : (pairCell n a δ ε c).Nonempty
  · obtain ⟨_, _, v, w, hv, hw, ho, hvc, hwc, _⟩ := hc
    refine le_trans (measureReal_mono ?_) (pair_smallBall n hv hw ho (show 0 < 2 * δ by positivity))
    rintro H ⟨hH, x, y, _, _, _, hxc, hyc, hx, hy⟩
    have h (b r s : Vec p) (hr : ‖r - b‖ ≤ ε) (hs : ‖s - b‖ ≤ ε)
        (hg : ‖channel H s‖ ≤ √n * δ) : ‖channel H r‖ ≤ √n * (2 * δ) := by
      have hd : ‖r - s‖ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
        (add_le_add hr (by rwa [norm_sub_rev]))
      have hu := ((channel H).le_opNorm (r - s)).trans
        (mul_le_mul hH hd (norm_nonneg _) (by positivity))
      rw [map_sub] at hu
      linarith [norm_sub_norm_le (channel H r) (channel H s)]
    exact ⟨h _ _ _ hvc hxc hx, h _ _ _ hwc hyc hy⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hc, measureReal_empty]
  positivity

/-- A simultaneous two-direction small-ball bound for the normalized matrix,
with a free net radius and raw operator-norm cutoff. -/
theorem bucket_singular_lower (hn : 0 < n) (hp : 2 ≤ p) {a δ ε : ℝ}
    (ha : 0 ≤ a) (hδ : 0 < δ) (hε : 0 < ε) (hscale : 4 * a * ε ≤ √n * δ) :
    (rows n p).real {H | (normalizedChannel H).toEuclideanLin.singularValues (p - 2) ≤ δ} ≤
      5 ^ p * (exp (-(a ^ 2) / 4) * √2 ^ n) +
        ((1 + 2 / ε) ^ p) ^ 2 * (exp 1 * (2 * δ) ^ 2) ^ n := by
  obtain ⟨S, hS, _, hnet⟩ := GaussianTails.sphere_net p hε
  let E := pairCell (p := p) n a δ ε
  refine le_trans (measureReal_mono (s₂ := {H | 2 * a < ‖channel H‖} ∪ ⋃ c ∈ S ×ˢ S, E c) ?_)
    ((measureReal_union_le _ _).trans (add_le_add (GaussianTails.operator_upper n p ha) ?_))
  · intro H hH
    rcases lt_or_ge (2 * a) ‖channel H‖ with h | h
    · exact Or.inl h
    let B := (normalizedChannel H).toEuclideanLin
    let i : Fin p := ⟨p - 2, by omega⟩
    let j : Fin p := ⟨p - 1, by omega⟩
    let b := rightBasis B
    have hg (l : Fin p) (hl : p - 2 ≤ l.val) : ‖channel H (b l)‖ ≤ √n * δ := by
      have he : ‖B (b l)‖ = B.singularValues l := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (B.singularValues_nonneg _),
          ← real_inner_self_eq_norm_sq, ← B.adjoint_inner_left, rightBasis_eigen,
          real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
      have hu : ‖B (b l)‖ ≤ δ := he.trans_le ((B.singularValues_antitone hl).trans hH)
      unfold B at hu
      rwa [normalizedChannel_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity)] at hu
    obtain ⟨x, hx, hv⟩ := hnet _ (b.orthonormal.1 i)
    obtain ⟨y, hy, hw⟩ := hnet _ (b.orthonormal.1 j)
    have hij : i ≠ j := by
      intro he
      have := congrArg Fin.val he
      simp only [i, j] at this
      omega
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, h, b i, b j,
      b.orthonormal.1 _, b.orthonormal.1 _, b.orthonormal.2 hij, hv, hw, hg i le_rfl,
      hg j (by dsimp [j]; omega)⟩)
  · refine (measureReal_biUnion_finset_le (S ×ˢ S) E).trans
      ((sum_le_sum (s := S ×ˢ S) fun c _ => pair_cell_bound n ha hδ hscale c).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS 2) (by positivity)

private theorem bucket_cap (n : ℕ) {T : ℝ} (hT : 64 ≤ T) :
    exp (-((√n * T) ^ 2) / 4) * √2 ^ n ≤ (2 / T ^ 14) ^ n := by
  have hT₀ : 0 < T := by linarith
  have he : exp (-(T ^ 2) / 4) ≤ 1 / T ^ 14 := by
    rw [neg_div, Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by positivity),
      ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    push_cast
    nlinarith [Real.log_le_self hT₀.le]
  rw [mul_pow, Real.sq_sqrt (by positivity),
    show -((n : ℝ) * T ^ 2) / 4 = n * (-(T ^ 2) / 4) by ring, Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((mul_le_mul he ?_ (by positivity)
    (by positivity)).trans_eq (show 1 / T ^ 14 * 2 = 2 / T ^ 14 by ring)) n
  exact Real.sqrt_le_iff.mpr (by norm_num)

private theorem two_powers {a b C : ℝ} (hn : 0 < n) (hc : 0 ≤ C)
    (ha : a ≤ C ^ n) (hb : b ≤ C ^ n) : a + b ≤ (2 * C) ^ n := by
  rw [mul_pow]
  exact (show a + b ≤ 2 * C ^ n by linarith).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity))

/-- The loss in the two nets is at most `T^(30p) ≤ T^(10n)`. The remaining
fourteen powers per row pay for a noise cutoff and the union over buckets. -/
theorem tall_bucket_gain (hn : 0 < n) (hp : 2 ≤ p) (hw : p ≤ n / 3)
    {T : ℝ} (hT : 64 ≤ T) :
    (rows n p).real {H | (normalizedChannel H).toEuclideanLin.singularValues (p - 2) ≤
      4 / T ^ 12} ≤ (2048 / T ^ 14) ^ n := by
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  have hscale : 4 * (√n * T ^ 3) * (1 / T ^ 15) ≤ √n * (4 / T ^ 12) := by
    apply le_of_eq
    field_simp
  refine (bucket_singular_lower hn hp (by positivity) (by positivity) (by positivity) hscale).trans ?_
  rw [show 2048 / T ^ 14 = 2 * (1024 / T ^ 14) by ring]
  apply two_powers hn (by positivity)
  · have h3 : T ≤ T ^ 3 := le_self_pow₀ ht' (by decide)
    have hcap := bucket_cap n (hT.trans h3)
    calc
      _ ≤ 5 ^ n * (2 / T ^ 14) ^ n := by
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (hcap.trans (pow_le_pow_left₀ (by positivity) ?_ _)) (by positivity) (by positivity)
        gcongr
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by field_simp; norm_num) _
  · have hs : ((1 + 2 / (1 / T ^ 15)) ^ p) ^ 2 ≤ (3 * T ^ 10) ^ n := by
      have hc : 1 + 2 / (1 / T ^ 15) ≤ 3 * T ^ 15 := by
        rw [div_div_eq_mul_div, div_one]
        linarith [one_le_pow₀ ht' (n := 15)]
      calc
        _ ≤ ((3 * T ^ 15) ^ p) ^ 2 := by gcongr
        _ = 3 ^ (p * 2) * T ^ (15 * (p * 2)) := by rw [← pow_mul, mul_pow, ← pow_mul]
        _ ≤ 3 ^ n * T ^ (10 * n) := mul_le_mul
          (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ ht' (by omega))
          (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, ← pow_mul]
    refine (mul_le_mul hs (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)) _) (by positivity)
      (by positivity)).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    norm_num

private theorem columns_law (n : ℕ) (s : Finset (Fin p)) :
    MeasurePreserving (fun H : Fin n → Vec p => fun i => euclid fun j => H i (s.equivFin.symm j).val)
      (rows n p) (rows n s.card) := by
  let j := fun i => (s.equivFin.symm i).val
  have hj : Function.Injective j := Subtype.val_injective.comp s.equivFin.symm.injective
  have hm : Measurable (fun v : Vec p => euclid fun i => v (j i)) := by unfold euclid; fun_prop
  refine measurePreserving_pi (fun _ : Fin n => stdGaussian (Vec p))
    (fun _ => stdGaussian (Vec s.card)) (f := fun _ v => euclid fun i => v (j i)) fun _ => ⟨hm, ?_⟩
  rw [← (euclid_law p).map_eq, Measure.map_map hm (euclid_law p).measurable]
  exact ((euclid_law s.card).comp (restrict_law hj)).map_eq

variable {L : ℕ}

def bucketObstruction (n p : ℕ) (hL : 0 < L) (δ : ℝ) : Set (Fin n → Vec p) :=
  {H | ∃ S ∈ selections L, let s := freeSet (balanced p hL) S
    2 ≤ s.card ∧ (subchannel (normalizedChannel H) s).toEuclideanLin.singularValues (s.card - 2) ≤ δ}

theorem bucketChannel_bound (hp : p ≤ n) (hL : 0 < L) (hLn : 3 * L ≤ n)
    {T : ℝ} (hT : 64 ≤ T) :
    (rows n p).real (bucketObstruction n p hL (4 / T ^ 12)) ≤ (4096 / T ^ 14) ^ n := by
  have ht : 0 < T := by linarith
  let E := fun S : Finset (Fin L) =>
    let s := freeSet (balanced p hL) S
    {H : Fin n → Vec p | 2 ≤ s.card ∧
      (subchannel (normalizedChannel H) s).toEuclideanLin.singularValues (s.card - 2) ≤ 4 / T ^ 12}
  have he (S : Finset (Fin L)) (hS : S ∈ selections L) :
      (rows n p).real (E S) ≤ (2048 / T ^ 14) ^ n := by
    let s := freeSet (balanced p hL) S
    by_cases hs : 2 ≤ s.card
    · refine le_trans (measureReal_mono ?_) ((preimage_bound (columns_law n s) _).trans
        (tall_bucket_gain (by omega) hs (free_width hL hp hLn hS) hT))
      exact fun _ h => h.2
    have : E S = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hs h.1
    rw [this, measureReal_empty]
    positivity
  have hcount : ((selections L).card : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (selections_count L).trans (Nat.pow_le_pow_right (by decide) (by omega : L ≤ n))
  refine le_trans (measureReal_mono (s₂ := ⋃ S ∈ selections L, E S)
    ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le _ E).trans
      ((sum_le_sum he).trans ?_))
  · rintro H ⟨S, hS, h⟩
    exact Set.mem_iUnion₂.mpr ⟨S, hS, h⟩
  rw [sum_const, nsmul_eq_mul, show 4096 / T ^ 14 = 2 * (2048 / T ^ 14) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right hcount (by positivity)

def bucketBad (n p : ℕ) (hL : 0 < L) (ρ : ℝ) : Set ((Fin n → Vec p) × Vec n) :=
  {z | z.1 ∈ bucketObstruction n p hL (4 * Shifted.noiseRadius n ρ ‖z.2‖)}

theorem bucketBad_bound (hp : p ≤ n) (hL : 0 < L) (hLn : 3 * L ≤ n) (hρ : 0 < ρ)
    {T : ℝ} (hT : 64 ≤ T) (hr : 2 * T ^ 13 ≤ √(ρ / n)) :
    ((rows n p).prod (stdGaussian (Vec n))).real (bucketBad n p hL ρ) ≤
      (8192 / T ^ 14) ^ n := by
  have hn : 0 < n := by omega
  have ht : 0 < T := by linarith
  have hw := (GaussianTails.norm_sq_upper n ((√n * T) ^ 2)).trans (bucket_cap n hT)
  refine le_trans (failure_union (bucketChannel_bound hp hL hLn hT) hw ?_) ?_
  · rintro H w hH hnw ⟨S, hS, hs, hg⟩
    have hnoise : ‖w‖ ≤ √n * T := le_of_sq_le_sq (lt_of_not_ge hnw).le (by positivity)
    have hu : 4 * Shifted.noiseRadius n ρ ‖w‖ ≤ 4 / T ^ 12 := by
      rw [Real.sqrt_div hρ.le, le_div_iff₀ (by positivity)] at hr
      have h : √n + ‖w‖ ≤ 2 * T * √n := by nlinarith [Real.sqrt_nonneg n]
      rw [Shifted.noiseRadius, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ T ^ 12 by positivity)]
    exact hH ⟨S, hS, hs, hg.trans hu⟩
  · rw [show 8192 / T ^ 14 = 2 * (4096 / T ^ 14) by ring]
    exact two_powers hn (by positivity) le_rfl
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) (by positivity)) n)

def bucketTailStart (η : ℝ) : ℝ := (2 * (max 64 (16384 / η)) ^ 13) ^ 2

/-- Uniformly over the two bucket counts in the papers, the probability of
any bad free submatrix, including the random noise scale, has arbitrarily
small exponential base relative to `(1 / √t)^n` for `t = ρ / n` large. -/
theorem bucketBad_relative (hp : p ≤ n) (hL : 0 < L) (hLn : 3 * L ≤ n) (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) (ht : bucketTailStart η ≤ ρ / n) :
    ((rows n p).prod (stdGaussian (Vec n))).real (bucketBad n p hL ρ) ≤
      (η / √(ρ / n)) ^ n := by
  have hn : 0 < n := by omega
  let T := (√(ρ / n) / 2) ^ (((13 : ℕ) : ℝ)⁻¹)
  have ht₀ : 0 < T := by unfold T; positivity
  have he : T ^ 13 = √(ρ / n) / 2 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hl : max 64 (16384 / η) ≤ T := by
    apply (pow_le_pow_iff_left₀ (by positivity) ht₀.le (by decide : 13 ≠ 0)).mp
    rw [he, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact Real.le_sqrt_of_sq_le ht
  have hT := (le_max_left _ _).trans hl
  have hT' := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hl)
  refine (bucketBad_bound hp hL hLn hρ hT (by linarith)).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), show √(ρ / n) = 2 * T ^ 13 by linarith]
  linarith [mul_le_mul_of_nonneg_right hT' (show 0 ≤ T ^ 13 by positivity)]

/-- The only remaining shifted channel event: no terminal bucket or
adaptive solver output is present. -/
def shiftedWitnessBad (x : Word p) (n : ℕ) (ρ : ℝ) : Set ((Fin n → Vec p) × Vec n) :=
  {z | let B := normalizedChannel z.1
       let u := Shifted.noiseRadius n ρ ‖z.2‖
       B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧
         ∃ k, smallBucketCount n / 4 < k ∧ k ≤ p ∧ Shifted.Witness B x k u}

theorem shiftedBad_le_witness (x : Word p) (hn : 12 ≤ n) (hp : p ≤ n) (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) (ht : bucketTailStart η ≤ ρ / n) :
    ((rows n p).prod (stdGaussian (Vec n))).real (shiftedBad x n ρ) ≤
      ((rows n p).prod (stdGaussian (Vec n))).real (shiftedWitnessBad x n ρ) +
        (η / √(ρ / n)) ^ n := by
  have hL : 0 < smallBucketCount n := by unfold smallBucketCount; omega
  have hb := bucketBad_relative hp hL (bucket_counts_fit hn).2 hρ hη ht
  refine le_trans (measureReal_mono (s₂ := shiftedWitnessBad x n ρ ∪ bucketBad n p hL ρ) ?_)
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hb))
  rintro z ⟨hg, hw | hs⟩
  · exact Or.inl ⟨hg, hw⟩
  · exact Or.inr hs

end Buckets

/-! ### A column argument for the signed tail

Pivot on a largest coordinate of the error vector. The other columns are
revealed in reverse order. At each column the number of new coefficients
is three less than the codimension of the Gaussian tube. Symmetry is
essential: the off-diagonal entries revealed here become auxiliary columns
of the smaller problem, rather than independent unknowns in every row. -/

namespace Signed

open GaussianTails (rows)
open scoped Real ENNReal

variable {m q M : ℕ} {R E K r : ℝ}

def lin (X : Fin m → Vec n) (v : Fin m → ℝ) : Vec n := ∑ j, v j • X j

def near (X : Fin (m + 1) → Vec n) (i : Fin (m + 1)) (d : ℝ) : Prop :=
  ∃ v : Fin (m + 1) → ℝ, v i = 1 ∧ ‖lin X v‖ < d

private theorem near_bound {X : Fin (m + 1) → Vec n} {i : Fin (m + 1)}
    (h : ¬near X i r) (v : Fin (m + 1) → ℝ) : r * |v i| ≤ ‖lin X v‖ := by
  by_cases hv : v i = 0
  · simp [hv]
  by_contra! he
  refine h ⟨(v i)⁻¹ • v, inv_mul_cancel₀ hv, ?_⟩
  have hs : lin X ((v i)⁻¹ • v) = (v i)⁻¹ • lin X v := by
    simp only [lin, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  rw [hs, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr hv), mul_comm]
  exact he

def Cover {α β : Type} (S : Set α) (P : α → β → Prop) (b : ℝ) : Prop :=
  ∃ t : Finset β, (t.card : ℝ) ≤ b ∧ ∀ x ∈ S, ∃ y ∈ t, P x y

private theorem Cover.bind {α β γ : Type} {S : Set α} {P : α → β → Prop} {Q : α → γ → Prop}
    {b c : ℝ} (h : Cover S P b) (hc : 0 ≤ c)
    (f : ∀ y, Cover {x | x ∈ S ∧ P x y} Q c) : Cover S Q (b * c) := by
  classical
  obtain ⟨t, ht, hcov⟩ := h
  unfold Cover at f
  choose u hu hucov using f
  refine ⟨t.biUnion u, (Nat.cast_le.mpr card_biUnion_le).trans ?_, ?_⟩
  · rw [Nat.cast_sum]
    refine (sum_le_sum fun y _ => hu y).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht hc
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    obtain ⟨z, hz, hxz⟩ := hucov y x ⟨hx, hxy⟩
    exact ⟨z, mem_biUnion.mpr ⟨y, hy, hz⟩, hxz⟩

private theorem interval_grid (a : ℝ) {d : ℝ} (he : 0 < E) (hd : E ≤ d) :
    ∃ t : Finset ℝ, (t.card : ℝ) ≤ 5 * d / E ∧
      ∀ x : ℝ, |x - a| ≤ d → ∃ y ∈ t, |x - y| ≤ E / 2 := by
  let f := fun k : ℕ => a - d + k * (E / 2)
  refine ⟨(range (⌊4 * d / E⌋₊ + 1)).image f, (Nat.cast_le.mpr card_image_le).trans ?_, ?_⟩
  · rw [card_range, Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (show 0 ≤ 4 * d / E by have := he.trans_le hd; positivity)
    rw [le_div_iff₀ he]
    linarith [(le_div_iff₀ he).mp h]
  · intro x hx
    let u := (x - (a - d)) / (E / 2)
    have hu : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
    have hu' : u ≤ 4 * d / E := by
      unfold u
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) he.le
    refine ⟨f ⌊u⌋₊, mem_image_of_mem _ (mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono hu'))), ?_⟩
    have h₁ := (le_div_iff₀ (by positivity : (0 : ℝ) < E / 2)).mp (Nat.floor_le hu)
    have h₂ := (div_lt_iff₀ (by positivity : (0 : ℝ) < E / 2)).mp (Nat.lt_floor_add_one u)
    unfold f u
    unfold u at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem box_cover {α ι : Type} [Fintype ι] (S : Set α) (f : α → ι → ℝ)
    {d b : ℝ} (he : 0 < E) (hd : E ≤ d) (hb : 5 * d / E ≤ b)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ j, |f x j - f y j| ≤ d) :
    Cover S (fun x (z : ι → ℝ) => ∀ j, |f x j - z j| ≤ E / 2) (b ^ Fintype.card ι) := by
  classical
  have hb₀ : 0 ≤ b := (show 0 ≤ 5 * d / E by have := he.trans_le hd; positivity).trans hb
  rcases S.eq_empty_or_nonempty with hS | ⟨y, hy⟩
  · exact ⟨∅, by simp [pow_nonneg hb₀], by simp [hS]⟩
  choose t ht hcov using fun j => interval_grid (f y j) he hd
  refine ⟨Fintype.piFinset t, ?_, fun x hx => ?_⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun j _ => (ht j).trans hb
  · choose z hz hzx using fun j => hcov j _ (h x hx y hy j)
    exact ⟨z, Fintype.mem_piFinset.mpr hz, hzx⟩

def slack (n m : ℕ) (R E : ℝ) := ((n - m : ℕ) : ℝ) * R * E

structure Fits {α ι : Type} (X : Fin m → Vec n) (R E K : ℝ) (S : Set α)
    (f : α → Fin m → ι → ℝ) (Z : α → Fin m → Fin m → ℝ) : Prop where
  aux : ∀ x ∈ S, ∀ i j, |f x i j| ≤ K
  mat : ∀ x ∈ S, ∀ i j, |Z x i j| ≤ K
  symm : ∀ x ∈ S, ∀ i j, Z x i j = Z x j i
  short : ∀ x ∈ S, ∀ y ∈ S, ∀ j,
    ‖lin X (fun i => f x i j - f y i j)‖ ≤ slack n m R E
  cond : ∀ x ∈ S, ∀ y ∈ S, ∀ j, (∀ a, |f x j a - f y j a| ≤ E) →
    ‖lin X (fun i => Z x j i - Z y j i)‖ ≤ slack n m R E

def Covers (X : Fin m → Vec n) (R E K b : ℝ) : Prop :=
  ∀ {α ι : Type} [Fintype ι], Fintype.card ι + m + 3 = n →
    ∀ (S : Set α) (f : α → Fin m → ι → ℝ) (Z : α → Fin m → Fin m → ℝ),
      Fits X R E K S f Z → Cover S (fun x (z : Fin m → Option ι → ℝ) =>
        ∀ i, |Z x i i - z i none| ≤ E ∧ ∀ j, |f x i j - z i (some j)| ≤ E) b

private theorem covers_zero (X : Fin 0 → Vec n) : Covers X R E K 1 := by
  intro α ι _ _ S _ _ _
  exact ⟨{0}, by simp, fun _ _ => ⟨0, mem_singleton_self _, fun i => Fin.elim0 i⟩⟩

private theorem drop_term (X : Fin (m + 1) → Vec n) (i : Fin (m + 1))
    (hn : m + 1 ≤ n) (hX : ‖X i‖ ≤ R) (v : Fin (m + 1) → ℝ)
    (hv : |v i| ≤ E) (h : ‖lin X v‖ ≤ slack n (m + 1) R E) :
    ‖lin (X ∘ i.succAbove) (v ∘ i.succAbove)‖ ≤ slack n m R E := by
  have ht : lin X v = v i • X i + lin (X ∘ i.succAbove) (v ∘ i.succAbove) :=
    Fin.sum_univ_succAbove _ i
  have hw : ‖v i • X i‖ ≤ R * E := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hX hv (abs_nonneg _) ((norm_nonneg _).trans hX)
  rw [eq_sub_of_add_eq' ht.symm]
  refine (norm_sub_le _ _).trans ((add_le_add h hw).trans_eq ?_)
  rw [slack, slack, show n - m = n - (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

private theorem pivot_diameter {X : Fin (m + 1) → Vec n} {i : Fin (m + 1)}
    (hn : (n : ℝ) ≤ R) (hR : 16 ≤ R) (he : 0 < E) (hr : 0 < r)
    (hl : K * r ≤ E ∨ ¬near X i (r / R)) {v : Fin (m + 1) → ℝ}
    (hv : |v i| ≤ 2 * K) (hw : ‖lin X v‖ ≤ slack n (m + 1) R E) :
    |v i| ≤ R ^ 3 * E / r := by
  have hR₀ : 0 < R := by linarith
  rw [le_div_iff₀ hr]
  rcases hl with hl | hl
  · have h3 : 2 ≤ R ^ 3 := (show 2 ≤ R by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))
    linarith [mul_le_mul_of_nonneg_right hv hr.le, mul_le_mul_of_nonneg_right h3 he.le]
  · have h := (near_bound hl v).trans hw
    rw [div_mul_eq_mul_div, div_le_iff₀ hR₀] at h
    rw [mul_comm]
    refine h.trans ?_
    have hnm : ((n - (m + 1) : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
    unfold slack
    linarith only [mul_le_mul_of_nonneg_right hnm (show 0 ≤ R ^ 2 * E by positivity)]

set_option maxHeartbeats 600000 in
private theorem covers_step {X : Fin (m + 1) → Vec n} {i : Fin (m + 1)} {b : ℝ}
    (hn : (n : ℝ) ≤ R) (hR : 16 ≤ R) (he : 0 < E) (hr : 0 < r) (hr' : r ≤ 1)
    (hX : ‖X i‖ ≤ R) (hl : K * r ≤ E ∨ ¬near X i (r / R)) (hb : 0 ≤ b)
    (htail : Covers (X ∘ i.succAbove) R E K b) :
    Covers X R E K ((R ^ 4 / r) ^ (n - (m + 1) - 2) * b) := by
  classical
  intro α ι inst hdim S f Z hf
  have hR₀ : 0 < R := by linarith
  let d := R ^ 3 * E / r
  let C := R ^ 4 / r
  have hc : 0 < C := by unfold C; positivity
  have hd : E ≤ d := by
    unfold d
    rw [le_div_iff₀ hr, mul_comm E]
    exact mul_le_mul_of_nonneg_right (hr'.trans (one_le_pow₀ (by linarith))) he.le
  have hdc : 5 * d / E ≤ C := by
    unfold d C
    field_simp
    linarith
  have hclose {x y z : ℝ} (hx : |x - z| ≤ E / 2) (hy : |y - z| ≤ E / 2) :
      |x - y| ≤ E := by
    linarith [abs_sub_le x z y, abs_sub_comm z y]
  rw [show n - (m + 1) - 2 = Fintype.card ι + 1 by omega, pow_succ, mul_assoc]
  have haux := box_cover S (fun x => f x i) he hd hdc (by
    intro x hx y hy j
    exact pivot_diameter hn hR he hr hl ((abs_sub _ _).trans
      (by linarith [hf.aux x hx i j, hf.aux y hy i j])) (hf.short x hx y hy j))
  refine haux.bind (by positivity) fun u => ?_
  let A := {x | x ∈ S ∧ ∀ j, |f x i j - u j| ≤ E / 2}
  have hdiag := box_cover A (fun x (_ : Unit) => Z x i i) he hd hdc (by
    rintro x ⟨hx, hxu⟩ y ⟨hy, hyu⟩ _
    exact pivot_diameter hn hR he hr hl ((abs_sub _ _).trans
      (by linarith [hf.mat x hx i i, hf.mat y hy i i]))
      (hf.cond x hx y hy i fun j => hclose (hxu j) (hyu j)))
  rw [Fintype.card_unit, pow_one] at hdiag
  refine hdiag.bind hb fun v => ?_
  let T := {x | x ∈ A ∧ ∀ j, |Z x i i - v j| ≤ E / 2}
  let g := fun x (j : Fin m) (a : Option ι) =>
    a.elim (Z x i (i.succAbove j)) (f x (i.succAbove j))
  let W := fun x (j l : Fin m) => Z x (i.succAbove j) (i.succAbove l)
  have hfit : Fits (X ∘ i.succAbove) R E K T g W := by
    refine ⟨?_, fun x hx j l => hf.mat x hx.1.1 _ _,
      fun x hx j l => hf.symm x hx.1.1 _ _, ?_, ?_⟩
    · intro x hx j a
      cases a with
      | none => exact hf.mat x hx.1.1 _ _
      | some a => exact hf.aux x hx.1.1 _ _
    · intro x hx y hy a
      cases a with
      | none =>
        exact drop_term (E := E) X i (by omega) hX (fun j => Z x i j - Z y i j)
          (hclose (hx.2 ()) (hy.2 ())) (hf.cond x hx.1.1 y hy.1.1 i
            fun j => hclose (hx.1.2 j) (hy.1.2 j))
      | some a =>
        exact drop_term (E := E) X i (by omega) hX (fun j => f x j a - f y j a)
          (hclose (hx.1.2 a) (hy.1.2 a)) (hf.short x hx.1.1 y hy.1.1 a)
    · intro x hx y hy j hj
      refine drop_term (E := E) X i (by omega) hX
        (fun l => Z x (i.succAbove j) l - Z y (i.succAbove j) l) ?_
        (hf.cond x hx.1.1 y hy.1.1 (i.succAbove j) fun a => hj (some a))
      rw [hf.symm x hx.1.1, hf.symm y hy.1.1]
      exact hj none
  obtain ⟨t, ht, hcov⟩ := htail (by rw [Fintype.card_option]; omega) T g W hfit
  let head := fun a : Option ι => a.elim (v ()) u
  let tail := fun (z : Fin m → Option (Option ι) → ℝ) j (a : Option ι) => z j (a.map some)
  let put := fun z => i.insertNth (α := fun _ => Option ι → ℝ) head (tail z)
  refine ⟨t.image put, (Nat.cast_le.mpr card_image_le).trans ht, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := hcov x hx
  refine ⟨put z, mem_image_of_mem _ hz, (Fin.forall_iff_succAbove i).mpr ⟨?_, ?_⟩⟩
  · rw [show put z i = head from Fin.insertNth_apply_same ..]
    exact ⟨(hx.2 ()).trans (by linarith), fun a => (hx.1.2 a).trans (by linarith)⟩
  · intro j
    rw [show put z (i.succAbove j) = tail z j from Fin.insertNth_apply_succAbove ..]
    exact ⟨(hxz j).1, fun a => (hxz j).2 (some a)⟩

structure Scale (n M : ℕ) (R E K : ℝ) : Prop where
  large : 256 ≤ R
  dim : (n : ℝ) ≤ R
  count : (M : ℝ) + 1 ≤ R
  pos : 0 < E
  small : E ≤ 1
  floor : R⁻¹ ^ M ≤ E
  cap : K * R⁻¹ ^ M ≤ E

private theorem last_scale (M : ℕ) (R : ℝ) (P : ℝ → Prop) (h : P 1) :
    ∃ k : Fin (M + 1), P (R⁻¹ ^ k.val) ∧ (k.val = M ∨ ¬P (R⁻¹ ^ k.val / R)) := by
  classical
  let S := (range (M + 1)).filter fun j => P (R⁻¹ ^ j)
  have hs : S.Nonempty := ⟨0, by simp [S, h]⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image S id hs
  obtain ⟨hk, hp⟩ := mem_filter.mp hk
  have hk' := mem_range.mp hk
  refine ⟨⟨k, hk'⟩, hp, or_iff_not_imp_left.mpr fun hne h' => ?_⟩
  have hmem : k + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by change k ≠ M at hne; omega),
    by rw [pow_succ, ← div_eq_mul_inv]; exact h'⟩
  exact (Nat.lt_succ_self k).not_ge (hmax _ hmem)

private theorem near_mono {X : Fin (m + 1) → Vec n} {i : Fin (m + 1)} {a b : ℝ}
    (h : near X i a) (hle : a ≤ b) : near X i b := by
  obtain ⟨v, hv, ht⟩ := h
  exact ⟨v, hv, ht.trans_le hle⟩

private theorem near_scale {X : Fin (m + 1) → Vec n} {i : Fin (m + 1)} {A : ℝ}
    (hs : Scale n M R E K) (hx : ‖X i‖ ≤ R) (ha : E ≤ A) (hw : 1 ≤ A ∨ near X i A) :
    ∃ k : Fin (M + 1), let r := R⁻¹ ^ k.val
      r ≤ A ∧ near X i (2 * R * r) ∧ (K * r ≤ E ∨ ¬near X i (r / R)) := by
  have hR := hs.large
  have hR₀ : 0 < R := by linarith
  obtain ⟨k, hk, hu⟩ := last_scale M R (fun r => near X i (2 * R * r)) (by
    refine ⟨Pi.single i 1, by simp, ?_⟩
    rw [show lin X (Pi.single i 1) = X i by simp [lin, Pi.single_apply, ite_smul]]
    linarith)
  refine ⟨k, ?_⟩
  let r := R⁻¹ ^ k.val
  have hr : 0 < r := by unfold r; positivity
  rcases hu with hu | hu
  · rw [hu] at hk ⊢
    exact ⟨hs.floor.trans ha, hk, .inl hs.cap⟩
  have ht : ¬near X i r := fun h => hu (near_mono h (show r ≤ 2 * R * (r / R) by
    field_simp; linarith))
  refine ⟨?_, hk, .inr fun h => ht (near_mono h (div_le_self hr.le (by linarith)))⟩
  rcases hw with hw | hw
  · exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))).trans hw
  · exact le_of_not_gt fun h => ht (near_mono hw h.le)

private theorem tube_cost (i : Fin (m + 1)) (D : Set (Fin m → Vec n)) (hn : m < n)
    (hR : 256 ≤ R) (hr : 0 < r) :
    (rows (m + 1) n).real {X | near X i (2 * R * r) ∧ X ∘ i.succAbove ∈ D} ≤
      (rows m n).real D * (R ^ 2 * r) ^ (n - m) := by
  have hR₀ : 0 < R := by linarith
  rcases le_or_gt 1 (R ^ 2 * r) with h | h
  · have hl := preimage_bound (GaussianTails.restrict_rows (n := n) i.succAbove_right_injective) D
    exact (measureReal_mono (fun _ hx => hx.2)).trans
      (hl.trans (le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ h)))
  let d := 2 * R * r
  let l := n - m
  have hd : 0 < d := by unfold d; positivity
  have he : Real.exp (1 / 2) * d ≤ R ^ 2 * r := by
    have ht : Real.exp (1 / 2) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num :
      (1 : ℝ) / 2 ≤ 1)).trans Real.exp_one_lt_three.le
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 2 * Real.exp (1 / 2) ≤ R by linarith) (show 0 ≤ R * r by positivity)]
  let T := {z : Vec n × (Fin m → Vec n) |
    ∃ c : Fin m → ℝ, ‖z.1 - ∑ j, c j • z.2 j‖ < √l * d}
  have ht : MeasurableSet T := by
    apply IsOpen.measurableSet
    simp only [T, Set.ofPred_exists]
    exact isOpen_iUnion fun c => isOpen_lt (by fun_prop) continuous_const
  have hp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => stdGaussian (Vec n)) i
  have hbound := GaussianTails.tube_inter (μ := stdGaussian (Vec n)) (ν := rows m n) ht D
    (fun X => GaussianTails.row_tube X (show m + l ≤ n by unfold l; omega) hd (he.trans h.le))
  refine (measureReal_mono ?_).trans ((preimage_bound hp _).trans
    (hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) measureReal_nonneg)))
  rintro X ⟨⟨v, hv, hv'⟩, hD⟩
  refine ⟨⟨fun j => -v (i.succAbove j), ?_⟩, trivial, hD⟩
  change ‖X i - ∑ j, -v (i.succAbove j) • X (i.succAbove j)‖ < _
  rw [lin, Fin.sum_univ_succAbove _ i, hv, one_smul] at hv'
  simp only [neg_smul, sum_neg_distrib, sub_neg_eq_add]
  exact hv'.trans_le (le_mul_of_one_le_left hd.le (Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ l by unfold l; omega))))

private theorem tube_cancel (hR : 256 ≤ R) (hr : 0 < r) (hm : m + 3 ≤ n) :
    (R ^ 2 * r) ^ (n - m) * (R ^ 4 / r) ^ (n - (m + 1) - 2) ≤
      (R ^ 6) ^ n * r ^ 3 := by
  let h := n - (m + 1) - 2
  calc
    _ = ((R ^ 2) ^ (n - m) * (R ^ 4) ^ h) * r ^ 3 := by
      rw [mul_pow, div_pow, show r ^ (n - m) = r ^ h * r ^ 3 by
        rw [← pow_add, show h + 3 = n - m by unfold h; omega]]
      unfold h
      field_simp
    _ ≤ ((R ^ 2) ^ n * (R ^ 4) ^ n) * r ^ 3 := by
      have h₁ : 1 ≤ R := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (one_le_pow₀ h₁) (Nat.sub_le _ _))
        (pow_le_pow_right₀ (one_le_pow₀ h₁) (by unfold h; omega))
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow, ← pow_add]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Set Ω} {c : ℝ}

/-- Test the expected cover cost on arbitrary sets of remaining columns.
This avoids any selection or measurability assumption on the nets themselves. -/
private def Charge (μ : Measure Ω) (S : Set Ω) (f : Ω → Fin m → Vec n) (R E K c : ℝ) : Prop :=
  ∀ (D : Set (Fin m → Vec n)) (b : ℝ), 0 ≤ b → (∀ X ∈ D, Covers X R E K b) →
    μ.real (S ∩ f ⁻¹' D) ≤ (rows m n).real D * (c * b)

private theorem charge_step {f : Ω → Fin (m + 1) → Vec n} {A : ℝ}
    (hs : Scale n M R E K) (hm : m + 4 ≤ n) (hc : 0 ≤ c)
    (h : Charge μ S f R E K c) (i : Fin (m + 1)) (hX : ∀ z ∈ S, ‖f z i‖ ≤ R)
    (ha : E ≤ A) (hw : ∀ z ∈ S, 1 ≤ A ∨ near (f z) i A) :
    Charge μ S (fun z => f z ∘ i.succAbove) R E K (c * (R ^ 7) ^ n * A ^ 3) := by
  intro D b hb hD
  have hR := hs.large
  have hR₀ : 0 < R := by linarith
  have hA := hs.pos.trans_le ha
  let T := fun k : Fin (M + 1) =>
    let r := R⁻¹ ^ k.val
    {X : Fin (m + 1) → Vec n | X ∘ i.succAbove ∈ D ∧ ‖X i‖ ≤ R ∧
      r ≤ A ∧ near X i (2 * R * r) ∧ (K * r ≤ E ∨ ¬near X i (r / R))}
  let V := fun k => S ∩ f ⁻¹' T k
  have hu (k : Fin (M + 1)) :
      μ.real (V k) ≤ (rows m n).real D * (c * b) * ((R ^ 6) ^ n * A ^ 3) := by
    let r := R⁻¹ ^ k.val
    have hr : 0 < r := by unfold r; positivity
    by_cases hle : r ≤ A
    · have hr' : r ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      have hu := h (T k) _ (show 0 ≤ (R ^ 4 / r) ^ (n - (m + 1) - 2) * b by positivity)
        (fun X hx => covers_step hs.dim (by linarith) hs.pos hr hr' hx.2.1 hx.2.2.2.2 hb
          (hD _ hx.1))
      have hl : (rows (m + 1) n).real (T k) ≤ (rows m n).real D * (R ^ 2 * r) ^ (n - m) :=
        (measureReal_mono (s₂ := {X | near X i (2 * R * r) ∧ X ∘ i.succAbove ∈ D})
          (fun _ hx => ⟨hx.2.2.2.1, hx.1⟩)).trans
          (tube_cost i D (by omega) hR hr)
      refine hu.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_)
      have hcost := (tube_cancel hR hr (show m + 3 ≤ n by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle 3) (by positivity))
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hcost
        (show 0 ≤ (rows m n).real D * (c * b) by positivity))
    · have hz : V k = ∅ := Set.eq_empty_of_forall_notMem fun _ hz => hle hz.2.2.2.1
      rw [hz, measureReal_empty]
      positivity
  refine (measureReal_mono (s₂ := ⋃ k, V k) ?_).trans
    ((measureReal_iUnion_fintype_le V).trans ((sum_le_sum fun k _ => hu k).trans ?_))
  · rintro z ⟨hz, hz'⟩
    obtain ⟨k, hk, hp, hl⟩ := near_scale hs (hX z hz) ha (hw z hz)
    exact Set.mem_iUnion.mpr ⟨k, hz, hz', hX z hz, hk, hp, hl⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hl := hs.count.trans (le_self_pow₀ (by linarith) (show n ≠ 0 by omega))
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [show R ^ 7 = R * R ^ 6 by ring, mul_pow R]
    ring

private theorem charge_all {f : Ω → Fin m → Vec n}
    (hs : Scale n M R E K) (hm : m + 3 ≤ n) (hc : 0 ≤ c)
    (h : Charge μ S f R E K c) (hX : ∀ z ∈ S, ∀ i, ‖f z i‖ ≤ R) :
    μ.real S ≤ c * ((R ^ 7) ^ n) ^ m := by
  induction m generalizing c with
  | zero =>
    have hu := h Set.univ 1 zero_le_one fun X _ => covers_zero X
    simpa using hu
  | succ m ih =>
    have hR₀ : 0 < R := by linarith [hs.large]
    have hp := charge_step hs (by omega) hc h 0 (fun z hz => hX z hz _) hs.small
      (fun _ _ => .inl le_rfl)
    rw [one_pow, mul_one] at hp
    refine (ih (by omega) (by positivity) hp (fun z hz j => hX z hz _)).trans_eq ?_
    rw [pow_succ]
    ring

private theorem charge_of_fibers {T : Set (Ω × (Fin m → Vec n))}
    (ht : MeasurableSet T) (hc : 0 ≤ c)
    (hf : ∀ X b, 0 ≤ b → Covers X R E K b → μ.real {z | (z, X) ∈ T} ≤ c * b) :
    Charge (μ.prod (rows m n)) T Prod.snd R E K c := by
  intro D b hb hD
  let F := {X | μ.real {z | (z, X) ∈ T} ≤ c * b}
  have hm : MeasurableSet F := measurableSet_le
    (measurable_measure_prodMk_right (μ := μ) ht).ennreal_toReal measurable_const
  let U := T ∩ (Set.univ ×ˢ F)
  have hu : MeasurableSet U := ht.inter (MeasurableSet.univ.prod hm)
  refine (measureReal_mono (s₂ := U ∩ (Set.univ ×ˢ D))
    (fun z hz => ⟨⟨hz.1, trivial, hf _ b hb (hD _ hz.2)⟩, trivial, hz.2⟩)).trans
    (GaussianTails.tube_inter hu D fun X => ?_)
  by_cases hx : X ∈ F
  · exact (measureReal_mono (s₂ := {z | (z, X) ∈ T}) (fun _ hz => hz.1)).trans hx
  · have he : {z | (z, X) ∈ U} = ∅ := Set.eq_empty_of_forall_notMem fun _ hz => hx hz.2.2
    rw [he, measureReal_empty]
    positivity

/-- Integration of the complete triangular net over independent Gaussian columns.
One short combination gains three powers of `A`, even after paying for the
auxiliary coefficients and symmetric matrix. Only `T`, not the selected covers
or their costs, needs to be measurable. -/
theorem integrate_cover {T : Set (Ω × (Fin (m + 1) → Vec n))} {A : ℝ}
    (hs : Scale n M R E K) (hm : m + 4 ≤ n) (hc : 0 ≤ c) (ha : E ≤ A)
    (ht : MeasurableSet T) (hX : ∀ z ∈ T, ∀ i, ‖z.2 i‖ ≤ R)
    (hw : ∀ z ∈ T, ∃ i, near z.2 i A)
    (hf : ∀ X b, 0 ≤ b → Covers X R E K b → μ.real {z | (z, X) ∈ T} ≤ c * b) :
    (μ.prod (rows (m + 1) n)).real T ≤
      ((m + 1 : ℕ) : ℝ) * (c * ((R ^ 7) ^ n) ^ (m + 1) * A ^ 3) := by
  have h := charge_of_fibers ht hc hf
  have hR : 0 < R := by linarith [hs.large]
  have hA := hs.pos.trans_le ha
  let U := fun i => {z | z ∈ T ∧ near z.2 i A}
  have hb (i : Fin (m + 1)) : (μ.prod (rows (m + 1) n)).real (U i) ≤
      c * ((R ^ 7) ^ n) ^ (m + 1) * A ^ 3 := by
    have hi : Charge (μ.prod (rows (m + 1) n)) (U i) Prod.snd R E K c :=
      fun D b hb hD => (measureReal_mono (s₂ := T ∩ Prod.snd ⁻¹' D)
        (fun _ hz => ⟨hz.1.1, hz.2⟩)).trans (h D b hb hD)
    have hstep := charge_step hs hm hc hi i (fun z hz => hX z hz.1 i) ha
      (fun _ hz => .inr hz.2)
    refine (charge_all hs (by omega) (by positivity) hstep (fun z hz j => hX z hz.1 _)).trans_eq ?_
    rw [pow_succ _ m]
    ring
  refine (measureReal_mono (s₂ := ⋃ i, U i) ?_).trans
    ((measureReal_iUnion_fintype_le U).trans ((sum_le_sum fun i _ => hb i).trans_eq ?_))
  · intro z hz
    obtain ⟨i, hi⟩ := hw z hz
    exact Set.mem_iUnion.mpr ⟨i, hz, hi⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Deleting *any* pivot from a channel with a weak two-plane leaves
a short combination. Column dilations of size at least one preserve the
bound on the undilated columns; no random singular basis is used. -/
theorem near_of_second {B : Mat n (m + 2)} {X : Fin (m + 1) → Vec n} {δ A : ℝ}
    (i : Fin (m + 2)) (β : Fin (m + 1) → ℝ) (hβ : ∀ j, 1 ≤ β j)
    (hX : ∀ k j, B k (i.succAbove j) = β j * X j k / √n)
    (hn : m + 2 ≤ n) (h₂ : B.toEuclideanLin.singularValues (m + 2 - 2) ≤ δ)
    (ha : (n : ℝ) * δ < A) : ∃ j, near X j A := by
  let H := fun k => euclid (B k)
  have he : (GaussianTails.channel H).toLinearMap = B.toEuclideanLin := by
    rw [GaussianTails.channel_eq_matrix]
    rfl
  rw [← he] at h₂
  obtain ⟨W, hr, hw⟩ := GaussianTails.manySmall_of_singular
    (show m + 2 - 2 < m + 2 by omega) h₂
  let f : Vec (m + 2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
  have hd : 1 ≤ Module.finrank ℝ (W ⊓ f.ker : Submodule ℝ (Vec (m + 2))) := by
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W f.ker
    have h₂ := (W ⊔ f.ker : Submodule ℝ (Vec (m + 2))).finrank_le
    have h₃ := f.finrank_range_add_finrank_ker
    have h₄ : Module.finrank ℝ f.range ≤ 1 := by simpa using f.range.finrank_le
    rw [finrank_euclideanSpace_fin] at h₂ h₃
    have h₅ : 2 ≤ Module.finrank ℝ W := le_trans (by omega : 2 ≤ m + 2 - (m + 2 - 2)) hr
    linarith! only [h₁, h₂, h₃, h₄, h₅]
  obtain ⟨l, v, hv, hl, hv₀, hs⟩ := GaussianTails.high_leverage _ (by decide : 0 < 1) hd hn
  have hi : v i = 0 := hv.2
  have hli : l ≠ i := by
    intro h
    rw [h, hi] at hl
    exact (sq_pos_of_pos hv₀).ne hl
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli
  let u := fun j => β j * v (i.succAbove j)
  have hn₀ : 0 < n := by omega
  have hlin : lin X u = √n • GaussianTails.channel H v := by
    ext k
    change (EuclideanSpace.projₗ k : Vec n →ₗ[ℝ] ℝ) (∑ j, u j • X j) = √n * ⟪v, H k⟫
    rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_succAbove (fun l => H k l * v l) i, hi, mul_zero, zero_add, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change β a * v (i.succAbove a) * X a k = √n * (B k (i.succAbove a) * v (i.succAbove a))
    rw [hX]
    field_simp
  have ha₀ := (mul_nonneg (Nat.cast_nonneg n)
    ((GaussianTails.channel H).toLinearMap.singularValues_nonneg _ |>.trans h₂)).trans_lt ha
  have ht : √n * δ < A * ‖v‖ := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < √n)).mp
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    norm_num at hs
    exact ha.trans_le ((le_mul_of_one_le_right ha₀.le hs).trans_eq (by ring))
  have hu : ‖v‖ ^ 2 ≤ |u j| := by
    unfold u
    rw [hl]
    exact (le_mul_of_one_le_left (sq_nonneg _) (hβ j)).trans (le_abs_self _)
  refine ⟨j, Classical.byContradiction fun h => ?_⟩
  have hg := near_bound h u
  rw [hlin, norm_smul, Real.norm_of_nonneg (by positivity)] at hg
  have hh := hg.trans (mul_le_mul_of_nonneg_left (hw v hv.1) (Real.sqrt_nonneg _))
  linarith only [hh, mul_le_mul_of_nonneg_left hu ha₀.le, mul_lt_mul_of_pos_right ht hv₀]

/-! ### Independent dilations and the pivot fiber -/

def band : Measure ℝ := volume.restrict (Set.Icc 1 2)

instance : IsProbabilityMeasure band := by
  constructor
  norm_num [band, Real.volume_Icc]

abbrev Point (n q : ℕ) := MimoAllSNR.Vec n × (Fin q → ℝ)

def pivotLaw (n q : ℕ) : Measure (Point n q) :=
  (normalVec n).prod (Measure.pi fun _ => band)

instance : IsProbabilityMeasure (pivotLaw n q) := by unfold pivotLaw; infer_instance

private theorem gaussian_interval (a : ℝ) (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Set.Icc (a - r) (a + r)) ≤ 2 * r := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hl (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine (mul_le_mul ?_ ?_ (Real.exp_pos _).le zero_le_one).trans_eq (one_mul (1 : ℝ))
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
    · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  refine (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => hl x)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  ring

private theorem interval_box {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ a r : ℝ, 0 ≤ r → ν.real (Set.Icc (a - r) (a + r)) ≤ 2 * r)
    (a d : Fin q → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (Measure.pi (fun _ : Fin q => ν)).real
      (Set.univ.pi fun j => Set.Icc (a j - d j) (a j + d j)) ≤ ∏ j, 2 * d j := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => h _ _ (hd j))

private theorem pivot_box (T : Set (Point n q)) (d : Fin q → ℝ)
    (hr : 0 ≤ r) (hd : ∀ j, 0 ≤ d j)
    (hg : ∀ z ∈ T, ∀ y ∈ T, ‖euclid z.1 - euclid y.1‖ ≤ r)
    (hb : ∀ z ∈ T, ∀ y ∈ T, ∀ j, |z.2 j - y.2 j| ≤ d j) :
    (pivotLaw n q).real T ≤ (2 * r) ^ n * ∏ j, 2 * d j := by
  have hband (a r : ℝ) (h : 0 ≤ r) : band.real (Set.Icc (a - r) (a + r)) ≤ 2 * r := by
    rw [measureReal_def, band, Measure.restrict_apply measurableSet_Icc]
    refine (ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono Set.inter_subset_left)).trans_eq ?_
    rw [← measureReal_def, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [measureReal_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun j _ => mul_nonneg (by norm_num) (hd j))
  have h₁ := interval_box (ν := gaussianReal 0 1) (fun a _ => gaussian_interval a)
    y.1 (fun _ => r) (fun _ => hr)
  rw [prod_const, card_univ, Fintype.card_fin] at h₁
  have h₂ := interval_box hband y.2 d hd
  unfold pivotLaw
  refine le_trans (measureReal_mono ?_) (le_trans (measureReal_prod_prod _ _).le
    (mul_le_mul h₁ h₂ measureReal_nonneg (by positivity)))
  intro z hz
  constructor
  · intro k _
    have hu := (PiLp.norm_apply_le (euclid z.1 - euclid y.1) k).trans (hg z hz y hy)
    rw [Real.norm_eq_abs] at hu
    change |z.1 k - y.1 k| ≤ r at hu
    exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  · intro j _
    obtain ⟨hl, hu⟩ := abs_le.mp (hb z hz y hy j)
    exact ⟨by linarith, by linarith⟩

private theorem Cover.mass {β : Type} {P : Ω → β → Prop} {b : ℝ}
    (h : Cover S P b) (hc : 0 ≤ c)
    (hu : ∀ y, μ.real {x | x ∈ S ∧ P x y} ≤ c) : μ.real S ≤ b * c := by
  obtain ⟨t, ht, hcov⟩ := h
  let T := fun y => {x | x ∈ S ∧ P x y}
  refine (measureReal_mono (s₂ := ⋃ y ∈ t, T y) ?_ (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le t T).trans ((sum_le_sum fun y _ => hu y).trans ?_))
  · intro x hx
    obtain ⟨y, hy, hp⟩ := hcov x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hx, hp⟩
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht hc

private theorem grid_shells (hs : Scale n M R E K) (x : ℝ) (hx : |x| ≤ 2) :
    ∃ k : Fin (M + 1), let r := max E (R⁻¹ ^ k.val)
      |x| ≤ 2 * r ∧ r ≤ E + R * |x| := by
  have hR : 0 < R := by linarith [hs.large]
  obtain ⟨k, hk, hl⟩ := last_scale M R (fun r => |x| ≤ 2 * r) (by simpa using hx)
  refine ⟨k, hk.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)),
    max_le (le_add_of_nonneg_right (by positivity)) ?_⟩
  rcases hl with hl | hl
  · rw [hl]
    exact hs.floor.trans (le_add_of_nonneg_right (by positivity))
  · have h := (not_le.mp hl)
    rw [← mul_div_assoc, div_lt_iff₀ hR] at h
    linarith [hs.pos, abs_nonneg x, mul_nonneg hR.le (abs_nonneg x)]

private theorem grid_box {α : Type} (S : Set α) (b : α → Fin q → ℝ) (d : Fin q → ℝ)
    (he : 0 < E) (hd : ∀ j, E ≤ d j) (hb : ∀ z ∈ S, ∀ j, |b z j| ≤ 2 * d j) :
    Cover S (fun z (u : Fin q → ℝ) => ∀ j, |b z j - u j| ≤ E / 2)
      (∏ j, 10 * d j / E) := by
  classical
  choose t ht hcov using fun j => interval_grid 0 he (show E ≤ 2 * d j by linarith [hd j])
  refine ⟨Fintype.piFinset t, ?_, fun z hz => ?_⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun j _ => (ht j).trans_eq (by ring)
  · choose u hu hzu using fun j => hcov j (b z j) (by simpa using hb z hz j)
    exact ⟨u, Fintype.mem_piFinset.mpr hu, hzu⟩

structure Coeff (q : ℕ) where
  b : Fin q → ℝ
  a : Fin q → ℝ
  Z : Fin q → Fin q → ℝ
  deriving Inhabited

def residual (X : Fin q → Vec n) (z : Point n q) (w : Coeff q) : Vec n :=
  euclid z.1 + lin X w.b

/-- After dividing by a largest discrepancy and eliminating its column,
the matrix residual still contains a shared rank-one offset. -/
@[mk_iff] structure Reduced (X : Fin q → Vec n) (s : Bool) (x : Word q) (K E : ℝ)
    (z : Point n q) (w : Coeff q) : Prop where
  band : ∀ j, 1 ≤ z.2 j ∧ z.2 j ≤ 2
  vec : ∀ j, |w.b j| ≤ 2
  aux : ∀ j, |w.a j| ≤ K
  mat : ∀ j l, |w.Z j l| ≤ K
  symm : ∀ j l, w.Z j l = w.Z l j
  diag : ∀ j, w.Z j j + (2 * w.a j + sign s * w.b j) * w.b j = sign (x j) * z.2 j * w.b j
  small : ‖residual X z w‖ ≤ E
  short : ‖lin X w.a‖ ≤ E
  cond : ∀ j, ‖lin X (w.Z j) + w.a j • residual X z w‖ ≤ E

variable {X : Fin q → Vec n} {s : Bool} {x : Word q} {T : Set (Point n q)}
  {w : Point n q → Coeff q}

private theorem lin_sub (X : Fin q → Vec n) (v w : Fin q → ℝ) :
    lin X (fun i => v i - w i) = lin X v - lin X w := by
  simp only [lin, sub_smul, sum_sub_distrib]

private theorem sign_abs (t : Bool) : |sign t| = 1 := by cases t <;> norm_num [sign]

private theorem dilate_diameter {z y : Point n q} {v u : Coeff q} (j : Fin q)
    (he : 0 < E) (hK : 2 ≤ K) (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ E + R * |v.b j|)
    (hz : Reduced X s x K E z v) (hy : Reduced X s x K E y u)
    (hb : |v.b j - u.b j| ≤ E) (ha : |v.a j - u.a j| ≤ 2 * E)
    (hd : |v.Z j j - u.Z j j| ≤ 2 * E) :
    |z.2 j - y.2 j| ≤ 16 * K * R * E / r := by
  have hk : 0 < K := by linarith
  have hR₀ : 0 < R := by linarith
  have h₁ : |2 * (v.a j - u.a j) + sign s * (v.b j - u.b j)| ≤ 5 * E := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, sign_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h₂ : |2 * u.a j + sign s * u.b j - sign (x j) * y.2 j| ≤ 4 * K := by
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, sign_abs, sign_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (show 0 ≤ y.2 j by linarith [(hy.band j).1])]
    linarith [hy.aux j, hy.vec j, (hy.band j).2]
  have hid : sign (x j) * ((z.2 j - y.2 j) * v.b j) =
      (v.Z j j - u.Z j j) + (2 * (v.a j - u.a j) + sign s * (v.b j - u.b j)) * v.b j +
        (2 * u.a j + sign s * u.b j - sign (x j) * y.2 j) * (v.b j - u.b j) := by
    linarith only [hz.diag j, hy.diag j]
  have hp : |z.2 j - y.2 j| * |v.b j| ≤ 10 * K * E := by
    rw [← abs_mul, ← one_mul |(z.2 j - y.2 j) * v.b j|, ← sign_abs (x j), ← abs_mul, hid]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul]
    have hl := mul_le_mul h₁ (hz.vec j) (abs_nonneg _) (by positivity)
    have hu := mul_le_mul h₂ hb (abs_nonneg _) (by positivity)
    nlinarith only [hd, hl, hu, mul_le_mul_of_nonneg_right hK he.le]
  have hβ : |z.2 j - y.2 j| ≤ 1 := by
    obtain ⟨hzl, hzu⟩ := hz.band j
    obtain ⟨hyl, hyu⟩ := hy.band j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ hr]
  refine (mul_le_mul_of_nonneg_left hr' (abs_nonneg _)).trans ?_
  have hkr : 1 ≤ K * R := one_le_mul_of_one_le_of_one_le (by linarith) hR
  linarith only [mul_le_mul_of_nonneg_right hβ he.le, mul_le_mul_of_nonneg_left hp hR₀.le,
    mul_le_mul_of_nonneg_right hkr he.le, he]

private theorem pivot_diameter_bound {z y : Point n q} {v u : Coeff q}
    (hs : Scale n M R E K) (hq : q ≤ n) (hX : ∀ i, ‖X i‖ ≤ R)
    (hz : Reduced X s x K E z v) (hy : Reduced X s x K E y u)
    (hb : ∀ j, |v.b j - u.b j| ≤ E) :
    ‖euclid z.1 - euclid y.1‖ ≤ R ^ 3 * E := by
  have hr : 0 < R := by linarith [hs.large]
  have he := hs.pos
  have h : ‖lin X (fun j => v.b j - u.b j)‖ ≤ R ^ 2 * E := calc
    _ ≤ ∑ j, ‖(v.b j - u.b j) • X j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin q, E * R := sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb j) (hX j) (norm_nonneg _) he.le
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hq).trans hs.dim)
        (by positivity : 0 ≤ E * R)).trans_eq (by ring)
  rw [lin_sub] at h
  have heq : euclid z.1 - euclid y.1 =
      (residual X z v - residual X y u) - (lin X v.b - lin X u.b) := by
    unfold residual
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hz.small hy.small)) h).trans ?_)
  have hr' : 2 + R ^ 2 ≤ R ^ 3 := by
    nlinarith [hs.large, mul_le_mul_of_nonneg_right hs.large (sq_nonneg R)]
  linarith only [mul_le_mul_of_nonneg_right hr' he.le]

private theorem close {a b u : ℝ} (ha : |a - u| ≤ E / 2) (hb : |b - u| ≤ E / 2) :
    |a - b| ≤ E := by
  linarith [abs_sub_le a u b, abs_sub_comm u b]

private theorem shell_mass (hs : Scale n M R E K) (hq : q ≤ n) (hK : 2 ≤ K)
    (hX : ∀ i, ‖X i‖ ≤ R) (hw : ∀ z ∈ T, Reduced X s x K E z (w z))
    (haux : ∀ z ∈ T, ∀ y ∈ T, ∀ j, |(w z).a j - (w y).a j| ≤ 2 * E)
    (hdiag : ∀ z ∈ T, ∀ y ∈ T, ∀ j, |(w z).Z j j - (w y).Z j j| ≤ 2 * E)
    (d : Fin q → ℝ) (hd : ∀ j, E ≤ d j)
    (hd' : ∀ z ∈ T, ∀ j, |(w z).b j| ≤ 2 * d j ∧ d j ≤ E + R * |(w z).b j|) :
    (pivotLaw n q).real T ≤ (2 * (R ^ 3 * E)) ^ n * (320 * K * R) ^ q := by
  have he := hs.pos
  have hr : 0 < R := by linarith [hs.large]
  have hk : 0 < K := by linarith
  have hd₀ (j) := he.trans_le (hd j)
  let a := fun j => 16 * K * R * E / d j
  have ha (j) : 0 ≤ a j := by have := hd₀ j; unfold a; positivity
  have hc := grid_box T (fun z => (w z).b) d he hd (fun z hz j => (hd' z hz j).1)
  have hp : 0 ≤ (2 * (R ^ 3 * E)) ^ n * ∏ j, 2 * a j :=
    mul_nonneg (by positivity) (prod_nonneg fun j _ => mul_nonneg (by norm_num) (ha j))
  refine (hc.mass hp (μ := pivotLaw n q) fun u => pivot_box _ a (by positivity) ha ?_ ?_).trans_eq ?_
  · rintro z ⟨hz, hzu⟩ y ⟨hy, hyu⟩
    exact pivot_diameter_bound hs hq hX (hw z hz) (hw y hy) (fun j => close (hzu j) (hyu j))
  · rintro z ⟨hz, hzu⟩ y ⟨hy, hyu⟩ j
    exact dilate_diameter j he hK (by linarith [hs.large]) (hd₀ j) (hd' z hz j).2
      (hw z hz) (hw y hy) (close (hzu j) (hyu j)) (haux z hz y hy j) (hdiag z hz y hy j)
  · rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    rw [show (320 * K * R) ^ q = ∏ _ : Fin q, 320 * K * R by simp]
    exact prod_congr rfl fun j _ => by
      have := hd₀ j
      unfold a
      field_simp
      ring

private theorem diagonal_mass (hs : Scale n M R E K) (hq : q ≤ n) (hK : 2 ≤ K)
    (hX : ∀ i, ‖X i‖ ≤ R) (hw : ∀ z ∈ T, Reduced X s x K E z (w z))
    (haux : ∀ z ∈ T, ∀ y ∈ T, ∀ j, |(w z).a j - (w y).a j| ≤ 2 * E)
    (hdiag : ∀ z ∈ T, ∀ y ∈ T, ∀ j, |(w z).Z j j - (w y).Z j j| ≤ 2 * E) :
    (pivotLaw n q).real T ≤ R ^ q * ((2 * (R ^ 3 * E)) ^ n * (320 * K * R) ^ q) := by
  let d := fun (k : Fin q → Fin (M + 1)) j => max E (R⁻¹ ^ (k j).val)
  let V := fun k => {z | z ∈ T ∧ ∀ j,
    |(w z).b j| ≤ 2 * d k j ∧ d k j ≤ E + R * |(w z).b j|}
  have hb (k) := shell_mass (T := V k) hs hq hK hX
    (fun z hz => hw z hz.1) (fun z hz y hy => haux z hz.1 y hy.1)
    (fun z hz y hy => hdiag z hz.1 y hy.1) (d k) (fun _ => le_max_left _ _) (fun _ hz => hz.2)
  refine (measureReal_mono (s₂ := ⋃ k, V k) ?_).trans
    ((measureReal_iUnion_fintype_le V).trans ((sum_le_sum fun k _ => hb k).trans ?_))
  · intro z hz
    choose k hk using fun j => grid_shells hs _ ((hw z hz).vec j)
    exact Set.mem_iUnion.mpr ⟨k, hz, hk⟩
  · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have he := hs.pos
    have hr : 0 < R := by linarith [hs.large]
    have hk : 0 < K := by linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs.count _) (by positivity)

private theorem norm_grid {v : Vec n} {d : ℝ} (h : ∀ j, |v j| ≤ d) (hd : 0 ≤ d)
    (hr : 1 ≤ R) (hn : (n : ℝ) ≤ R) : ‖v‖ ≤ R * d := by
  have hr₀ : 0 ≤ R := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
  have hu : ∑ j, v j ^ 2 ≤ ∑ _ : Fin n, d ^ 2 :=
    sum_le_sum fun j _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

private theorem reduced_fits (hs : Scale n M R E K) (hq : q + 4 = n) (hK : 2 ≤ K)
    (hw : ∀ z ∈ T, Reduced X s x K E z (w z))
    (ht : ∀ z ∈ T, ∀ y ∈ T, ‖residual X z (w z) - residual X y (w y)‖ ≤ R * (E / K)) :
    Fits X R E K T (fun z j (_ : Unit) => (w z).a j) (fun z => (w z).Z) := by
  have he := hs.pos
  have hr : 1 ≤ R := by linarith [hs.large]
  have hk : 0 < K := by linarith
  have hsl : slack n q R E = 4 * R * E := by
    rw [slack, show n - q = 4 by omega]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_right hr he.le
  refine ⟨fun z hz j _ => (hw z hz).aux j, fun z hz => (hw z hz).mat,
    fun z hz => (hw z hz).symm, ?_, ?_⟩
  · intro z hz y hy _
    rw [lin_sub, hsl]
    exact (norm_sub_le _ _).trans (by linarith [(hw z hz).short, (hw y hy).short])
  intro z hz y hy j hj
  let t := residual X z (w z)
  let u := residual X y (w y)
  let a := (w z).a j
  let b := (w y).a j
  have hd : ‖a • (t - u)‖ ≤ R * E := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ((hw z hz).aux j) (ht z hz y hy) (norm_nonneg _) hk.le).trans_eq
      (by field_simp)
  have hb : ‖(a - b) • u‖ ≤ E := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hj ()) ((hw y hy).small.trans hs.small) (norm_nonneg _) he.le).trans_eq
      (mul_one _)
  let V := lin X ((w z).Z j)
  let U := lin X ((w y).Z j)
  have hdiff : ‖(V + a • t) - (U + b • u)‖ ≤ E + E :=
    (norm_sub_le _ _).trans (add_le_add ((hw z hz).cond j) ((hw y hy).cond j))
  have hid : V - U = ((V + a • t) - (U + b • u)) - (a • (t - u) + (a - b) • u) := by
    rw [smul_sub, sub_smul]
    abel
  rw [lin_sub, hsl]
  change ‖V - U‖ ≤ _
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hdiff
    ((norm_add_le _ _).trans (add_le_add hd hb))).trans (by linarith))

def fiberCost (n q : ℕ) (R E K : ℝ) :=
  (10 * K) ^ n * (R ^ q * ((2 * (R ^ 3 * E)) ^ n * (320 * K * R) ^ q))

theorem pivot_mass {b : ℝ} (hs : Scale n M R E K) (hq : q + 4 = n) (hK : 2 ≤ K)
    (hX : ∀ i, ‖X i‖ ≤ R) (hw : ∀ z ∈ T, ∃ v, Reduced X s x K E z v)
    (hb : 0 ≤ b) (hc : Covers X R E K b) :
    (pivotLaw n q).real T ≤ fiberCost n q R E K * b := by
  classical
  choose! w hw using hw
  have hr : 0 < R := by linarith [hs.large]
  have he := hs.pos
  have hk : 0 < K := by linarith
  let t := fun z => residual X z (w z)
  have hgrid := box_cover T (fun z j => t z j) (show 0 < E / K by positivity)
    (show E / K ≤ 2 * E by rw [div_le_iff₀ hk]; nlinarith)
    (show 5 * (2 * E) / (E / K) ≤ 10 * K by field_simp; norm_num) (by
      intro z hz y hy j
      have h := (PiLp.norm_apply_le (t z - t y) j).trans ((norm_sub_le _ _).trans
        (add_le_add (hw z hz).small (hw y hy).small))
      rw [Real.norm_eq_abs] at h
      exact h.trans_eq (by ring))
  rw [Fintype.card_fin] at hgrid
  unfold fiberCost
  rw [mul_assoc, mul_comm _ b]
  refine hgrid.mass (by positivity) fun u => ?_
  let S := {z | z ∈ T ∧ ∀ j, |t z j - u j| ≤ E / K / 2}
  have hf := reduced_fits (T := S) hs hq hK (fun z hz => hw z hz.1) (by
    intro z hz y hy
    exact norm_grid (fun j => close (hz.2 j) (hy.2 j)) (by positivity)
      (by linarith [hs.large]) hs.dim)
  have hcov := hc (by rw [Fintype.card_unit]; omega) _ _ _ hf
  refine hcov.mass (by positivity) fun v => diagonal_mass hs (by omega) hK hX
    (fun z hz => hw z hz.1.1) ?_ ?_
  · intro z hz y hy j
    exact close (u := v j (some ())) (E := 2 * E)
      (by linarith [(hz.2 j).2 ()]) (by linarith [(hy.2 j).2 ()])
  · intro z hz y hy j
    exact close (u := v j none) (E := 2 * E)
      (by linarith [(hz.2 j).1]) (by linarith [(hy.2 j).1])

/-- The extra three powers survive integration of the signed equations,
including the common residual, independently randomized column dilations
and the two weak directions. -/
theorem integrated_signed {U : Set (Point n (m + 1) × (Fin (m + 1) → Vec n))} {A : ℝ}
    {x : Word (m + 1)} (hs : Scale n M R E K) (hm : m + 5 = n) (hK : 2 ≤ K)
    (ha : E ≤ A) (hu : MeasurableSet U) (hX : ∀ z ∈ U, ∀ i, ‖z.2 i‖ ≤ R)
    (hw : ∀ z ∈ U, ∃ i, near z.2 i A)
    (hf : ∀ z ∈ U, ∃ v, Reduced z.2 s x K E z.1 v) :
    ((pivotLaw n (m + 1)).prod (rows (m + 1) n)).real U ≤
      ((m + 1 : ℕ) : ℝ) * (fiberCost n (m + 1) R E K * ((R ^ 7) ^ n) ^ (m + 1) * A ^ 3) := by
  have hc : 0 ≤ fiberCost n (m + 1) R E K := by
    have hr : 0 < R := by linarith [hs.large]
    have he := hs.pos
    have hk : 0 < K := by linarith
    unfold fiberCost
    positivity
  refine integrate_cover hs (by omega) hc ha hu hX hw fun X b hb hcov => ?_
  by_cases ht : {z | (z, X) ∈ U}.Nonempty
  · obtain ⟨z, hz⟩ := ht
    exact pivot_mass hs (by omega) hK (hX (z, X) hz) (fun y hy => hf (y, X) hy) hb hcov
  · rw [Set.not_nonempty_iff_eq_empty.mp ht, measureReal_empty]
    exact mul_nonneg hc hb

/-! ### From Gaussian rows to the pivot experiment -/

open scoped NNReal

def columns (H : Fin n → Vec p) (j : Fin p) : Vec n := euclid fun k => H k j

theorem columns_preserving (hp : p ≤ n) :
    MeasurePreserving columns (rows n p) (rows p n) := by
  have hi := Fin.castLE_injective hp
  have hr := rawRows_law hi
  have hc : Measurable (columns (n := n) (p := p)) := by unfold columns euclid; fun_prop
  refine ⟨hc, ?_⟩
  rw [← hr.map_eq, Measure.map_map hc hr.measurable]
  exact ((GaussianTails.restrict_rows hi).comp
    ((rawRows_law Function.injective_id).comp (MimoAllSNR.columns_law n))).map_eq

private theorem split_law (hp : q + 1 ≤ n) (i : Fin (q + 1)) :
    MeasurePreserving (fun H : Fin n → Vec (q + 1) =>
      (fun k => H k i, columns H ∘ i.succAbove))
      (rows n (q + 1)) ((normalVec n).prod (rows q n)) := by
  have hu : MeasurePreserving (fun y : Vec n => fun k => y k)
      (stdGaussian (Vec n)) (normalVec n) := by
    have hm : Measurable (fun y : Vec n => fun k => y k) := by fun_prop
    refine ⟨hm, ?_⟩
    rw [← (euclid_law n).map_eq, Measure.map_map hm (euclid_law n).measurable]
    exact Measure.map_id
  have hs := measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => stdGaussian (Vec n)) i
  exact (hu.prod (MeasurePreserving.id (rows q n))).comp (hs.comp (columns_preserving hp))

private theorem pi_map_bound {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {c : ℝ≥0} {f : Fin q → α → α}
    (hf : ∀ i, Measurable (f i)) (h : ∀ i, μ.map (f i) ≤ c • μ) :
    (Measure.pi fun _ : Fin q => μ).map (fun a i => f i (a i)) ≤
      c ^ q • Measure.pi (fun _ => μ) := by
  let ν := fun i => μ.map (f i)
  have (i : Fin q) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have he : Measure.pi (fun _ : Fin q => c • μ) = c ^ q • Measure.pi (fun _ => μ) := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have ho : (Measure.pi ν).toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin q => (c • μ).toOuterMeasure) := by
    refine OuterMeasure.le_pi.mpr fun s _ => ?_
    change Measure.pi ν (Set.univ.pi s) ≤ _
    rw [Measure.pi_pi]
    exact prod_le_prod fun i _ => h i (s i)
  rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable), ← he]
  refine Measure.le_iff.mpr fun s hs => ?_
  conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hs]
  exact ho s

private theorem contract_scalar {b : ℝ} (hb : 1 ≤ b ∧ b ≤ 2) :
    (gaussianReal 0 1).map (b⁻¹ * ·) ≤ (2 : ℝ≥0) • gaussianReal 0 1 := by
  have hb₀ : 0 < b := by linarith [hb.1]
  have hv : NNReal.mk ((b⁻¹) ^ 2) (sq_nonneg _) * 1 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    simp [hb₀.ne']
  rw [gaussianReal_map_const_mul, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ENNReal.smul_def,
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  refine withDensity_mono (ae_of_all _ fun y => ?_)
  have hl : gaussianPDFReal 0 1 (b * y) ≤ gaussianPDFReal 0 1 y := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ b ^ 2 by nlinarith [hb.1])
      (sq_nonneg y)]
  have hg := gaussianPDFReal_inv_mul (μ := 0) (v := 1) (inv_ne_zero hb₀.ne') y
  rw [inv_inv, abs_inv, abs_of_pos hb₀] at hg
  have ht := mul_le_mul hb.2 hl (gaussianPDFReal_nonneg _ _ _) (by norm_num)
  rw [hg, mul_inv_cancel_left₀ hb₀.ne'] at ht
  simpa [gaussianPDF, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    using ENNReal.ofReal_le_ofReal ht

private theorem contract_column {b : ℝ} (hb : 1 ≤ b ∧ b ≤ 2) :
    (stdGaussian (Vec n)).map (fun v => b⁻¹ • v) ≤ (2 : ℝ≥0) ^ n • stdGaussian (Vec n) := by
  let f := fun _ : Fin n => (b⁻¹ * ·)
  have h := pi_map_bound (gaussianReal 0 1) (f := f) (fun _ => by unfold f; fun_prop)
    (fun _ => contract_scalar hb)
  have hm := (euclid_law n).measurable
  have ht := Measure.map_mono h hm
  rw [Measure.map_map hm (by unfold f; fun_prop), Measure.map_smul _ hm.aemeasurable] at ht
  rw [← (euclid_law n).map_eq, Measure.map_map (by fun_prop) hm]
  exact ht

def contract (β : Fin q → ℝ) (F : Fin q → Vec n) : Fin q → Vec n :=
  fun j => (β j)⁻¹ • F j

private theorem contract_bound {β : Fin q → ℝ} (hβ : ∀ i, 1 ≤ β i ∧ β i ≤ 2)
    {V : Set (MimoAllSNR.Vec n × (Fin q → Vec n))} (hv : MeasurableSet V) :
    ((normalVec n).prod (rows q n)).real ((Prod.map id (contract β)) ⁻¹' V) ≤
      ((2 : ℝ) ^ n) ^ q * ((normalVec n).prod (rows q n)).real V := by
  have hm : Measurable (contract β (n := n)) := by unfold contract; fun_prop
  have hc : (rows q n).map (contract β) ≤ ((2 : ℝ≥0) ^ n) ^ q • rows q n :=
    pi_map_bound _ (f := fun i v => (β i)⁻¹ • v) (fun _ => by fun_prop)
      (fun i => contract_column (hβ i))
  have h := Measure.prod_mono (le_refl (normalVec n)) hc
  rw [Measure.prod_smul_right] at h
  rw [measureReal_def, ← Measure.map_apply (measurable_id.prodMap hm) hv,
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  simpa [Measure.smul_apply, ENNReal.smul_def, measureReal_def] using
    ENNReal.toReal_mono (measure_ne_top _ _) (h V)

/-- Average a measurable upper event over independent dilations. The set of
channels with a given pivot need not have a measurable witness selection. -/
theorem transfer (hp : q + 1 ≤ n) (i : Fin (q + 1)) (S : Set (Fin n → Vec (q + 1)))
    {U : Set (Point n q × (Fin q → Vec n))} (hu : MeasurableSet U)
    (h : ∀ β : Fin q → ℝ, (∀ j, 1 ≤ β j ∧ β j ≤ 2) → ∀ H ∈ S,
      ((fun k => H k i, β), contract β (columns H ∘ i.succAbove)) ∈ U) :
    (rows n (q + 1)).real S ≤
      ((2 : ℝ) ^ n) ^ q * ((pivotLaw n q).prod (rows q n)).real U := by
  let ν := Measure.pi fun _ : Fin q => band
  let μ := (normalVec n).prod (rows q n)
  let f := fun z : (Fin q → ℝ) × MimoAllSNR.Vec n × (Fin q → Vec n) =>
    ((z.2.1, z.1), z.2.2)
  have hf : MeasurePreserving f (ν.prod μ) ((pivotLaw n q).prod (rows q n)) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id (rows q n))).comp
      (measurePreserving_prodAssoc ν (normalVec n) (rows q n)).symm
  have ht := hf.measurable hu
  have hi : Integrable ((f ⁻¹' U).indicator
      (1 : (Fin q → ℝ) × MimoAllSNR.Vec n × (Fin q → Vec n) → ℝ)) (ν.prod μ) :=
    (integrable_const (1 : ℝ)).indicator ht
  have ha : ∀ᵐ β ∂ν, ∀ j, 1 ≤ β j ∧ β j ≤ 2 := by
    have hb : ∀ᵐ b ∂band, b ∈ Set.Icc (1 : ℝ) 2 := ae_restrict_mem measurableSet_Icc
    exact ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin q => band) (i := j)).eventually
        (p := fun b => 1 ≤ b ∧ b ≤ 2) hb
  rw [← hf.measureReal_preimage hu.nullMeasurableSet, ← integral_indicator_one ht,
    integral_prod _ hi, ← integral_const_mul]
  refine le_trans (b := ∫ _ : Fin q → ℝ, (rows n (q + 1)).real S ∂ν) (by simp) ?_
  refine integral_mono_ae (integrable_const _) (hi.integral_prod_left.const_mul _) (ha.mono ?_)
  intro β hβ
  let V := {z | (β, z) ∈ f ⁻¹' U}
  have hv : MeasurableSet V := ht.preimage measurable_prodMk_left
  change _ ≤ _ * ∫ z, V.indicator (1 : MimoAllSNR.Vec n × (Fin q → Vec n) → ℝ) z ∂μ
  rw [integral_indicator_one hv]
  refine le_trans ?_ ((preimage_bound (split_law hp i) _).trans (contract_bound hβ hv))
  exact measureReal_mono (fun H hH => h β hβ H hH)

def upperEvent (n : ℕ) (s : Bool) (x : Word (m + 1)) (R E K : ℝ) :
    Set (Point n (m + 1) × (Fin (m + 1) → Vec n)) :=
  {z | (∀ j, ‖z.2 j‖ ≤ R) ∧ (∃ i, near z.2 i E) ∧ ∃ v, Reduced z.2 s x K E z.1 v}

private theorem measurable_reduced (n : ℕ) (s : Bool) (x : Word q) (E K : ℝ) :
    MeasurableSet {z : Point n q × (Fin q → Vec n) | ∃ v, Reduced z.2 s x K E z.1 v} := by
  let C := (Fin q → ℝ) × (Fin q → ℝ) × (Fin q → Fin q → ℝ)
  let w := fun c : C => Coeff.mk c.1 c.2.1 c.2.2
  let F := {t : (Point n q × (Fin q → Vec n)) × C | Reduced t.1.2 s x K E t.1.1 (w t.2)}
  have hc : IsClosed F := by
    simp only [F, reduced_iff, w, C, Set.ofPred_and, Set.ofPred_forall, residual, lin, euclid]
    repeat' first
      | apply IsClosed.inter
      | apply isClosed_iInter; intro i
      | apply isClosed_le
      | apply isClosed_eq
    all_goals fun_prop
  have he : {z : Point n q × (Fin q → Vec n) | ∃ v, Reduced z.2 s x K E z.1 v} =
      Prod.fst '' F := by
    ext z
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨(z, v.b, v.a, v.Z), hv, rfl⟩
    · rintro ⟨⟨z, c⟩, hv, rfl⟩
      exact ⟨w c, hv⟩
  rw [he]
  exact measurable_closed_projection hc

theorem measurable_upperEvent (n : ℕ) (s : Bool) (x : Word (m + 1)) (R E K : ℝ) :
    MeasurableSet (upperEvent n s x R E K) := by
  have ho (i : Fin (m + 1)) : IsOpen {X : Fin (m + 1) → Vec n | near X i E} := by
    have he : {X : Fin (m + 1) → Vec n | near X i E} =
        ⋃ v : {v : Fin (m + 1) → ℝ // v i = 1}, {X | ‖lin X v.val‖ < E} := by
      ext X
      simp [near]
    rw [he]
    exact isOpen_iUnion fun v => isOpen_lt (by unfold lin; fun_prop) continuous_const
  simp only [upperEvent, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (measurable_reduced n s x E K))
  · exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (ho i).measurableSet.preimage measurable_snd

/-! ### Normalizing the actual signed witness -/

private theorem lin_scale (F : Fin q → Vec n) (c : ℝ) (v : Fin q → ℝ) :
    lin F (fun j => c * v j) = c • lin F v := by
  simp only [lin, Finset.smul_sum, smul_smul]

private theorem lin_columns (H : Fin n → Vec p) (hn : 0 < n) (v : Fin p → ℝ) :
    lin (columns H) v = √n • (normalizedChannel H).toEuclideanLin (euclid v) := by
  rw [normalizedChannel_apply, smul_inv_smul₀ (by positivity)]
  ext k
  change (EuclideanSpace.projₗ k : Vec n →ₗ[ℝ] ℝ) (∑ j, v j • columns H j) =
    ⟪euclid v, H k⟫
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact sum_congr rfl fun j _ => mul_comm (v j) (H k j)

private theorem col_norm (A : Mat n p) (j : Fin p) : ‖euclid (A.col j)‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [euclid_sq, frobenius_sq]
  exact single_le_sum (f := fun l => ∑ i, A i l ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

/-- Both unknowns are divided by the same *signed* pivot. `Z j` denotes
column `j`, and all residuals here are for the unnormalized columns. -/
def Pivot (F : Fin p → Vec n) (x : Word p) (i : Fin p) (L e : ℝ) : Prop :=
  ∃ (v : Fin p → ℝ) (Z : Fin p → Fin p → ℝ),
    v i = 1 ∧ (∀ j, |v j| ≤ 1) ∧ (∀ j l, |Z j l| ≤ L) ∧
    (∀ j l, Z j l = Z l j) ∧ (∀ j, Z j j = sign (x j) * v j) ∧
    ‖lin F v‖ ≤ e ∧ ∀ j, ‖lin F (Z j)‖ ≤ e

theorem pivot_of_witness {H : Fin n → Vec p} {y : Word p} {A ε : ℝ}
    (hp : 0 < p) (hn : p ≤ n) (h : SignedWitness (normalizedChannel H) y A ε) :
    ∃ i, Pivot (columns H) y i (2 * n * A) (2 * n * √n * ε) := by
  obtain ⟨d, Y, hs, hd, hu, hA, hε⟩ := h
  obtain ⟨i, _, hm⟩ := exists_max_image univ (fun j => |d j|)
    (show (univ : Finset (Fin p)).Nonempty from ⟨⟨0, hp⟩, mem_univ _⟩)
  have hn₀ := hp.trans_le hn
  have hi : 1 / 2 ≤ (n : ℝ) * |d i| :=
    hu.trans (norm_grid (fun j => hm j (mem_univ _)) (abs_nonneg _)
      (by exact_mod_cast hn₀) (by exact_mod_cast hn))
  have hne : d i ≠ 0 := by intro he; rw [he, abs_zero, mul_zero] at hi; norm_num at hi
  let t := (d i)⁻¹
  have ht : |t| ≤ 2 * n := by
    rw [show |t| = 1 / |d i| by simp [t], div_le_iff₀ (abs_pos.mpr hne)]
    linarith
  have hh (v : Fin p → ℝ) (hv : ‖(normalizedChannel H).toEuclideanLin (euclid v)‖ ≤ ε) :
      ‖lin (columns H) (fun j => t * v j)‖ ≤ 2 * n * √n * ε := by
    rw [lin_scale, lin_columns _ hn₀, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)) hv
      (norm_nonneg _) (by positivity)
  refine ⟨i, fun j => t * d j, fun j l => t * Y l j, inv_mul_cancel₀ hne, ?_, ?_, ?_, ?_,
    hh d ((le_add_of_nonneg_right (norm_nonneg _)).trans hε), ?_⟩
  · intro j
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hm j (mem_univ _)) (abs_nonneg t)).trans_eq
      (by rw [← abs_mul, show t * d i = 1 from inv_mul_cancel₀ hne, abs_one])
  · intro j l
    have hl := (PiLp.norm_apply_le (euclid (Y.col j)) l).trans (col_norm Y j)
    rw [Real.norm_eq_abs] at hl
    rw [abs_mul]
    exact mul_le_mul ht (hl.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hA))
      (abs_nonneg _) (by positivity)
  · intro j l
    exact congrArg (t * ·) (show Y l j = Y j l from congrFun (congrFun hs j) l)
  · intro j
    change t * Y j j = sign (y j) * (t * d j)
    rw [hd, mul_left_comm]
  · intro j
    exact hh (Y.col j) ((col_norm (normalizedChannel H * Y) j).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hε))

private theorem lin_contract (F : Fin q → Vec n) {β : Fin q → ℝ}
    (hβ : ∀ j, 1 ≤ β j ∧ β j ≤ 2) (v : Fin q → ℝ) :
    lin (contract β F) (fun j => β j * v j) = lin F v := by
  refine sum_congr rfl fun j _ => ?_
  change (β j * v j) • (β j)⁻¹ • F j = v j • F j
  rw [mul_comm, mul_smul, smul_inv_smul₀ (by linarith [(hβ j).1] : β j ≠ 0)]

private theorem eliminate (g : MimoAllSNR.Vec n) (F : Fin q → Vec n) (s : Bool) (x : Word q)
    (v c : Fin q → ℝ) (Z : Fin q → Fin q → ℝ) {L e : ℝ} {β : Fin q → ℝ}
    (hβ : ∀ j, 1 ≤ β j ∧ β j ≤ 2) (hL : 1 ≤ L) (hK : 16 * L ≤ K) (he : 4 * e ≤ E)
    (hv : ∀ j, |v j| ≤ 1) (hc : ∀ j, |c j| ≤ L) (hZ : ∀ j l, |Z j l| ≤ L)
    (hs : ∀ j l, Z j l = Z l j) (hd : ∀ j, Z j j = sign (x j) * v j)
    (ht : ‖euclid g + lin F v‖ ≤ e) (hu : ‖sign s • euclid g + lin F c‖ ≤ e)
    (hz : ∀ j, ‖c j • euclid g + lin F (Z j)‖ ≤ e) :
    ∃ w, Reduced (contract β F) s x K E (g, β) w := by
  let a := fun j => c j - sign s * v j
  let W := fun j l => Z j l - v j * c l - a j * v l
  let w : Coeff q := ⟨fun j => β j * v j, fun j => β j * a j,
    fun j l => β l * (β j * W j l)⟩
  have he₀ := (norm_nonneg _).trans ht
  have hb (j) : |β j| ≤ 2 := (abs_of_nonneg (by linarith [(hβ j).1] : 0 ≤ β j)).trans_le (hβ j).2
  have ha (j) : |a j| ≤ 2 * L := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, sign_abs]
    linarith [hv j, hc j]
  have hW (j l) : |W j l| ≤ 4 * L := by
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_mul]
    linarith only [hZ j l, mul_le_mul (hv j) (hc l) (abs_nonneg _) zero_le_one,
      mul_le_mul (ha j) (hv l) (abs_nonneg _) (by linarith)]
  have hr : residual (contract β F) (g, β) w = euclid g + lin F v :=
    congrArg (euclid g + ·) (lin_contract F hβ v)
  refine ⟨w, hβ, ?_, ?_, ?_, ?_, ?_, hr ▸ ?_, ?_, ?_⟩
  · intro j
    change |β j * v j| ≤ 2
    rw [abs_mul]
    exact (mul_le_mul (hb j) (hv j) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  · intro j
    change |β j * a j| ≤ K
    rw [abs_mul]
    exact (mul_le_mul (hb j) (ha j) (abs_nonneg _) (by norm_num)).trans (by linarith)
  · intro j l
    change |β l * (β j * W j l)| ≤ K
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (hb l) (mul_le_mul (hb j) (hW j l) (abs_nonneg _) (by norm_num))
      (by positivity) (by norm_num)).trans (by linarith)
  · intro j l
    dsimp only [w, W, a]
    rw [hs j l]
    ring
  · intro j
    dsimp only [w, W, a]
    rw [hd]
    ring
  · linarith
  · change ‖lin (contract β F) (fun j => β j * a j)‖ ≤ E
    have heq : lin F a =
        (sign s • euclid g + lin F c) - sign s • (euclid g + lin F v) := by
      unfold a
      rw [lin_sub, lin_scale, smul_add]
      abel
    rw [lin_contract F hβ, heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, sign_abs]
    linarith
  · intro j
    have heq : lin F (W j) + a j • (euclid g + lin F v) =
        (c j • euclid g + lin F (Z j)) - v j • (sign s • euclid g + lin F c) := by
      have hm : a j • euclid g = c j • euclid g - v j • sign s • euclid g := by
        rw [smul_smul, mul_comm, ← sub_smul]
      unfold W
      rw [lin_sub, lin_sub, lin_scale, lin_scale, smul_add, smul_add, hm]
      abel
    rw [hr]
    change ‖lin (contract β F) (fun l => β l * (β j * W j l)) +
      (β j * a j) • (euclid g + lin F v)‖ ≤ E
    rw [lin_contract F hβ, lin_scale, mul_smul, ← smul_add, heq, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hb j) (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [he, hz j, mul_le_mul (hv j) hu (norm_nonneg _) zero_le_one]

theorem pivot_upper {H : Fin n → Vec (m + 2)} {y : Word (m + 2)} {i : Fin (m + 2)}
    {L e δ : ℝ} {β : Fin (m + 1) → ℝ} (hn : m + 2 ≤ n)
    (hβ : ∀ j, 1 ≤ β j ∧ β j ≤ 2) (hL : 1 ≤ L) (hK : 16 * L ≤ K)
    (he : 4 * e ≤ E) (hδ : (n : ℝ) * δ < E) (hH : ∀ j, ‖columns H j‖ ≤ R)
    (h₂ : (normalizedChannel H).toEuclideanLin.singularValues (m + 2 - 2) ≤ δ)
    (hw : Pivot (columns H) y i L e) :
    ((fun k => H k i, β), contract β (columns H ∘ i.succAbove)) ∈
      upperEvent n (y i) (y ∘ i.succAbove) R E K := by
  refine ⟨?_, near_of_second i β (fun j => (hβ j).1) ?_ hn h₂ hδ, ?_⟩
  · intro j
    change ‖(β j)⁻¹ • columns H (i.succAbove j)‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [(hβ j).1]))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hβ j).1)).trans (hH _)
  · intro k j
    change H k (i.succAbove j) / √n = β j * ((β j)⁻¹ * H k (i.succAbove j)) / √n
    rw [mul_inv_cancel_left₀ (by linarith [(hβ j).1] : β j ≠ 0)]
  obtain ⟨v, Z, hi, hv, hZ, hs, hd, ht, hu⟩ := hw
  have split (u : Fin (m + 2) → ℝ) : lin (columns H) u =
      u i • columns H i + lin (columns H ∘ i.succAbove) (u ∘ i.succAbove) :=
    Fin.sum_univ_succAbove _ i
  refine eliminate _ _ _ _ (v ∘ i.succAbove) (Z i ∘ i.succAbove)
    (fun j => Z (i.succAbove j) ∘ i.succAbove) hβ hL hK he (fun _ => hv _)
    (fun _ => hZ _ _) (fun _ _ => hZ _ _) (fun _ _ => hs _ _) (fun _ => hd _) ?_ ?_ ?_
  · rwa [split, hi, one_smul] at ht
  · have h := hu i
    rwa [split, hd, hi, mul_one] at h
  · intro j
    have h := hu (i.succAbove j)
    rwa [split, hs (i.succAbove j) i] at h

def jointCost (n q : ℕ) (R E K : ℝ) : ℝ :=
  ((2 : ℝ) ^ n) ^ q * (q * (fiberCost n q R E K * ((R ^ 7) ^ n) ^ q * E ^ 3))

/-- The channel probability is for the original Gaussian rows. The first
term discards long raw columns once. The second unions over all possible
pivots, without conditioning on which coordinate is maximal. -/
theorem obstruction_bound (y : Word (m + 2)) {A ε δ : ℝ} (hn : m + 5 = n)
    (hs : Scale n M R E K) (hL : 1 ≤ 2 * n * A) (hK : 16 * (2 * n * A) ≤ K)
    (he : 4 * (2 * n * √n * ε) ≤ E) (hδ : (n : ℝ) * δ < E) :
    (rows n (m + 2)).real {H |
      (normalizedChannel H).toEuclideanLin.singularValues (m + 2 - 2) ≤ δ ∧
      SignedWitness (normalizedChannel H) y A ε} ≤
      ((m + 2 : ℕ) : ℝ) * (Real.exp (-(R ^ 2) / 4) * √2 ^ n) +
      ((m + 2 : ℕ) : ℝ) * jointCost n (m + 1) R E K := by
  have hp : m + 2 ≤ n := by omega
  let T := fun j => {H : Fin n → Vec (m + 2) | R ^ 2 ≤ ‖columns H j‖ ^ 2}
  let S := fun i => {H : Fin n → Vec (m + 2) |
    (∀ j, ‖columns H j‖ ≤ R) ∧
    (normalizedChannel H).toEuclideanLin.singularValues (m + 2 - 2) ≤ δ ∧
    Pivot (columns H) y i (2 * n * A) (2 * n * √n * ε)}
  have ht (j) : (rows n (m + 2)).real (T j) ≤ Real.exp (-(R ^ 2) / 4) * √2 ^ n := by
    have hj := (measurePreserving_eval (fun _ : Fin (m + 2) => stdGaussian (Vec n)) j).comp
      (columns_preserving hp)
    exact (preimage_bound hj _).trans (GaussianTails.norm_sq_upper _ _)
  have hu (i) : (rows n (m + 2)).real (S i) ≤ jointCost n (m + 1) R E K := by
    have hm := measurable_upperEvent n (y i) (y ∘ i.succAbove) R E K
    refine (transfer hp i (S i) hm (fun _ hβ _ hH =>
      pivot_upper hp hβ hL hK he hδ hH.1 hH.2.1 hH.2.2)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integrated_signed (s := y i) (x := y ∘ i.succAbove) hs hn (by linarith) le_rfl hm
      (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  refine (measureReal_mono (s₂ := (⋃ j, T j) ∪ (⋃ i, S i)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_iUnion_fintype_le T).trans ((sum_le_sum fun j _ => ht j).trans_eq ?_))
      ((measureReal_iUnion_fintype_le S).trans ((sum_le_sum fun i _ => hu i).trans_eq ?_))))
  · rintro H ⟨h₂, hw⟩
    refine or_iff_not_imp_left.mpr fun ht' => ?_
    obtain ⟨i, hi⟩ := pivot_of_witness (by omega) hp hw
    refine Set.mem_iUnion.mpr ⟨i, fun j => ?_, h₂, hi⟩
    exact le_of_sq_le_sq (lt_of_not_ge (fun h => ht' (Set.mem_iUnion.mpr ⟨j, h⟩))).le
      (by linarith [hs.large])
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Paying the cover costs at `log₂ ρ > n⁶`

The column mesh uses `R = D^(1/n)`, not `D`: the integrated cover
contains a power of order `n²` of the ratio between successive levels. -/

private theorem extreme_mesh (hn : 256 ≤ n) (hρ : 0 < ρ)
    (hsize : (n : ℝ) ^ (7 * n) ≤ noiseCutoff n ρ) :
    let D := noiseCutoff n ρ
    ∃ R : ℝ, 100000 * (n : ℝ) ^ 4 ≤ R ∧ R ^ n = D ∧
      Scale n (n * (5000 * n + 4)) R (R * (D ^ 3 / √ρ)) (D ^ 4) := by
  intro D
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hn₀ : n ≠ 0 := by omega
  have hd : 1 ≤ D := (one_le_pow₀ hn₁).trans hsize
  have hd₀ : 0 < D := by linarith
  let R := D ^ ((n : ℝ)⁻¹)
  have hr₀ : 0 < R := by unfold R; positivity
  have hr : R ^ n = D := Real.rpow_inv_natCast_pow hd₀.le hn₀
  have hs : D ^ (5000 * n) = √ρ := cutoff_root (by omega) hρ
  have hR : 100000 * (n : ℝ) ^ 4 ≤ R := calc
    _ ≤ (n : ℝ) ^ 3 * n ^ 4 := mul_le_mul_of_nonneg_right
      ((by norm_num : (100000 : ℝ) ≤ 256 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hn' _))
      (by positivity)
    _ = (n : ℝ) ^ 7 := by ring
    _ ≤ R := by
      apply le_of_pow_le_pow_left₀ hn₀ hr₀.le
      rw [hr, ← pow_mul]
      exact hsize
  have hn₄ := le_self_pow₀ hn₁ (by decide : 4 ≠ 0)
  have hr₁ : 1 ≤ R := by linarith
  have hrd : R ≤ D := (le_self_pow₀ hr₁ hn₀).trans_eq hr
  have hc : D ^ 4 * R⁻¹ ^ (n * (5000 * n + 4)) ≤ R * (D ^ 3 / √ρ) := by
    rw [inv_pow, pow_mul R n, hr, pow_add D (5000 * n), hs, ← div_eq_mul_inv, ← mul_div_assoc]
    refine le_trans (b := 1 / √ρ) (by apply le_of_eq; field_simp) ?_
    exact div_le_div_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hr₁ (one_le_pow₀ hd)) (by positivity)
  refine ⟨R, hR, hr, by linarith, by linarith, ?_, by positivity, ?_,
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd)).trans hc, hc⟩
  · push_cast
    linarith only [hR, hn₄, hn₁, pow_le_pow_right₀ hn₁ (by decide : 2 ≤ 4)]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, ← hs]
    refine (mul_le_mul_of_nonneg_right hrd (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hd (by omega)

private theorem long_columns_cost {D : ℝ} (hp : p ≤ n) (hn : 256 ≤ n)
    (hR : 100000 * (n : ℝ) ^ 4 ≤ R) (hr : R ^ n = D)
    (hρ : 0 < ρ) (hs : D ^ (5000 * n) = √ρ) :
    (p : ℝ) * (Real.exp (-(R ^ 2) / 4) * √2 ^ n) ≤ (D ^ 3 / √ρ) ^ (n + 3) := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hn₄ := le_self_pow₀ hn₁ (by decide : 4 ≠ 0)
  have hr₁ : 2 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hd : 1 ≤ D := hr ▸ one_le_pow₀ (by linarith : 1 ≤ R)
  refine le_trans (b := (1 / √ρ) ^ (n + 3)) ?_ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (one_le_pow₀ hd) (by positivity)) _)
  rw [div_pow, one_pow, le_div_iff₀ (by positivity), neg_div, Real.exp_neg,
    show (p : ℝ) * ((Real.exp (R ^ 2 / 4))⁻¹ * √2 ^ n) * √ρ ^ (n + 3) =
      (p * √2 ^ n * √ρ ^ (n + 3)) / Real.exp (R ^ 2 / 4) by ring,
    div_le_iff₀ (by positivity), one_mul, ← hs, ← hr]
  calc
    _ ≤ R * R ^ n * ((R ^ n) ^ (5000 * n)) ^ (n + 3) := by
      gcongr
      · exact (Nat.cast_le.mpr hp).trans (by linarith)
      · exact Real.sqrt_le_iff.mpr ⟨hr₀.le, by nlinarith⟩
    _ = R ^ (n + 1 + n * (5000 * n * (n + 3))) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ Real.exp (R ^ 2 / 4) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      push_cast
      have h : (n : ℝ) + 1 + n * (5000 * n * (n + 3)) ≤ R / 4 := by
        linarith only [hR, hn₄, hn₁, pow_le_pow_right₀ hn₁ (by decide : 2 ≤ 4),
          pow_le_pow_right₀ hn₁ (by decide : 3 ≤ 4)]
      exact (mul_le_mul h (Real.log_le_self hr₀.le) (Real.log_nonneg (by linarith))
        (by positivity)).trans_eq (by ring)

private theorem jointCost_bound {D w : ℝ} (hp : p ≤ n) (hq : q ≤ n) (hn : 0 < n)
    (hR : 320 ≤ R) (hdim : (n : ℝ) ≤ R) (hr : R ^ n = D) (hw : 0 ≤ w) :
    p * jointCost n q R (R * w) (D ^ 4) ≤ D ^ (24 * n + 6) * w ^ (n + 3) := by
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hrd := (le_self_pow₀ hr₁ hn.ne').trans_eq hr
  have hd := hr₁.trans hrd
  have hd₀ := hr₀.trans_le hrd
  have hp' : (p : ℝ) ≤ D := (Nat.cast_le.mpr hp).trans (hdim.trans hrd)
  have hq' : (q : ℝ) ≤ D := (Nat.cast_le.mpr hq).trans (hdim.trans hrd)
  have ht : ((2 : ℝ) ^ n) ^ q ≤ D ^ n :=
    (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 2 ≤ R) n).trans_eq hr) q).trans
      (pow_le_pow_right₀ hd hq)
  have hm : R ^ q ≤ D := (pow_le_pow_right₀ hr₁ hq).trans_eq hr
  have hc : ((R ^ 7) ^ n) ^ q ≤ (D ^ 7) ^ n := by
    rw [← pow_mul R 7, Nat.mul_comm 7 n, pow_mul, hr]
    exact pow_le_pow_right₀ (one_le_pow₀ hd) hq
  have h₁ : 10 * D ^ 4 ≤ D ^ 5 := by
    rw [pow_succ' D 4]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₂ : 2 * (R ^ 3 * (R * w)) ≤ D ^ 5 * w := calc
    _ ≤ D * (D ^ 3 * (D * w)) := by gcongr; linarith
    _ = _ := by ring
  have h₃ : (320 * D ^ 4 * R) ^ q ≤ (D ^ 6) ^ n := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ hd) hq)
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ D * D ^ 4 * D := by gcongr; linarith
      _ = _ := by ring
  unfold jointCost fiberCost
  calc
    _ ≤ D * (D ^ n * (D * (( (D ^ 5) ^ n * (D * ((D ^ 5 * w) ^ n * (D ^ 6) ^ n))) *
        (D ^ 7) ^ n * (D * w) ^ 3))) := by
      gcongr ?_ * (?_ * (?_ * ((?_ ^ n * (?_ * (?_ ^ n * ?_))) * ?_ * (?_ * w) ^ 3)))
    _ = _ := by
      have he (a : ℕ) : (D ^ a) ^ n = (D ^ n) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      rw [mul_pow (D ^ 5) w, mul_pow D w, he 5, he 6, he 7, pow_add D (24 * n),
        Nat.mul_comm 24 n, pow_mul D n 24, pow_add w n]
      ring

private theorem absorb_cost {D w : ℝ} (hn : 256 ≤ n) (hD : 2 ≤ D)
    (hρ : 0 < ρ) (hs : D ^ (5000 * n) = √ρ) (hw : w = D ^ 3 / √ρ) :
    w ^ (n + 3) + D ^ (24 * n + 6) * w ^ (n + 3) ≤ w ^ (n + 2) := by
  have hd : 1 ≤ D := by linarith
  have hd₀ : 0 < D := by linarith
  have hw₀ : 0 < w := hw.symm ▸ (by positivity : 0 < D ^ 3 / √ρ)
  have h : (1 + D ^ (24 * n + 6)) * w ≤ 1 := calc
    _ ≤ (D * D ^ (24 * n + 6)) * w := by
      apply mul_le_mul_of_nonneg_right _ hw₀.le
      linarith only [one_le_pow₀ (n := 24 * n + 6) hd,
        mul_le_mul_of_nonneg_right hD (show 0 ≤ D ^ (24 * n + 6) by positivity)]
    _ ≤ 1 := by
      rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, ← hs, ← pow_succ',
        ← pow_add]
      exact pow_le_pow_right₀ hd (by omega)
  rw [← one_add_mul, pow_succ _ (n + 2), mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) h

end Signed

/-- Sharp joint signed-lift/sweep obstruction bound, for every fixed sign word.
No Wishart law, eigenframe independence, or small-ball estimate is assumed. -/
theorem extremeObstruction_le_of_cutoff (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hsize : (n : ℝ) ^ (7 * n) ≤ noiseCutoff n ρ) :
    (GaussianTails.rows n p).real {H | ExtremeObstruction (normalizedChannel H) x ρ} ≤
      (noiseCutoff n ρ ^ 3 / Real.sqrt ρ) ^ (n + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  let D := noiseCutoff n ρ
  let w := D ^ 3 / Real.sqrt ρ
  obtain ⟨R, hR, hr, hs⟩ := Signed.extreme_mesh hn hρ hsize
  have hroot : D ^ (5000 * n) = Real.sqrt ρ := cutoff_root (by omega) hρ
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₄ := le_self_pow₀ hn₁ (by decide : 4 ≠ 0)
  have hr₁ : 320 ≤ R := by linarith
  have hrd : R ≤ D := (le_self_pow₀ (by linarith : 1 ≤ R) (by omega : n ≠ 0)).trans_eq hr
  have hd : 1 ≤ D := by linarith
  have hd₀ : 0 < D := by linarith
  have hw : 0 < w := by unfold w; positivity
  have hL : 1 ≤ 2 * n * (2 * (n : ℝ) ^ 2 * D ^ 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hd))
  have hK : 16 * (2 * n * (2 * (n : ℝ) ^ 2 * D ^ 2)) ≤ D ^ 4 := calc
    _ = 64 * (n : ℝ) ^ 3 * D ^ 2 := by ring
    _ ≤ D ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right
      (by linarith only [hR, hrd, pow_le_pow_right₀ hn₁ (by decide : 3 ≤ 4),
        le_self_pow₀ hd (by decide : 2 ≠ 0), hn₄, hn₁]) (sq_nonneg _)
    _ = _ := by ring
  have he : 4 * (2 * n * Real.sqrt n * (2 * (n : ℝ) ^ 2 * D ^ 3 / Real.sqrt ρ)) ≤ R * w := calc
    _ ≤ 4 * (2 * n * (n : ℝ) * (2 * (n : ℝ) ^ 2 * D ^ 3 / Real.sqrt ρ)) := by
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    _ = 16 * (n : ℝ) ^ 4 * w := by unfold w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw.le
  have hδ : n * (8 * D ^ 3 / Real.sqrt ρ) < R * w := calc
    _ = 8 * n * w := by unfold w; ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) hw
  refine (Signed.obstruction_bound x hdim hs hL hK he hδ).trans ?_
  exact (add_le_add (Signed.long_columns_cost (by omega : m + 2 ≤ n) hn hR hr hρ hroot)
    (Signed.jointCost_bound (by omega : m + 2 ≤ n) (by omega : m + 1 ≤ n)
      (by omega) hr₁ hs.dim hr hw.le)).trans
    (Signed.absorb_cost hn (by linarith) hρ hroot rfl)

theorem extremeObstruction_le (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    (GaussianTails.rows n p).real {H | ExtremeObstruction (normalizedChannel H) x ρ} ≤
      (noiseCutoff n ρ ^ 3 / Real.sqrt ρ) ^ (n + 2) :=
  extremeObstruction_le_of_cutoff x hn hdim hρ
    (cutoff_powers (C := 7) hn (by decide) (by omega) hρ hext).1

theorem signedNetEstimate (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    SignedNetEstimate 1 n x ρ := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd := noiseCutoff_ge_one hρ hext
  have hd₀ := zero_lt_one.trans_le hd
  refine (extremeObstruction_le x hn hdim hρ hext).trans ?_
  rw [show n + 2 = 5 + p by omega, pow_add]
  unfold signedNetCost
  simp only [Nat.cast_one, one_mul]
  refine mul_le_mul (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn₁))
    (pow_le_pow_left₀ (by positivity) ?_ p) (by positivity) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_right ?_ ?_)
  · exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn₁) (one_le_pow₀ hd)))
  · positivity
  · exact le_add_of_nonneg_right (abs_nonneg _)

/-- Unconditional list inclusion in the physical channel/noise experiment,
at a scale smaller than the one-bit genie risk, for each transmitted word. -/
theorem gaussian_extreme_list (x : Word (3 + p)) (hn : 256 ≤ 3 + p) (hρ : 0 < ρ)
    (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | x ∉ extremeList (scaledChannel z.1) (scaledData ρ (observe ρ z.1 x z.2)) hρ} ≤
        2 / Real.sqrt ρ ^ (3 + p + 1) :=
  extreme_list_relative (C := 1) x hn le_rfl (by omega) hρ hext
    (signedNetEstimate _ hn (by omega) hρ hext)

/-! ### Very small radii in the halving branch -/

private theorem obstruction_sharp_of_cutoff (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hsize : (n : ℝ) ^ (7 * n) ≤ noiseCutoff n ρ) :
    (GaussianTails.rows n p).real {H | ExtremeObstruction (normalizedChannel H) x ρ} ≤
      1 / Real.sqrt ρ ^ (n + 1) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd := (one_le_pow₀ hn₁).trans hsize
  refine (extremeObstruction_le_of_cutoff x hn hdim hρ hsize).trans ?_
  rw [div_pow, ← pow_mul]
  refine (div_le_div_of_nonneg_right (pow_le_pow_right₀ hd (show 3 * (n + 2) ≤ 5000 * n by omega))
    (by positivity)).trans_eq ?_
  rw [cutoff_root (by omega) hρ, pow_succ _ (n + 1)]
  field_simp

/-- The cost of all possible halving levels is paid at once. Here `u⁻²` is
an auxiliary scale for the signed estimate, not the decoder's SNR. -/
theorem shifted_tiny_bound (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    {u : ℝ} (hu : 0 < u) (ht : (n : ℝ) ^ (35000 * n ^ 2) ≤ u⁻¹) :
    (GaussianTails.rows n p).real {H | let B := normalizedChannel H
      B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧
      ∃ k, 2 ≤ k ∧ k ≤ p ∧ Shifted.Witness B x k u} ≤ (u / 65536) ^ n := by
  let r := u⁻¹ ^ 2
  let D := noiseCutoff n r
  have hr : 0 < r := by unfold r; positivity
  have hs : Real.sqrt r = u⁻¹ := Real.sqrt_sq (by positivity)
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : D ^ (5000 * n) = u⁻¹ := (cutoff_root (by omega : 0 < n) hr).trans hs
  have hsize : (n : ℝ) ^ (7 * n) ≤ D := by
    apply le_of_pow_le_pow_left₀ (by omega : 5000 * n ≠ 0) (by unfold D noiseCutoff; positivity)
    rw [hroot, ← pow_mul, show 7 * n * (5000 * n) = 35000 * n ^ 2 by ring]
    exact ht
  have hd : 1 ≤ D := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n)).trans hsize
  have hlarge : (65536 : ℝ) ^ n ≤ D := by
    refine le_trans ?_ hsize
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (65536 : ℝ) ≤ 256 ^ 7).trans
      (pow_le_pow_left₀ (by norm_num) hn' _)) _
  refine (measureReal_mono ?_).trans ((obstruction_sharp_of_cutoff x hn hdim hr hsize).trans ?_)
  · rintro H ⟨h₂, k, hk, hk', hw⟩
    refine hw.extremeObstruction hk (by omega) hn hu.le hd ?_ h₂
    rw [hs, div_inv_eq_mul]
    exact le_mul_of_one_le_left hu.le (by linarith)
  · have ht' : (65536 : ℝ) ^ n ≤ u⁻¹ :=
      hlarge.trans ((le_self_pow₀ hd (by omega : 5000 * n ≠ 0)).trans_eq hroot)
    rw [hs, inv_pow, one_div, inv_inv, pow_succ, div_pow, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (by positivity : 0 < (65536 : ℝ) ^ n) ht'

open Filter in
theorem shifted_tiny_radius :
    ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ x : Word p,
      ∀ k, smallBucketCount n / 4 < k → k ≤ p → ∀ u : ℝ, 0 < u →
      u ≤ Real.exp (-((n : ℝ) ^ 3)) →
      (GaussianTails.rows n p).real {H | let B := normalizedChannel H
        B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧ Shifted.Witness B x k u} ≤
        (u / 65536) ^ n := by
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1 / 35000)
  filter_upwards [eventually_ge_atTop 256, hlog] with n hn hl
  intro p hp x k hk hk' u hu ht
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  simp only [Function.comp_apply, id_eq, Real.norm_natCast,
    Real.norm_of_nonneg (Real.log_nonneg hn')] at hl
  have hsize : (n : ℝ) ^ (35000 * n ^ 2) ≤ u⁻¹ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    linarith only [(Real.log_le_iff_le_exp hu).mpr ht,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (n : ℝ))]
  refine (measureReal_mono ?_).trans (shifted_tiny_bound x hn (by omega) hu hsize)
  exact fun _ h => ⟨h.1, k, by unfold smallBucketCount at hk; omega, hk', h.2⟩

section High

open GaussianTails (rows)
open scoped Real

private theorem high_cutoff_iff (hn : 0 < n) (hρ : 0 < ρ) :
    (n : ℝ) ^ (7 * n) ≤ noiseCutoff n ρ ↔ (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ := by
  have hd : 0 ≤ noiseCutoff n ρ := by unfold noiseCutoff; positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) hd (by omega : 5000 * n ≠ 0), cutoff_root hn hρ,
    Real.le_sqrt (by positivity) hρ.le, ← pow_mul, ← pow_mul,
    show 7 * n * (5000 * n * 2) = 70000 * n ^ 2 by ring]

theorem high_of_extreme (hn : 256 ≤ n) (hρ : 0 < ρ) (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ :=
  (high_cutoff_iff (by omega) hρ).mp (cutoff_powers hn (by decide : 1 ≤ 7) (by omega) hρ hext).1

private theorem shifted_noise_sharp (hn : 256 ≤ n) (hρ : 0 < ρ)
    (hlog : Real.logb 2 ρ ≤ (n : ℝ) ^ 6) :
    Real.exp (-((n : ℝ) ^ 9) / 4) * √2 ^ n ≤ 1 / √ρ ^ (n + 1) := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hlog
  have hu := hlog.trans (mul_le_of_le_one_right (by positivity) hl)
  have h₉ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn' 2)
    (show 0 ≤ (n : ℝ) ^ 7 by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_pow, Real.log_pow, Real.log_sqrt (by norm_num), Real.log_sqrt hρ.le]
  push_cast
  linarith only [h₉, le_self_pow₀ hn₁ (by decide : 7 ≠ 0),
    pow_le_pow_right₀ hn₁ (by decide : 6 ≤ 7), mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (n : ℝ) + 1 by positivity)]

private theorem shifted_high_buckets (x : Word p) (hn : 256 ≤ n) (hp : p ≤ n)
    (hρ : 0 < ρ) (hd : 65536 * (n : ℝ) ^ 2 ≤ noiseCutoff n ρ) :
    ((rows n p).prod (stdGaussian (Vec n))).real (shiftedBad x n ρ) ≤
      ((rows n p).prod (stdGaussian (Vec n))).real (shiftedWitnessBad x n ρ) +
        1 / √ρ ^ (n + 1) := by
  let D := noiseCutoff n ρ
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  change 65536 * (n : ℝ) ^ 2 ≤ D at hd
  have hd' : 16384 ≤ D := by nlinarith
  have hd₁ : 1 ≤ D := by linarith
  have hd₀ : 0 < D := by linarith
  have hnd : √n ≤ D := Real.sqrt_le_iff.mpr ⟨hd₀.le, by nlinarith⟩
  have hr : D ^ (5000 * n) = √ρ := cutoff_root (by omega) hρ
  let η := 1 / (√n * D ^ 5000)
  have hη : 0 < η := by unfold η; positivity
  have ht : bucketTailStart η ≤ ρ / n := by
    have hm : max 64 (16384 / η) ≤ D ^ 5002 := by
      refine max_le (le_trans (by linarith : 64 ≤ D) (le_self_pow₀ hd₁ (by decide))) ?_
      unfold η
      rw [one_div, div_inv_eq_mul]
      calc
        _ ≤ D * (D * D ^ 5000) := by gcongr
        _ = D ^ 5002 := by rw [← pow_succ', ← pow_succ']
    rw [bucketTailStart, ← Real.sq_sqrt (show 0 ≤ ρ / n by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.sqrt_div hρ.le, le_div_iff₀ (by positivity)]
    calc
      _ ≤ D * (D ^ 5002) ^ 13 * D := by gcongr; linarith
      _ ≤ _ := by
        rw [← pow_mul, ← pow_succ', ← pow_succ, ← hr]
        exact pow_le_pow_right₀ hd₁ (by omega)
  refine (shiftedBad_le_witness x (by omega) hp hρ hη ht).trans_eq ?_
  have he : η / √(ρ / n) = 1 / (D ^ 5000 * √ρ) := by
    rw [Real.sqrt_div hρ.le]
    unfold η
    field_simp
  rw [he, div_pow, one_pow, mul_pow, ← pow_mul, hr, pow_succ']

/-- The actual two-regime list has a sharp unconditional tail even *below*
the `log₂ ρ = n⁶` switch. No restriction on the data-dependent starting
word is needed, and the same signed event pays for all halving levels. -/
theorem tailFailureBound_high (x : Word p) (hn : 256 ≤ n) (hdim : p + 3 = n)
    (hρ : 0 < ρ) (hs : (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ) :
    tailFailureBound n x ρ ≤ 4 / √ρ ^ (n + 1) := by
  let D := noiseCutoff n ρ
  have hsize : (n : ℝ) ^ (7 * n) ≤ D := (high_cutoff_iff (by omega) hρ).mpr hs
  have hd := cutoff_quadratic hn (by decide : 1 ≤ 7) hsize
  have hg := obstruction_sharp_of_cutoff x hn hdim hρ hsize
  have hw := noise_sharp_of_cutoff hn hρ hd
  unfold tailFailureBound
  split
  · refine (add_le_add hg hw).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  next hext =>
    have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hd₁ : 1 ≤ D := by nlinarith
    have hnd : √n ≤ D := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hf : ((rows n p).prod (stdGaussian (Vec n))).real (shiftedWitnessBad x n ρ) ≤
        1 / √ρ ^ (n + 1) + 1 / √ρ ^ (n + 1) := by
      refine failure_union hg ((GaussianTails.norm_sq_upper n _).trans hw) ?_
      rintro H w hH hnw ⟨h₂, k, hk, hk', hW⟩
      have hv : ‖w‖ ≤ D := le_of_sq_le_sq (lt_of_not_ge hnw).le (by linarith)
      apply hH
      exact hW.extremeObstruction (by unfold smallBucketCount at hk; omega) (by omega) hn
        (by unfold Shifted.noiseRadius; positivity) hd₁
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) h₂
    have hb := shifted_high_buckets x hn (by omega) hρ hd
    exact (add_le_add (hb.trans (add_le_add hf le_rfl))
      (shifted_noise_sharp hn hρ (le_of_not_gt hext))).trans_eq (by ring)

theorem gaussian_pinned_high (x : Word (3 + p)) (hn : 256 ≤ 3 + p) (hρ : 0 < ρ)
    (hs : ((3 + p : ℕ) : ℝ) ^ (70000 * (3 + p) ^ 2) ≤ ρ)
    (a : Observation (3 + p) → Word 3 → Word p) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | let obs := (z.1, observe ρ z.1 x z.2)
           x ∉ pinnedList ρ obs (a obs)} ≤ 4 / √ρ ^ (3 + p + 1) :=
  (pinnedList_miss x hρ a).trans (tailFailureBound_high _ hn (by omega) hρ hs)

private theorem genie_high_lower (hn : 4 ≤ n) (hρ : 2 ≤ ρ) :
    (√ρ)⁻¹ ^ n / 2 / Real.pi ≤ g n ρ := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ₀ : 0 < ρ := by linarith
  let f := fun u : ℝ => (√(1 + ρ / n * (1 + u ^ 2)))⁻¹ ^ n / (1 + u ^ 2)
  have hg : g n ρ = (∫ u in Set.Ioi (0 : ℝ), f u) / Real.pi := g_craig n hρ₀.le
  have hi : IntegrableOn f (Set.Ioi 0) := by
    by_contra h
    rw [integral_undef h, zero_div] at hg
    exact (g_pos n ρ).ne' hg
  have ht : ρ / n * 4 ≤ ρ :=
    (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ ρ / n)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hl (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) : (√ρ)⁻¹ ^ n / 2 ≤ f u := by
    have hu' : 1 + u ^ 2 ≤ 2 := by nlinarith [hu.1, hu.2]
    have hs : 1 + ρ / n * (1 + u ^ 2) ≤ ρ := by
      linarith only [hρ, ht, mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ ρ / n)]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hu').trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hs)) n) (by positivity)
  have h := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne hl
    (hi.mono_set Set.Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one] at h
  rw [hg]
  exact div_le_div_of_nonneg_right (h.trans (setIntegral_mono_set hi
    (ae_of_all _ fun u => by unfold f; positivity) Set.Ioc_subset_Ioi_self.eventuallySubset))
    Real.pi_pos.le

/-- The extra inverse square root of SNR absorbs even an `exp (2n)`
factor, giving the uniform `o(exp(-n) gₙ)` target of both manuscripts. -/
theorem high_genie_bound (hn : 256 ≤ n) (hρ : 0 < ρ) (hs : (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ) :
    4 / √ρ ^ (n + 1) ≤ Real.exp (-(2 * n)) * g n ρ := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hr : (n : ℝ) ^ (n + 1) ≤ √ρ := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hn₁ (by have := Nat.le_self_pow (by decide : 2 ≠ 0) n; omega)).trans hs
  have hρ' : 2 ≤ ρ := by
    have h := (le_self_pow₀ hn₁ (by omega : n + 1 ≠ 0)).trans hr
    nlinarith [Real.sq_sqrt hρ.le]
  have he : Real.exp (2 * n) ≤ (n : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hc : Real.exp (2 * n) * (8 * Real.pi) ≤ √ρ := by
    rw [pow_succ] at hr
    exact (mul_le_mul he (by linarith [Real.pi_lt_four]) (by positivity) (by positivity)).trans hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (genie_high_lower (by omega) hρ') (Real.exp_pos _).le)
  rw [Real.exp_neg, inv_pow, pow_succ]
  field_simp
  linarith only [hc]

/-- Mathlib-only statement. The list is chosen before the transmitted word,
and its size is bounded on every input, not just almost surely. -/
theorem pinned_high_statement (n : ℕ) (ρ : ℝ) (hn : 256 ≤ n) (hρ : 0 < ρ)
    (hs : (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let ν : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ => μ
    let G := ∫ w, (gaussianReal 0 1).real (Set.Ioi (√(ρ * (∑ i, (w i) ^ 2) / n))) ∂μ
    ∃ L : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Finset (Fin n → Bool),
      Measurable L ∧
      (∀ z, (L z).card ≤ if (n : ℝ) ^ 6 < Real.logb 2 ρ then 8 * (n - 1)
        else 8 * ((1 + max 16 (4 * Nat.clog 2 n)) * (n - 2))) ∧
      ∀ x : Fin n → Bool, (ν.prod μ).real {z | x ∉ L (z.1, fun r =>
        √(ρ / n) * ∑ i, z.1 r i * (if x i then 1 else -1) + z.2 r)} ≤
          Real.exp (-(2 * n)) * G := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  intro μ ν G
  let a : Observation (3 + p) → Word 3 → Word p := fun _ _ _ => true
  refine ⟨fun z => pinnedList ρ z (a z), measurable_pinnedList ρ measurable_const, ?_, fun x => ?_⟩
  · intro z
    split
    next he =>
      simpa only [pinnedList, dite_eq_left hρ, ite_eq_left he, show 3 + p - 1 = p + 2 by omega]
        using card_extremeList (p := p) (scaledChannel z.1) (scaledData ρ z.2) hρ
    next =>
      rw [show 3 + p - 2 = p + 1 by omega]
      exact card_pinnedList _ _ _
  · have h := (gaussian_pinned_high x hn hρ hs a).trans (high_genie_bound hn hρ hs)
    rw [g_eq_integral] at h
    exact h

end High

/-! ### Original signed least-squares lift, `paper/paper.tex` (11) -/

namespace Original

abbrev Variables (p : ℕ) := (Fin p → ℝ) × Mat p p

def Admissible (v : Variables p) : Prop :=
  v.2ᵀ = v.2 ∧ ∀ i, v.2 i i = 1

def upperSq (X : Mat p p) : ℝ := ∑ i, ∑ j, if i < j then X i j ^ 2 else 0

def cost (B : Mat n p) (y : Vec n) (ρ : ℝ) (v : Variables p) : ℝ :=
  ‖B.toEuclideanLin (euclid v.1) - y‖ ^ 2 +
  ‖B * v.2 - vecMulVec (fun i => y i) v.1‖ ^ 2 / p +
  (‖euclid v.1‖ ^ 2 + upperSq v.2) / (ρ * p ^ 2)

theorem frobenius_upper {v : Variables p} (hv : Admissible v) :
    ‖v.2‖ ^ 2 = (p : ℝ) + 2 * upperSq v.2 := by
  let f := fun i j => if i < j then v.2 i j ^ 2 else (0 : ℝ)
  have he (i j : Fin p) : v.2 j i ^ 2 =
      (if i = j then (1 : ℝ) else 0) + f i j + f j i := by
    have hij : v.2 j i = v.2 i j := congrFun (congrFun hv.1 i) j
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt, h.ne, hij]
    · simp [f, h, hv.2]
    · simp [f, h, h.not_gt, h.ne']
  rw [frobenius_sq]
  simp only [he, sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  change _ + upperSq v.2 + upperSq v.2 = _
  simp [two_mul, add_assoc]

def quadratic (B : Mat n p) (y : Vec n) (ρ : ℝ) (v : Variables p) : ℝ :=
  ‖B.toEuclideanLin (euclid v.1) - y‖ ^ 2 +
  ‖B * v.2 - vecMulVec (fun i => y i) v.1‖ ^ 2 / p +
  (‖euclid v.1‖ ^ 2 + ‖v.2‖ ^ 2 / 2) / (ρ * p ^ 2)

theorem quadratic_eq (B : Mat n p) (y : Vec n) (ρ : ℝ) {v : Variables p} (hv : Admissible v) :
    quadratic B y ρ v = cost B y ρ v + ((p : ℝ) / 2) / (ρ * p ^ 2) := by
  rw [quadratic, cost, frobenius_upper hv]
  ring

private abbrev Rows (n p : ℕ) :=
  Fin n ⊕ (Fin p × Fin n) ⊕ Fin p ⊕ (Fin p × Fin p)

private def largeDesign (B : Mat n p) (y : Vec n) (ρ : ℝ) :
    Variables p →ₗ[ℝ] EuclideanSpace ℝ (Rows n p) where
  toFun v := WithLp.toLp 2 (Sum.elim (B *ᵥ v.1) (Sum.elim
    (fun ji => (B * v.2 - vecMulVec (fun i => y i) v.1) ji.2 ji.1 / Real.sqrt p)
    (Sum.elim (fun i => v.1 i / Real.sqrt (ρ * p ^ 2))
      (fun ji => v.2 ji.2 ji.1 / Real.sqrt (2 * (ρ * p ^ 2))))))
  map_add' u v := by
    ext (i | i | i | i) <;>
      simp [mulVec_add, Matrix.mul_add, vecMulVec_apply] <;> ring
  map_smul' c v := by
    ext (i | i | i | i) <;>
      simp [mulVec_smul, Matrix.mul_smul, vecMulVec_apply] <;> ring

private def largeTarget (y : Vec n) (p : ℕ) : EuclideanSpace ℝ (Rows n p) :=
  WithLp.toLp 2 (Sum.elim (fun i => y i) 0)

private theorem design_cost (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (v : Variables p) :
    ‖largeDesign B y ρ v - largeTarget y p‖ ^ 2 = quadratic B y ρ v := by
  rw [EuclideanSpace.real_norm_sq_eq, quadratic, EuclideanSpace.real_norm_sq_eq,
    frobenius_sq, euclid_sq, frobenius_sq]
  simp only [largeDesign, largeTarget, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    sub_zero, Fintype.sum_prod_type, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ρ * p ^ 2),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (ρ * p ^ 2)), ← Finset.sum_div]
  change (∑ i, (B.toEuclideanLin (euclid v.1) i - y i) ^ 2) + _ = _
  ring

private theorem largeDesign_injective (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) :
    Function.Injective (largeDesign B y ρ) := by
  intro u v h
  apply Prod.ext
  · funext i
    have he := congrArg (fun z : EuclideanSpace ℝ (Rows n p) =>
      z (Sum.inr (Sum.inr (Sum.inl i)))) h
    exact (div_left_inj' (by positivity : Real.sqrt (ρ * p ^ 2) ≠ 0)).mp he
  · ext i j
    have he := congrArg (fun z : EuclideanSpace ℝ (Rows n p) =>
      z (Sum.inr (Sum.inr (Sum.inr (j, i))))) h
    exact (div_left_inj' (by positivity : Real.sqrt (2 * (ρ * p ^ 2)) ≠ 0)).mp he

private def directions (p : ℕ) : Submodule ℝ (Variables p) where
  carrier := {v | v.2ᵀ = v.2 ∧ ∀ i, v.2 i i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp [ha, hb, ha', hb']
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    simp [ha, ha']

private theorem admissible_iff (v : Variables p) :
    Admissible v ↔ v - (0, 1) ∈ directions p := by
  change _ ↔ (v.2 - 1)ᵀ = v.2 - 1 ∧ ∀ i, (v.2 - 1) i i = 0
  simp [Admissible, sub_eq_zero]

def Minimizes (B : Mat n p) (y : Vec n) (ρ : ℝ) (v : Variables p) : Prop :=
  Admissible v ∧ ∀ u, Admissible u → cost B y ρ v ≤ cost B y ρ u

/-- Orthogonal projection onto the image of the zero-diagonal symmetric
directions. The two ridge blocks make the design injective. -/
theorem unique_minimizer (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) :
    ∃! v, Minimizes B y ρ v := by
  let L := largeDesign B y ρ
  let b : Variables p := (0, 1)
  let U := (directions p).map L
  let t := largeTarget y p - L b
  obtain ⟨c, hc, hLc⟩ := Submodule.mem_map.mp (U.starProjection_apply_mem t)
  let v := c + b
  have hv : Admissible v := (admissible_iff _).mpr (by change c + b - b ∈ _; simpa using hc)
  have he (u : Variables p) (hu : Admissible u) :
      cost B y ρ u = cost B y ρ v + ‖L (u - v)‖ ^ 2 := by
    have hm : L (u - v) ∈ U := by
      refine Submodule.mem_map.mpr ⟨u - v, ?_, rfl⟩
      rw [show u - v = (u - b) - c by unfold v; abel]
      exact (directions p).sub_mem ((admissible_iff _).mp hu) hc
    have ho : ⟪L (u - v), L v - largeTarget y p⟫ = 0 := by
      have h : L v - largeTarget y p = -(t - U.starProjection t) := by
        unfold v
        rw [map_add, hLc]
        unfold t
        abel
      rw [h, inner_neg_right, U.inner_right_of_mem_orthogonal hm (U.sub_starProjection_mem_orthogonal _),
        neg_zero]
    have q := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [show L (u - v) + (L v - largeTarget y p) = L u - largeTarget y p by rw [map_sub]; abel,
      ← sq, ← sq, ← sq, design_cost B y hρ u, design_cost B y hρ v,
      quadratic_eq B y ρ hu, quadratic_eq B y ρ hv] at q
    linarith
  refine ⟨v, ⟨hv, fun u hu => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (he u hu).symm⟩,
    fun u hu => ?_⟩
  have hz : ‖L (u - v)‖ = 0 := by nlinarith [he u hu.1, hu.2 v hv]
  exact sub_eq_zero.mp (largeDesign_injective B y hρ hp ((norm_eq_zero.mp hz).trans (map_zero L).symm))

def solve (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) :=
  Classical.choose (unique_minimizer B y hρ hp).exists

theorem solve_spec (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) :
    Minimizes B y ρ (solve B y hρ hp) :=
  Classical.choose_spec (unique_minimizer B y hρ hp).exists

private theorem continuous_cost (ρ : ℝ) :
    Continuous fun t : (Mat n p × Vec n) × Variables p => cost t.1.1 t.1.2 ρ t.2 := by
  have hv : Continuous fun t : (Mat n p × Vec n) × Variables p => euclid t.2.1 := by
    unfold euclid
    fun_prop
  have hm : Continuous fun t : (Mat n p × Vec n) × Variables p =>
      t.1.1.toEuclideanLin (euclid t.2.1) :=
    (continuous_matrix_apply (n := n) (p := p)).comp (continuous_fst.fst.prodMk hv)
  have ht : Continuous fun X : Mat p p => upperSq X := by
    unfold upperSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact Continuous.if_const _ (by fun_prop) continuous_const
  unfold cost
  refine (((hm.sub continuous_fst.snd).norm.pow 2).add
    (Continuous.div_const (by fun_prop) _)).add ?_
  exact ((hv.norm.pow 2).add (ht.comp continuous_snd.snd)).div_const _

set_option maxHeartbeats 600000 in
private theorem closed_minimizers (n p : ℕ) (ρ : ℝ) :
    IsClosed {t : (Mat n p × Vec n) × Variables p | Minimizes t.1.1 t.1.2 ρ t.2} := by
  have hc := continuous_cost (n := n) (p := p) ρ
  have hfix (v : Variables p) : Continuous fun t : (Mat n p × Vec n) × Variables p =>
      cost t.1.1 t.1.2 ρ v := by
    have h := hc.comp (continuous_fst (Y := Variables p) |>.prodMk (continuous_const (y := v)))
    exact h
  simp only [Minimizes, Admissible, Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)).inter ?_
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le hc (hfix v)

/-- The graph is closed: compare with every *fixed* admissible competitor.
Uniqueness makes its closed-set projections the preimages of the solve. -/
theorem measurable_solve (hρ : 0 < ρ) (hp : 0 < p) :
    Measurable fun t : Mat n p × Vec n => solve t.1 t.2 hρ hp := by
  let _ : SecondCountableTopology (Mat n p) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin p → ℝ))
  let _ : SecondCountableTopology (Mat p p) :=
    inferInstanceAs (SecondCountableTopology (Fin p → Fin p → ℝ))
  let _ : SigmaCompactSpace (Mat n p) :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin p → ℝ))
  let _ : SigmaCompactSpace (Mat p p) :=
    inferInstanceAs (SigmaCompactSpace (Fin p → Fin p → ℝ))
  let F := {t : (Mat n p × Vec n) × Variables p | Minimizes t.1.1 t.1.2 ρ t.2}
  refine measurable_of_isClosed fun s hs => ?_
  have he : (fun t : Mat n p × Vec n => solve t.1 t.2 hρ hp) ⁻¹' s =
      Prod.fst '' (F ∩ Prod.snd ⁻¹' s) := by
    ext t
    constructor
    · exact fun h => ⟨(t, solve t.1 t.2 hρ hp), ⟨solve_spec _ _ hρ hp, h⟩, rfl⟩
    · rintro ⟨⟨z, v⟩, ⟨hv, h⟩, rfl⟩
      change solve z.1 z.2 hρ hp ∈ s
      rw [(unique_minimizer z.1 z.2 hρ hp).unique (solve_spec _ _ hρ hp) hv]
      exact h
  rw [he]
  exact measurable_closed_projection ((closed_minimizers n p ρ).inter (hs.preimage continuous_snd))

def truth (x : Word p) : Variables p := (signs x, vecMulVec (signs x) (signs x))

theorem truth_admissible (x : Word p) : Admissible (truth x) := by
  refine ⟨transpose_vecMulVec _ _, fun i => ?_⟩
  exact (sq _).symm.trans (sign_sq (x i))

theorem quadratic_truth (B : Mat n p) (y : Vec n) (x : Word p) (ρ : ℝ) (hp : 0 < p) :
    quadratic B y ρ (truth x) =
      2 * ‖y - B.toEuclideanLin (signal x)‖ ^ 2 +
        ((p : ℝ) + (p : ℝ) ^ 2 / 2) / (ρ * p ^ 2) := by
  have hx : ‖WithLp.toLp 2 (signs x)‖ ^ 2 = p := signs_sq x
  have he : ‖WithLp.toLp 2 (B *ᵥ signs x - (fun i => y i))‖ =
      ‖y - B.toEuclideanLin (signal x)‖ := norm_sub_rev (B.toEuclideanLin (signal x)) y
  simp only [quadratic, truth, mul_vecMulVec, ← sub_vecMulVec, frobenius_outer,
    mul_pow, hx, signs_sq, he]
  rw [norm_sub_rev, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  change ‖y - B.toEuclideanLin (signal x)‖ ^ 2 + _ + _ = _
  ring

theorem solve_cost (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) (x : Word p)
    {D : ℝ} (hD : 1 ≤ D) (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ D / Real.sqrt ρ) :
    quadratic B y ρ (solve B y hρ hp) ≤ 4 * D ^ 2 / ρ := by
  have hs := solve_spec B y hρ hp
  have hu := truth_admissible x
  refine le_trans (b := quadratic B y ρ (truth x)) ?_ ?_
  · rw [quadratic_eq _ _ _ hs.1, quadratic_eq _ _ _ hu]
    exact add_le_add_left (hs.2 _ hu) _
  rw [quadratic_truth B y x ρ hp]
  have hn := pow_le_pow_left₀ (norm_nonneg _) noise 2
  rw [div_pow, Real.sq_sqrt hρ.le] at hn
  have hr : ((p : ℝ) + (p : ℝ) ^ 2 / 2) / (ρ * p ^ 2) ≤ 2 * D ^ 2 / ρ := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [div_le_div_iff₀ (by positivity) hρ, mul_comm _ ρ, mul_left_comm (2 * D ^ 2),
      mul_le_mul_iff_right₀ hρ]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ D ^ 2 by nlinarith)
      (sq_nonneg (p : ℝ))]
  rw [mul_div_assoc (2 : ℝ)] at hr
  rw [mul_div_assoc (4 : ℝ)]
  linarith

theorem solve_fit (B : Mat n p) (y : Vec n) (hρ : 0 < ρ) (hp : 0 < p) (x : Word p)
    {D : ℝ} (hD : 1 ≤ D) (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ D / Real.sqrt ρ) :
    let v := solve B y hρ hp
    SignedFit B y v.1 v.2 (3 * p * D) (3 * p * D / Real.sqrt ρ) := by
  let v := solve B y hρ hp
  let V := ‖euclid v.1‖
  let X := ‖v.2‖
  let e := ‖B.toEuclideanLin (euclid v.1) - y‖
  let f := ‖B * v.2 - vecMulVec (fun i => y i) v.1‖
  have hcost : e ^ 2 + f ^ 2 / p + (V ^ 2 + X ^ 2 / 2) / (ρ * p ^ 2) ≤
      4 * D ^ 2 / ρ := solve_cost B y hρ hp x hD noise
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hD' : 0 < D := by linarith
  have hreg : V ^ 2 + X ^ 2 / 2 ≤ 4 * (p : ℝ) ^ 2 * D ^ 2 := by
    have hr := (le_add_of_nonneg_left (by positivity : 0 ≤ e ^ 2 + f ^ 2 / p)).trans hcost
    rw [div_le_iff₀ (by positivity)] at hr
    exact hr.trans_eq (by field_simp)
  have hres : e ^ 2 + f ^ 2 / p ≤ 4 * D ^ 2 / ρ :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (V ^ 2 + X ^ 2 / 2) / (ρ * p ^ 2))).trans hcost
  have h₁ : e ^ 2 ≤ 4 * D ^ 2 / ρ := (le_add_of_nonneg_right (by positivity)).trans hres
  have h₂ := (div_le_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < p)).mp
    ((le_add_of_nonneg_left (sq_nonneg e)).trans hres)
  have had := (solve_spec B y hρ hp).1
  refine ⟨had.1, had.2, ?_, ?_, ?_, ?_⟩
  · exact le_of_sq_le_sq (by change V ^ 2 ≤ _; nlinarith [sq_nonneg X, sq_nonneg (p * D)]) (by positivity)
  · exact le_of_sq_le_sq (by change X ^ 2 ≤ _; nlinarith [sq_nonneg V, sq_nonneg (p * D)]) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hρ.le]
    exact h₁.trans (div_le_div_of_nonneg_right (by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
        (sq_nonneg D)]) hρ.le)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hρ.le]
    rw [div_mul_eq_mul_div] at h₂
    exact h₂.trans (div_le_div_of_nonneg_right (by
      nlinarith [mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
        (sq_nonneg D), sq_nonneg ((p : ℝ) * D)]) hρ.le)

theorem exact (B : Mat n p) (y : Vec n) (x : Word p) (hρ : 0 < ρ) (hp : 0 < p)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ)
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ noiseCutoff n ρ / Real.sqrt ρ)
    (gap : (1 + 3 * p) * noiseCutoff n ρ / Real.sqrt ρ < B.toEuclideanLin.singularValues (p - 1)) :
    rounding (solve B y hρ hp).1 = x := by
  apply (solve_fit B y hρ hp x (noiseCutoff_ge_one hρ hext) noise).exact x noise
  rwa [← add_div, ← one_add_mul]

private theorem solve_cap (hn : 16 ≤ n) (hdim : p + 3 = n) (hρ : 0 < ρ)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    let D := noiseCutoff n ρ
    3 * p * D ≤ D ^ 2 + (p + 1) := by
  intro D
  have hd : 65536 * (n : ℝ) ≤ D := (extreme_scale hn hρ hext).1
  have hp : (p : ℝ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
  have h : 3 * (p : ℝ) ≤ D := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ D by linarith), Nat.cast_nonneg (α := ℝ) p]

/-- Standalone recovery of the rounded solution of (11) in the true branch.
This absolute error bound does not need a second singular value test. -/
theorem gaussian_exact (x : Word p) (hn : 16 ≤ n) (hdim : p + 3 = n) (hρ : 0 < ρ)
    (hext : (n : ℝ) ^ 6 < Real.logb 2 ρ) :
    ((GaussianTails.rows n p).prod (stdGaussian (Vec n))).real
      {z | let B := normalizedChannel z.1
           rounding (solve B (normalizedData B x z.2 ρ) hρ (by omega)).1 ≠ x} ≤ 3 / ρ := by
  let D := noiseCutoff n ρ
  have hw' := (GaussianTails.norm_sq_upper n (D ^ 2)).trans (extreme_noise hn hρ hext)
  refine (failure_union (extreme_lowGain hn hdim hρ hext) hw' ?_).trans_eq (by ring)
  intro H w hH hw hf
  apply hf
  refine Original.exact _ _ _ hρ (by omega) hext ?_ ?_
  · rw [normalized_noise]
    exact div_le_div_of_nonneg_right (le_of_sq_le_sq (lt_of_not_ge hw).le
      (zero_le_one.trans (noiseCutoff_ge_one hρ hext))) (Real.sqrt_nonneg _)
  · have hh : gainCutoff p D ρ < (normalizedChannel H).toEuclideanLin.singularValues (p - 1) :=
      lt_of_not_ge hH
    refine lt_of_le_of_lt ?_ hh
    unfold gainCutoff
    rw [one_add_mul]
    exact div_le_div_of_nonneg_right (add_le_add_right (solve_cap hn hdim hρ hext) _)
      (Real.sqrt_nonneg _)

def extremeList (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p)) (hρ : 0 < ρ) (hp : 0 < p) :=
  pinUnion fun c =>
    let B := A.submatrix id (Fin.natAdd 3)
    let v := pinData A y c
    insert (rounding (solve B v hρ hp).1) (terminalList B v)

theorem card_extremeList (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p))
    (hρ : 0 < ρ) (hp : 0 < p) : (extremeList A y hρ hp).card ≤ 8 * (p + 2) :=
  card_pinUnion _ fun _ => (card_insert_le _ _).trans (Nat.add_le_add_right (card_terminalList _ _) 1)

theorem measurable_extremeList {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat (3 + p) (3 + p)}
    {v : Ω → Vec (3 + p)} (hρ : 0 < ρ) (hp : 0 < p) (ha : Measurable A) (hv : Measurable v) :
    Measurable fun t => extremeList (A t) (v t) hρ hp :=
  measurable_liftList (fun B y => rounding (solve B y hρ hp).1)
    (measurable_rounding.comp (measurable_solve hρ hp).fst) ha hv

theorem pinned_extreme_exact (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p)) (x : Word (3 + p))
    (hn : 16 ≤ 3 + p) (hρ : 0 < ρ) (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ)
    (noise : ‖y - A.toEuclideanLin (signal x)‖ ≤ noiseCutoff (3 + p) ρ / Real.sqrt ρ)
    (good : ¬ExtremeObstruction (A.submatrix id (Fin.natAdd 3))
      (fun j => x (Fin.natAdd 3 j)) ρ) :
    x ∈ extremeList A y hρ (by omega) := by
  apply mem_pinUnion
  rw [← true_pins_residual A y x] at noise
  have hp : 0 < p := by omega
  have hf := solve_fit (A.submatrix id (Fin.natAdd 3)) _ hρ hp
    (fun j => x (Fin.natAdd 3 j)) (noiseCutoff_ge_one hρ hext) noise
  exact hf.extreme_list _ (by omega) hρ hext (solve_cap hn (by omega) hρ hext) noise good

/-- The larger lift in `paper/paper.tex` has the same sharp pinned-list guarantee
as the smaller diagonal system in `cubic`, under the physical law. -/
theorem gaussian_extreme_list (x : Word (3 + p)) (hn : 256 ≤ 3 + p) (hρ : 0 < ρ)
    (hext : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ) :
    ((channelLaw (3 + p)).prod (normalVec (3 + p))).real
      {z | x ∉ extremeList (scaledChannel z.1) (scaledData ρ (observe ρ z.1 x z.2)) hρ (by omega)} ≤
        2 / Real.sqrt ρ ^ (3 + p + 1) := by
  have hb := lift_list_miss x hρ (fun A y => extremeList A y hρ (by omega))
    (fun A y => pinned_extreme_exact A y x (by omega) hρ hext)
  have hs := (signedNetEstimate (fun j => x (Fin.natAdd 3 j)) hn (by omega) hρ hext).trans
    (signedNetCost_bound hn (by omega) le_rfl (by omega) hρ hext)
  exact hb.trans ((add_le_add hs (extreme_noise_sharp hn hρ hext)).trans_eq (by ring))

end Original

end MimoAllSNR.Tail
