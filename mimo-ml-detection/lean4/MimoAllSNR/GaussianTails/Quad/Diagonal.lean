import MimoAllSNR.GaussianTails.Quad.Direction

/-! Transfer the signed test to independent Gaussian coordinates. Removing
any eigencomponent subtracts an actual signed spike in the original basis,
preserving both the residual trace and its Frobenius norm. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.RowCover.Quad

open Scale (spike)
open Tail (Mat euclid euclid_sq euclid_law)
open Tail.Shifted (form)

variable {m : ℕ} {M : Mat m m} {a : X m}

private theorem norm_eigen (M : Mat m m) (E : OrthonormalBasis (Fin m) ℝ (Vec m))
    (he : ∀ j, M *ᵥ (E j).ofLp = a j • (E j).ofLp) :
    ‖M‖ ^ 2 = sqNorm a := by
  have hrow (k : Fin m) : ∑ j, M k j ^ 2 = ∑ j, (M *ᵥ (E j).ofLp) k ^ 2 := by
    rw [← euclid_sq (M k), ← real_inner_self_eq_norm_sq, ← E.sum_inner_mul_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (E j), EuclideanSpace.inner_eq_star_dotProduct, star_trivial, sq]
    rfl
  rw [Tail.frobenius_sq, sum_comm]
  simp_rw [hrow]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [he, ← euclid_sq]
  change ‖a j • E j‖ ^ 2 = a j ^ 2
  rw [norm_smul, E.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]

private theorem basis_dot (E : OrthonormalBasis (Fin m) ℝ (Vec m)) (i j : Fin m) :
    (E i).ofLp ⬝ᵥ (E j).ofLp = if j = i then 1 else 0 := by
  rw [← star_trivial (E j).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
  split
  next h => rw [h, real_inner_self_eq_norm_sq, E.norm_eq_one, one_pow]
  next h => exact E.orthonormal.inner_eq_zero h

theorem spike_residual (hM : M.IsHermitian) (i : Fin m) :
    let E := hM.eigenvectorBasis
    let a := hM.eigenvalues
    let R := M - spike (a i) (E i).ofLp
    ‖R‖ ^ 2 = ∑ j ∈ rest i, a j ^ 2 ∧ R.trace = ∑ j ∈ rest i, a j := by
  intro E a R
  have he (j) : R *ᵥ (E j).ofLp = cut i a j • (E j).ofLp := by
    rw [show R = _ from rfl, sub_mulVec, hM.mulVec_eigenvectorBasis, spike, smul_mulVec,
      vecMulVec_mulVec, basis_dot]
    by_cases hj : j = i
    · subst j
      simp [a, E]
    simp [hj, cut_other hj, a, E]
  refine ⟨(norm_eigen R E he).trans (cut_sq i a), ?_⟩
  rw [show R = _ from rfl, trace_sub, spike, trace_smul, smul_eq_mul, trace_vecMulVec,
    basis_dot, ite_eq_left rfl, mul_one, hM.trace_eq_sum_eigenvalues]
  change ∑ j, a j - a i = _
  rw [split _ i, add_sub_cancel_left]

theorem eigen_norm (hM : M.IsHermitian) : ‖M‖ ^ 2 = sqNorm hM.eigenvalues :=
  norm_eigen M hM.eigenvectorBasis hM.mulVec_eigenvectorBasis

theorem eigen_form (hM : M.IsHermitian) (j : Fin m) :
    form M (hM.eigenvectorBasis j) = hM.eigenvalues j := by
  rw [form, hM.mulVec_eigenvectorBasis, dotProduct_smul, basis_dot, ite_eq_left rfl, smul_eq_mul,
    mul_one]

theorem coordinate_norm (E : OrthonormalBasis (Fin m) ℝ (Vec m)) (b : Vec m) :
    sqNorm (E.repr b).ofLp = ‖b‖ ^ 2 := by
  rw [← E.repr.norm_map b, EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem diagonal_test (hM : M.IsHermitian) (b x : Vec m) :
    let E := hM.eigenvectorBasis
    test b M x = poly hM.eigenvalues (E.repr b).ofLp (E.repr x).ofLp := by
  intro E
  have he (j) : M.toEuclideanLin (E j) = hM.eigenvalues j • E j := by
    exact congrArg euclid (hM.mulVec_eigenvectorBasis j)
  have hf : form M x = ⟪M.toEuclideanLin x, x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [test, hf, ← E.sum_inner_mul_inner, ← E.sum_inner_mul_inner b x, ← sum_sub_distrib, poly]
  refine sum_congr rfl fun j _ => ?_
  rw [(isSymmetric_toEuclideanLin_iff.mpr hM) x (E j), he, real_inner_smul_right,
    real_inner_comm (E j) x, real_inner_comm (E j) b, term, E.repr_apply_apply, E.repr_apply_apply]
  ring

theorem diagonal_interval (hM : M.IsHermitian) (b : Vec m) (w : ℝ) :
    interval b M w = prob hM.eigenvalues (hM.eigenvectorBasis.repr b).ofLp 0 w := by
  let E := hM.eigenvectorBasis
  have hl : MeasurePreserving E.repr.symm (stdGaussian (Vec m)) (stdGaussian (Vec m)) :=
    ⟨E.repr.symm.continuous.measurable, stdGaussian_map _⟩
  have hm : MeasurableSet {x | |test b M x| ≤ w} := by
    exact measurableSet_le (by unfold test form; fun_prop) measurable_const
  rw [interval, ← (hl.comp (euclid_law m)).measureReal_preimage hm.nullMeasurableSet, prob]
  congr 1
  ext x
  change |test b M (E.repr.symm (euclid x))| ≤ w ↔
    |poly hM.eigenvalues (E.repr b).ofLp x - 0| ≤ w
  rw [diagonal_test, sub_zero]
  dsimp only
  rw [E.repr.apply_symm_apply]
  rfl

end MimoAllSNR.GaussianTails.RowCover.Quad
