import MimoAllSNR.GaussianTails.Net.Triangle

/-! Residual axes. Deflate the positive part in the direction witnessing
closeness to a spike. The residual kills that direction, so its operator
bound on the orthogonal complement is already a global bound. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (euclid frobenius_sq)
open Tail.Shifted (form psd_factor)
open Scale (spike)

variable {m : ℕ} {P N R : Sq m} {s : Col m} {a c D t : ℝ}

def load (s : Col m) (P : Sq m) := ∑ i, s i ^ 2 * P i i

structure Shape (s : Col m) (a c : ℝ) (P : Sq m) : Prop where
  psd : P.PosSemidef
  trace : P.trace ≤ a ^ 2
  energy : load s P ≤ c ^ 2

theorem Shape.factor (h : Shape s a c P) (ha : 0 ≤ a) :
    ∃ X : Sq m, P = X * Xᵀ ∧ ‖X‖ ≤ a ∧ weighted s X ≤ c ^ 2 := by
  obtain ⟨X, he⟩ := psd_factor h.psd
  refine ⟨X, he, le_of_sq_le_sq (le_trans (le_of_eq ?_) h.trace) ha, le_trans (le_of_eq ?_) h.energy⟩
  · rw [he, trace_mul_comm, Tail.frobenius_sq_trace]
  rw [he]
  simp only [load, weighted, mul_apply, transpose_apply, Finset.mul_sum, mul_pow, ← sq]

theorem weighted_sub (s : Col m) (P N : Sq m) :
    weighted s (P - N) ≤ 2 * weighted s P + 2 * weighted s N := by
  simp only [weighted, Finset.mul_sum, ← sum_add_distrib, Matrix.sub_apply, mul_sub]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (s i * P i j + s i * N i j)]

theorem dot_self (v : Col m) : v ⬝ᵥ v = ‖euclid v‖ ^ 2 := by
  rw [vec_sq]
  simp only [dotProduct, sq]

theorem sym_dot (hP : P.IsHermitian) (x y : Col m) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  simpa only [(isHermitian_iff_isSymm.mp hP).eq] using dotProduct_transpose_mulVec P x y

private theorem positive (hP : P.PosSemidef) (x : Col m) : 0 ≤ x ⬝ᵥ P *ᵥ x := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x

private theorem psd_cs (hP : P.PosSemidef) (x y : Col m) :
    (x ⬝ᵥ P *ᵥ y) ^ 2 ≤ (x ⬝ᵥ P *ᵥ x) * (y ⬝ᵥ P *ᵥ y) := by
  obtain ⟨X, rfl⟩ := psd_factor hP
  simp only [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dot_self]
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (dot_bound _ _) 2

private theorem row_bound (hP : P.PosSemidef)
    (hop : ∀ x : Col m, x ⬝ᵥ P *ᵥ x ≤ D * (x ⬝ᵥ x)) (i : Fin m) :
    ∑ j, P i j ^ 2 ≤ D * P i i := by
  let x := P.row i
  have he : x ⬝ᵥ x = ∑ j, P i j ^ 2 := by simp only [x, row_apply, dotProduct, sq]
  have h := (psd_cs hP (Pi.single i 1) x).trans
    (mul_le_mul_of_nonneg_left (hop x) (positive hP _))
  rw [dotProduct_mulVec, single_one_vecMul, mulVec_single_one, single_dotProduct, one_mul,
    col_apply] at h
  change (x ⬝ᵥ x) ^ 2 ≤ _ at h
  rw [he] at h
  have hn := hP.diag_nonneg (i := i)
  have ht : 0 ≤ D := by
    have hi := (positive hP (Pi.single i 1)).trans (hop (Pi.single i 1))
    simpa [single_dotProduct] using hi
  rcases (sum_nonneg (s := univ) (fun j _ => sq_nonneg (P i j))).eq_or_lt with hz | hz
  · exact hz.symm.trans_le (mul_nonneg ht hn)
  apply le_of_mul_le_mul_right _ hz
  linarith only [h]

private theorem weighted_bound (hP : P.PosSemidef) (hd : 0 ≤ D) (he : load s P ≤ c ^ 2)
    (hop : ∀ x : Col m, x ⬝ᵥ P *ᵥ x ≤ D * (x ⬝ᵥ x)) :
    weighted s P ≤ D * c ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hd)
  unfold weighted load
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_pow, ← Finset.mul_sum, mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (row_bound hP hop i) (sq_nonneg _)

theorem Shape.square (h : Shape s a c P) : weighted s P ≤ (a * c) ^ 2 := by
  rw [mul_pow]
  refine weighted_bound h.psd (sq_nonneg _) h.energy fun x => ?_
  rw [dot_self]
  have hb := form_bound P (euclid x)
  exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right
    ((Tail.psd_energy_bound (0 : Sq m) h.psd).1.trans h.trace) (sq_nonneg _)))

theorem outer_form (x v : Col m) : x ⬝ᵥ vecMulVec v v *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm v, sq]
  rfl

private theorem deflate (hP : P.PosSemidef) (v : Col m) :
    ∃ z : Col m, (P - vecMulVec z z).PosSemidef ∧ (P - vecMulVec z z) *ᵥ v = 0 := by
  rcases (positive hP v).eq_or_lt with hz | hv
  · refine ⟨0, by simpa using hP, ?_⟩
    have h := psd_cs hP (P *ᵥ v) v
    rw [← hz, mul_zero] at h
    have h₀ := dotProduct_self_eq_zero.mp (sq_eq_zero_iff.mp ((sq_nonneg _).antisymm' h))
    simpa using h₀
  let z := (√(v ⬝ᵥ P *ᵥ v))⁻¹ • (P *ᵥ v)
  have he (x : Col m) : x ⬝ᵥ z = (x ⬝ᵥ P *ᵥ v) / √(v ⬝ᵥ P *ᵥ v) := by
    rw [show z = _ from rfl, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  refine ⟨z, PosSemidef.of_dotProduct_mulVec_nonneg
    (hP.isHermitian.sub (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial,
      transpose_vecMulVec])) ?_, ?_⟩
  · intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub, outer_form, he, div_pow, Real.sq_sqrt hv.le,
      sub_nonneg, div_le_iff₀ hv]
    exact psd_cs hP x v
  have hv₁ : z ⬝ᵥ v = √(v ⬝ᵥ P *ᵥ v) := by
    rw [dotProduct_comm, he, div_eq_iff (by positivity), Real.mul_self_sqrt hv.le]
  rw [sub_mulVec, vecMulVec_mulVec, hv₁, sub_eq_zero]
  funext i
  change _ = ((√(v ⬝ᵥ P *ᵥ v))⁻¹ * (P *ᵥ v) i) * √(v ⬝ᵥ P *ᵥ v)
  field_simp

private theorem remove_axis (v x : Col m) :
    ∃ y : Col m, y ⬝ᵥ v = 0 ∧ y ⬝ᵥ y ≤ x ⬝ᵥ x ∧
      ∀ R : Sq m, R.IsHermitian → R *ᵥ v = 0 → x ⬝ᵥ R *ᵥ x = y ⬝ᵥ R *ᵥ y := by
  by_cases hv : v = 0
  · exact ⟨x, by simp [hv], le_rfl, fun _ _ _ => rfl⟩
  let d := (x ⬝ᵥ v) / (v ⬝ᵥ v)
  have hd : d * (v ⬝ᵥ v) = x ⬝ᵥ v := div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hv)
  refine ⟨x - d • v, by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hd, sub_self], ?_, ?_⟩
  · simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm v x]
    have h := mul_nonneg (sq_nonneg d) (show 0 ≤ v ⬝ᵥ v by rw [dot_self]; positivity)
    linarith only [h, congrArg (d * ·) hd]
  intro R hR he
  rw [mulVec_sub, mulVec_smul, he, smul_zero, sub_zero, sub_dotProduct, smul_dotProduct,
    sym_dot hR v, he, dotProduct_zero, smul_zero, sub_zero]

/-- Deflating does not spend a second singular penalty on the first
coordinate; the caller will retain only the tail of `z`. -/
theorem residual (hP : Shape s a c P) (hN : Shape s a c N)
    (ha : 0 ≤ a) (hshift : ∀ v : Vec m, form N v ≤ t * ‖v‖ ^ 2)
    (hclose : ∃ b v, ‖P - N - spike b v‖ + t ≤ D ^ 2) :
    ∃ z : Col m, ‖euclid z‖ ≤ a ∧ (∀ i, (s i * z i) ^ 2 ≤ c ^ 2) ∧
      weighted s (P - vecMulVec z z - N) ≤ (2 * D * c) ^ 2 := by
  obtain ⟨b, v, hb⟩ := hclose
  obtain ⟨z, hR, he⟩ := deflate hP.psd v
  let R := P - vecMulVec z z
  have hz (i : Fin m) : z i ^ 2 ≤ P i i := by
    simpa only [Matrix.sub_apply, vecMulVec_apply, sub_nonneg, sq] using hR.diag_nonneg (i := i)
  have ht : ‖euclid z‖ ≤ a := by
    apply le_of_sq_le_sq _ ha
    rw [vec_sq]
    exact (sum_le_sum fun i _ => hz i).trans hP.trace
  have hw (i) : (s i * z i) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (hz i) (sq_nonneg _)).trans
      ((single_le_sum (f := fun j => s j ^ 2 * P j j)
        (fun _ _ => mul_nonneg (sq_nonneg _) hP.psd.diag_nonneg) (mem_univ i)).trans hP.energy)
  refine ⟨z, ht, hw, ?_⟩
  have hr : load s R ≤ c ^ 2 := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg (s i))) hP.energy
    unfold R
    rw [Matrix.sub_apply, vecMulVec_apply]
    exact sub_le_self _ (mul_self_nonneg _)
  have hop (x : Col m) : x ⬝ᵥ R *ᵥ x ≤ D ^ 2 * (x ⬝ᵥ x) := by
    obtain ⟨y, hy, hxy, h⟩ := remove_axis v x
    rw [h R hR.isHermitian he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hxy (sq_nonneg _))
    have h₁ := (le_abs_self _).trans (form_bound (P - N - spike b v) (euclid y))
    have h₂ := hshift (euclid y)
    change y ⬝ᵥ (P - N - spike b v) *ᵥ y ≤ _ at h₁
    change y ⬝ᵥ N *ᵥ y ≤ _ at h₂
    rw [sub_mulVec, dotProduct_sub, sub_mulVec, dotProduct_sub, spike, smul_mulVec,
      dotProduct_smul, smul_eq_mul, outer_form, hy] at h₁
    unfold R
    rw [sub_mulVec, dotProduct_sub, outer_form, dot_self]
    unfold spike at hb
    linarith only [h₁, h₂, sq_nonneg (y ⬝ᵥ z), mul_le_mul_of_nonneg_right hb
      (sq_nonneg ‖euclid y‖)]
  have hn (x : Col m) : x ⬝ᵥ N *ᵥ x ≤ D ^ 2 * (x ⬝ᵥ x) := by
    rw [dot_self]
    exact (hshift (euclid x)).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hb) (sq_nonneg _))
  refine (weighted_sub s R N).trans ?_
  linarith only [weighted_bound hR (sq_nonneg _) hr hop,
    weighted_bound hN.psd (sq_nonneg _) hN.energy hn]

end MimoAllSNR.GaussianTails.RowCover.Net
