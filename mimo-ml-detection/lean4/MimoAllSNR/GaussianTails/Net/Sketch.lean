import MimoAllSNR.GaussianTails.Net.Accuracy

/-! A finite fourth-moment sketch. Independent symmetric signs in place
of normals give the same upper bound for a bilinear error and a uniform
bound on every realized factor. This is not part of the detector. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (euclid)

variable {p m l : ℕ} {G : Fin p → Vec m}

abbrev Signs (m : ℕ) := Fin m → Bool

private def signs (m : ℕ) : Law (Signs m) :=
  Law.independent fun _ => ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

def spin (z : Signs m) : Col m := fun i => if z i then 1 else -1

private theorem split (f : Signs (m + 1) → ℝ) :
    (signs (m + 1)).avg f =
      (signs m).avg (fun z => (f (Fin.cons true z) + f (Fin.cons false z)) / 2) := by
  rw [Law.avg, ← Equiv.sum_comp (Fin.consEquiv (fun _ => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib, Law.avg]
  refine sum_congr rfl fun i _ => ?_
  simp only [signs, Law.independent, Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk]
  ring

private def deficit (v w : Col m) (z : Signs m) :=
  v ⬝ᵥ w - (v ⬝ᵥ spin z) * (w ⬝ᵥ spin z)

private def cross (v w : Col (m + 1)) (z : Signs m) :=
  v 0 * (Fin.tail w ⬝ᵥ spin z) + w 0 * (Fin.tail v ⬝ᵥ spin z)

private theorem decompose (v w : Col (m + 1)) (z : Signs m) :
    deficit v w (Fin.cons true z) = deficit (Fin.tail v) (Fin.tail w) z - cross v w z ∧
    deficit v w (Fin.cons false z) = deficit (Fin.tail v) (Fin.tail w) z + cross v w z := by
  simp only [deficit, cross, dotProduct, Fin.sum_univ_succ, spin, Fin.cons_zero, Fin.cons_succ,
    Fin.tail_def, ↓reduceIte, Bool.false_eq_true]
  constructor <;> ring

private theorem centered (v w : Col m) : (signs m).avg (deficit v w) = 0 := by
  induction m with
  | zero =>
    simp [Law.avg, deficit, dotProduct]
  | succ m ih =>
    rw [split, ← ih (Fin.tail v) (Fin.tail w)]
    congr 1
    funext z
    rw [(decompose v w z).1, (decompose v w z).2]
    ring

private theorem proj_sq (v : Col m) :
    (signs m).avg (fun z => (v ⬝ᵥ spin z) ^ 2) = ‖euclid v‖ ^ 2 := by
  have h := centered v v
  unfold deficit at h
  rw [Law.sub, Law.const] at h
  rw [vec_sq]
  simpa only [dotProduct, sq] using (sub_eq_zero.mp h).symm

private theorem variance (v w : Col m) :
    (signs m).avg (fun z => deficit v w z ^ 2) ≤ 2 * (‖euclid v‖ ^ 2 * ‖euclid w‖ ^ 2) := by
  induction m with
  | zero => simp [Law.avg, deficit, dotProduct, vec_sq]
  | succ m ih =>
    rw [split]
    let v' := Fin.tail v
    let w' := Fin.tail w
    have hb (z : Signs m) :
        (deficit v w (Fin.cons true z) ^ 2 + deficit v w (Fin.cons false z) ^ 2) / 2 ≤
          deficit v' w' z ^ 2 + ((2 * v 0 ^ 2) * (w' ⬝ᵥ spin z) ^ 2 +
          (2 * w 0 ^ 2) * (v' ⬝ᵥ spin z) ^ 2) := by
      rw [(decompose v w z).1, (decompose v w z).2]
      unfold cross
      linarith only [sq_nonneg (v 0 * (w' ⬝ᵥ spin z) - w 0 * (v' ⬝ᵥ spin z))]
    have hsq (x : Col (m + 1)) : ‖euclid x‖ ^ 2 = x 0 ^ 2 + ‖euclid (Fin.tail x)‖ ^ 2 := by
      rw [vec_sq, vec_sq, Fin.sum_univ_succ]
      rfl
    refine ((signs m).mono hb).trans ?_
    rw [Law.add, Law.add, Law.mul, Law.mul, proj_sq, proj_sq, hsq v, hsq w]
    linarith only [ih v' w', sq_nonneg (v 0 * w 0)]

def sketch (X Y : Sq m) (z : Fin l → Signs m) : Sq m :=
  (l : ℝ)⁻¹ • ∑ i, vecMulVec (X *ᵥ spin (z i)) (Y *ᵥ spin (z i))

private theorem sketch_eq (hl : 0 < l) (X Y : Sq m) (x y : Col m) (z : Fin l → Signs m) :
    x ⬝ᵥ (X * Yᵀ - sketch X Y z) *ᵥ y =
      (l : ℝ)⁻¹ * ∑ i, deficit (x ᵥ* X) (y ᵥ* Y) (z i) := by
  have h (s : Signs m) : x ⬝ᵥ vecMulVec (X *ᵥ spin s) (Y *ᵥ spin s) *ᵥ y =
      ((x ᵥ* X) ⬝ᵥ spin s) * ((y ᵥ* Y) ⬝ᵥ spin s) := by
    rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm _ y, dotProduct_mulVec, dotProduct_mulVec]
    rfl
  rw [sketch, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose,
    smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]
  simp_rw [h, deficit, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, inv_mul_cancel_left₀ (by positivity : (l : ℝ) ≠ 0)]

theorem sketch_exists (hp : 0 < p) (hG : Bounded G) (hl : 0 < l) (X Y : Sq m) :
    ∃ z : Fin l → Signs m, expense G (X * Yᵀ - sketch X Y z) ≤ 6 * (‖X‖ * ‖Y‖) / √l := by
  let ν := fun _ : Fin l => signs m
  have hl₀ : 0 < (l : ℝ) := by positivity
  obtain ⟨z, hz⟩ := sample_exists (Law.independent ν) hp hG (fun z => X * Yᵀ - sketch X Y z)
    X Y (by positivity : 0 ≤ 2 / √l) (by
      intro x y
      let v := x ᵥ* X
      let w := y ᵥ* Y
      simp_rw [sketch_eq hl, mul_pow]
      rw [Law.mul, Law.variance_sum ν (fun _ => deficit v w) (fun _ => centered _ _)]
      unfold ν
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (variance v w)
        hl₀.le) (by positivity : 0 ≤ (l : ℝ)⁻¹ ^ 2)).trans ?_
      change _ ≤ (2 / √l) ^ 2 * (‖euclid v‖ ^ 2 * ‖euclid w‖ ^ 2)
      rw [div_pow, Real.sq_sqrt hl₀.le]
      field_simp
      nlinarith only [sq_nonneg (‖euclid v‖ * ‖euclid w‖)])
  exact ⟨z, hz.trans_eq (by ring)⟩

theorem spin_norm (z : Signs m) : ‖euclid (spin z)‖ = √m := by
  have h (i) : spin z i ^ 2 = 1 := by unfold spin; split <;> norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), vec_sq]
  simp [h]

end MimoAllSNR.GaussianTails.RowCover.Net
