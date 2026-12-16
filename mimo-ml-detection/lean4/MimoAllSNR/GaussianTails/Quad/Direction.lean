import MimoAllSNR.GaussianTails.Quad.Envelope

/-! Directional slicing in diagonal coordinates. Keep the density bound
as a parameter: it compensates for a small perpendicular linear term. -/

noncomputable section

open Finset MeasureTheory Matrix Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.RowCover.Quad

open Tail (euclid euclid_sq euclid_law)

variable {m : ℕ} {a b e : X m} {w d D h s : ℝ}

def slab (a b e : X m) (w d D : ℝ) :=
  band a b 0 w ∩ {x | d ≤ |2 * projection (a * e) x - projection b e| ∧
    pdf (projection e x) ≤ D}

theorem measurable_slab (a b e : X m) (w d D : ℝ) : MeasurableSet (slab a b e w d D) := by
  have h₁ : Measurable fun x => |2 * projection (a * e) x - projection b e| := by fun_prop
  have h₂ : Measurable fun x => pdf (projection e x) := by unfold pdf; fun_prop
  exact (measurable_band _ _ _ _).inter ((measurableSet_le measurable_const h₁).inter
    (measurableSet_le h₂ measurable_const))

theorem inner_projection (a x : X m) : ⟪euclid a, euclid x⟫ = projection a x := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

private theorem diag_test (a b x : X m) :
    test (euclid b) (diagonal a) (euclid x) = poly a b x := by
  rw [test, inner_projection, Tail.Shifted.form]
  change x ⬝ᵥ diagonal a *ᵥ x - projection b x = _
  simp only [dotProduct, mulVec_diagonal, projection, ← sum_sub_distrib, poly, term]
  exact sum_congr rfl fun j _ => by ring

private theorem diag_slope (a b e x : X m) :
    slope (euclid b) (diagonal a) (euclid e) (euclid x) =
      2 * projection (a * e) x - projection b e := by
  rw [slope, inner_projection]
  change e ⬝ᵥ diagonal a *ᵥ x + x ⬝ᵥ diagonal a *ᵥ e - _ = _
  simp only [dotProduct, mulVec_diagonal, projection, Pi.mul_apply, ← sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem slab_le (a b : X m) (he : sqNorm e = 1) (hw : 0 ≤ w) (hd : 0 < d) (hD : 0 ≤ D) :
    (normalVec m).real (slab a b e w d D) ≤ 8 * w / d * D := by
  have hn : ‖euclid e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, euclid_sq, one_pow]
    exact he
  let S := {x : Vec m | x.ofLp ∈ slab a b e w d D}
  have hm : MeasurableSet S := (measurable_slab _ _ _ _ _ _).preimage (by fun_prop)
  have ht : slab a b e w d D = euclid ⁻¹' S := rfl
  rw [ht, (euclid_law m).measureReal_preimage hm.nullMeasurableSet]
  refine good_slope (b := euclid b) (M := diagonal a) hn hd hw hD hm ?_ ?_ ?_
  · intro z hz
    rw [show z = euclid z.ofLp from rfl, inner_projection]
    exact hz.2.2
  · intro z hz
    rw [show z = euclid z.ofLp from rfl, diag_test]
    simpa only [sub_zero] using (show |poly a b z.ofLp - 0| ≤ w from hz.1)
  · intro z hz
    rw [show z = euclid z.ofLp from rfl, diag_slope]
    exact hz.2.1

theorem length_direction (b : X m) :
    ∃ (h : ℝ) (e : X m), 0 ≤ h ∧ sqNorm b = h ^ 2 ∧
      (∀ j, b j = h * e j) ∧ (∀ j, b j = 0 → e j = 0) ∧
      sqNorm e ≤ 1 ∧ (0 < h → sqNorm e = 1) ∧ projection b e = h := by
  by_cases hz : b = 0
  · subst b
    exact ⟨0, 0, by simp [sqNorm, projection]⟩
  let h := √(sqNorm b)
  let e := fun j => b j / h
  have hp : 0 < h := sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg b)
    (fun hh => hz ((sqNorm_eq_zero_iff b).mp hh.symm)))
  have hs : h ^ 2 = sqNorm b := Real.sq_sqrt (sqNorm_nonneg b)
  have hu : sqNorm e = 1 := by
    simp only [e, sqNorm, div_pow, ← sum_div]
    exact (div_eq_iff (pow_pos hp 2).ne').mpr (by rw [one_mul]; exact hs.symm)
  refine ⟨h, e, hp.le, hs.symm, fun j => (mul_div_cancel₀ (b j) hp.ne').symm,
    fun j hj => by simp [e, hj], hu.le, fun _ => hu, ?_⟩
  simp only [projection, e, ← mul_div_assoc, ← sq, ← sum_div]
  exact (div_eq_iff hp.ne').mpr (by rw [← sq]; exact hs.symm)

theorem weighted_length (a e : X m) (he : sqNorm e ≤ 1)
    (ha : ∀ j, e j ≠ 0 → |a j| ≤ s) : sqNorm (a * e) ≤ s ^ 2 := by
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg s) he)
  rw [sqNorm, sqNorm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Pi.mul_apply, mul_pow]
  by_cases hj : e j = 0
  · simp [hj]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha j hj) 2)
    (sq_nonneg _)

def cut (i : Fin m) (a : X m) := Function.update a i 0

@[simp] theorem cut_same (i : Fin m) (a : X m) : cut i a i = 0 := by simp [cut]

theorem cut_other {j i : Fin m} (h : j ≠ i) (a : X m) : cut i a j = a j :=
  Function.update_of_ne h _ _

theorem cut_sq (i : Fin m) (a : X m) : sqNorm (cut i a) = ∑ j ∈ rest i, a j ^ 2 := by
  rw [sqNorm, split _ i, cut_same, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact sum_congr rfl fun j hj => by rw [cut_other (mem_erase.mp hj).1]

theorem split_sq (i : Fin m) (b : X m) : sqNorm b = b i ^ 2 + sqNorm (cut i b) := by
  rw [cut_sq]
  exact split _ i

theorem projection_cut {i : Fin m} (b : X m) (he : e i = 0) :
    projection b e = projection (cut i b) e := by
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h, he]
  rw [cut_other h]

end MimoAllSNR.GaussianTails.RowCover.Quad
