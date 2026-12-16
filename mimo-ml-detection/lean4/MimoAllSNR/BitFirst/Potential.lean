import MimoAllSNR.BitFirst.Scalar

/-! The scalar estimation potential of the square binary channel and its
perturbation by a scalar side observation. Only differences are used, so
the scalar information primitive can be anchored at SNR one. -/

noncomputable section

open MeasureTheory Real Set
open ProbabilityTheory (gaussianReal)
open scoped Topology

namespace MimoAllSNR.BitFirst.Potential

open Scalar

variable {c r e x y v : ℝ}

def binary (u : ℝ) := ∫ t in (1 : ℝ)..u, mmse t / 2

theorem binary_derivative (hx : 0 < x) : HasDerivAt binary (mmse x / 2) x := by
  have hc : ContinuousOn (fun t => mmse t / 2) (Ioi 0) :=
    fun _ ht => ((hasDerivAt_mmse ht).div_const 2).continuousAt.continuousWithinAt
  have h : uIcc 1 x ⊆ Ioi 0 := by
    intro t ht
    rcases mem_uIcc.mp ht with h | h
    · exact zero_lt_one.trans_le h.1
    exact hx.trans_le h.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono h).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) ((hasDerivAt_mmse hx).div_const 2).continuousAt

def update (c r e : ℝ) := mmse (r + (c⁻¹ + e)⁻¹)

def value (c r e : ℝ) :=
  (log (c⁻¹ + e) - log c⁻¹ - e / (c⁻¹ + e)) / 2 + binary (r + (c⁻¹ + e)⁻¹)

def optimum (c r : ℝ) := sInf (value c r '' Icc 0 1)

private theorem update_derivative (hc : 0 < c) (hr : 0 ≤ r) (he : 0 ≤ e) :
    HasDerivAt (update c r) ((c⁻¹ + e)⁻¹ ^ 2 * moment (r + (c⁻¹ + e)⁻¹) 4) e := by
  have h : 0 < c⁻¹ + e := by positivity
  have hu : 0 < r + (c⁻¹ + e)⁻¹ := by positivity
  have hd := ((hasDerivAt_id' e).const_add c⁻¹).inv h.ne'
  convert! (hasDerivAt_mmse hu).comp e (hd.const_add r) using 1
  rw [inv_pow]
  ring

/-- At `r = 0` this is the derivative in the fixed-parameter proof. -/
theorem value_derivative (hc : 0 < c) (hr : 0 ≤ r) (he : 0 ≤ e) :
    HasDerivAt (value c r) ((e - update c r e) / (2 * (c⁻¹ + e) ^ 2)) e := by
  have h : 0 < c⁻¹ + e := by positivity
  have hu : 0 < r + (c⁻¹ + e)⁻¹ := by positivity
  have hd := (hasDerivAt_id' e).const_add c⁻¹
  have h₁ := (((hd.log h.ne').sub_const (log c⁻¹)).sub
    ((hasDerivAt_id' e).div hd h.ne')).div_const 2
  have h₂ := (binary_derivative hu).comp e ((hd.inv h.ne').const_add r)
  convert! h₁.add h₂ using 1
  simp only [update]
  field_simp
  ring

theorem update_contraction (hc : 0 < c) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |update c r x - update c r y| ≤ 0.73 * |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := update c r) (f' := fun e => (c⁻¹ + e)⁻¹ ^ 2 * moment (r + (c⁻¹ + e)⁻¹) 4)
    (fun _ h => (update_derivative hc hr h).hasDerivWithinAt) ?_ hy hx
  intro e he
  have hv : 0 < (c⁻¹ + e)⁻¹ := inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hc) he)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (moment_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le (le_add_of_nonneg_left hr) 2)
    (moment_nonneg _ _)).trans (contraction_constant (add_pos_of_nonneg_of_pos hr hv)).le

theorem stationary (hc : 0 < c) (hr : 0 ≤ r) :
    ∃! e : ℝ, e ∈ Icc (0 : ℝ) 1 ∧ e = update c r e := by
  let f (e) := e - update c r e
  have hf : ContinuousOn f (Icc 0 1) :=
    fun _ he => (continuousAt_id.sub (update_derivative hc hr he.1).continuousAt).continuousWithinAt
  have h₀ : 0 ≤ update c r 0 := moment_nonneg _ _
  have h₁ : update c r 1 ≤ 1 := mmse_le_one _
  have hz : 0 ∈ Icc (f 0) (f 1) := ⟨sub_nonpos.mpr h₀, sub_nonneg.mpr h₁⟩
  obtain ⟨e, he, heq⟩ := intermediate_value_Icc zero_le_one hf hz
  have h := sub_eq_zero.mp heq
  refine ⟨e, ⟨he, h⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  have ha := update_contraction hc hr hx.1 he.1
  rw [← hx', ← h] at ha
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ha]))

private theorem slope_sign (hc : 0 < c) (hr : 0 ≤ r) (he : 0 ≤ e)
    (heq : e = update c r e) (hx : 0 ≤ x) :
    (x < e → deriv (value c r) x < 0) ∧ (e < x → 0 < deriv (value c r) x) := by
  have h := update_contraction hc hr hx he
  rw [← heq] at h
  rw [(value_derivative hc hr hx).deriv]
  constructor
  · intro hl
    rw [abs_of_neg (sub_neg.mpr hl)] at h
    exact div_neg_of_neg_of_pos (by linarith only [hl, abs_le.mp h]) (by positivity)
  intro hl
  rw [abs_of_pos (sub_pos.mpr hl)] at h
  exact div_pos (by linarith only [hl, abs_le.mp h]) (by positivity)

theorem strict_minimum (hc : 0 < c) (hr : 0 ≤ r) (he : 0 ≤ e)
    (heq : e = update c r e) (hx : 0 ≤ x) (hne : x ≠ e) :
    value c r e < value c r x := by
  have hcont : ContinuousOn (value c r) (Ici 0) :=
    fun _ hy => (value_derivative hc hr hy).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hl | hl
  · have h : StrictAntiOn (value c r) (Icc 0 e) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono Icc_subset_Ici_self) ?_
      rw [interior_Icc]
      exact fun y hy => (slope_sign hc hr he heq hy.1.le).1 hy.2
    exact h ⟨hx, hl.le⟩ ⟨he, le_rfl⟩ hl
  have h : StrictMonoOn (value c r) (Ici e) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici e) (hcont.mono (Ici_subset_Ici.mpr he)) ?_
    rw [interior_Ici]
    exact fun y hy => (slope_sign hc hr he heq (he.trans (le_of_lt hy))).2 hy
  exact h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hl.le) hl

theorem optimum_eq (hc : 0 < c) (hr : 0 ≤ r) (he : e ∈ Icc (0 : ℝ) 1)
    (heq : e = update c r e) : optimum c r = value c r e := by
  refine IsLeast.csInf_eq ⟨mem_image_of_mem _ he, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_ne x e with rfl | h
  · exact le_rfl
  exact (strict_minimum hc hr he.1 heq hx.1 h).le

private theorem mmse_lipschitz (hx : 0 < x) (hy : 0 < y) :
    |mmse x - mmse y| ≤ |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine le_trans (b := (1 : ℝ) * ‖x - y‖)
    ((convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := mmse) (f' := fun u => -moment u 4)
    (fun _ h => (hasDerivAt_mmse h).hasDerivWithinAt) ?_ hy hx) (one_mul _).le
  intro u _
  rw [norm_neg]
  simpa only [moment, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => sech (u + √u * z) ^ 4) (C := 1) (ae_of_all _ fun z => by
        rw [norm_pow, Real.norm_of_nonneg (sech_pos _).le]
        exact pow_le_one₀ (sech_pos _).le (sech_le_one _))

private theorem perturbation (hc : 0 < c) (hr : 0 ≤ r) (he : 0 ≤ e) :
    |update c r e - update c 0 e| ≤ r := by
  have hv : 0 < (c⁻¹ + e)⁻¹ := by positivity
  simpa only [update, zero_add, add_sub_cancel_right, abs_of_nonneg hr] using
    mmse_lipschitz (add_pos_of_nonneg_of_pos hr hv) hv

/-- Uniform secant lower bound: the `O(r)` loss in slope is independent
of the design dimension and of the original positive SNR. -/
theorem secant (hc : 0 < c) (hr : 0 < r) (he : v = c⁻¹ + mmse v⁻¹) :
    r / 2 * (mmse v⁻¹ - 4 * r) ≤ optimum c r - optimum c 0 := by
  let x := mmse v⁻¹
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨moment_nonneg _ _, mmse_le_one _⟩
  have hx' : x = update c 0 x := by rw [update, zero_add, ← show v = c⁻¹ + x from he]
  obtain ⟨e, ⟨he₁, he₂⟩, _⟩ := stationary hc hr.le
  have hdist : |e - x| ≤ 4 * r := by
    have h := abs_sub_le (update c r e) (update c r x) (update c 0 x)
    have h₁ := h.trans (add_le_add (update_contraction hc hr.le he₁.1 hx.1)
      (perturbation hc hr.le hx.1))
    rw [← he₂, ← hx'] at h₁
    linarith only [h₁, hr]
  have hmin : value c 0 x ≤ value c 0 e := by
    rcases eq_or_ne e x with rfl | h
    · exact le_rfl
    exact (strict_minimum hc le_rfl hx.1 hx' he₁.1 h).le
  rw [optimum_eq hc hr.le he₁ he₂, optimum_eq hc le_rfl hx hx']
  refine le_trans ?_ (sub_le_sub_left hmin (value c r e))
  have hpos : 0 < (c⁻¹ + e)⁻¹ :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hc) he₁.1)
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun t => value c t e) (update c s e / 2) s :=
    ((binary_derivative (add_pos_of_nonneg_of_pos hs hpos)).comp s
      ((hasDerivAt_id' s).add_const (c⁻¹ + e)⁻¹)).const_add _ |>.congr_deriv (mul_one _)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => value c t e)
    (fun t => update c t e / 2) hr (fun _ h => (hd _ h.1).continuousAt.continuousWithinAt)
    (fun _ h => hd _ h.1.le)
  rw [sub_zero, eq_div_iff hr.ne'] at hslope
  have h := (abs_sub_le (update c s e) (update c s x) (update c 0 x)).trans
    (add_le_add (update_contraction hc hs.1.le he₁.1 hx.1) (perturbation hc hs.1.le hx.1))
  rw [← hx'] at h
  have hlow : x - 4 * r ≤ update c s e := by linarith only [abs_le.mp h, hdist, hs.2, hr]
  exact (mul_le_mul_of_nonneg_left hlow (half_pos hr).le).trans_eq
    (by rw [← hslope]; ring)

end MimoAllSNR.BitFirst.Potential
