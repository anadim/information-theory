import MimoAllSNR.BitFirst.Overlap

/-! Joint empirical limits for the prescribed AMP histories. The tape
is independent across sites, not across iterations of the effective
field. The augmented noise coordinate is kept in the query covariance. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {L n s t : ℕ} {c : ℝ}

abbrev World (L n : ℕ) := Tape L (trainingRows n) (n + 1) × Channel (n + 1)
abbrev Path (L : ℕ) := Σ n, World L n
abbrev M (z : Path L) := trainingRows z.1
abbrev P (z : Path L) := z.1 + 1
abbrev N (z : Path L) := z.1
abbrev Row (L : ℕ) := Family (M (L := L))
abbrev Col (L : ℕ) := Family (P (L := L))
abbrev Rect (L : ℕ) := Matrices (M (L := L)) P
abbrev experiment (L n : ℕ) : Measure (World L n) :=
  (tapes L (trainingRows n) (n + 1)).prod (channelLaw (n + 1))
abbrev likely (L : ℕ) := inProbability (experiment L)

theorem dim (L : ℕ) : Tendsto N (likely L) atTop := by
  refine tendsto_atTop.2 fun k => inProbability_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simpa [N, hn] using hε.le

theorem positive (L : ℕ) : ∀ᶠ z in likely L, 0 < M z ∧ M z ≤ N z :=
  ((dim L).eventually rows_eventually).mono fun _ h => ⟨h.1, trainingRows_le _⟩

def rawX (t : ℕ) : Row L := fun z => (select z.2.1 t).1
def rawY (t : ℕ) : Col L := fun z => (select z.2.1 t).2
def X (c : ℝ) (t : ℕ) : Row L := √(energy c t) • rawX t
def Y (c : ℝ) (t : ℕ) : Col L := √(energy c t) • rawY t

def rowProbe (p : Vec L) : Row L := fun z i => projection p (row z.2.1 i)
def colProbe (p : Vec L) : Col L := fun z i => projection p (col z.2.1 i)
def residual (c : ℝ) (t : ℕ) : Row L := rowProbe (dir L c t)
def field (c : ℝ) (t : ℕ) : Col L := colProbe (dir L c t)
def V (c : ℝ) (t : ℕ) : Col L := fun z => query z.2.1 c t
def U (c : ℝ) (t : ℕ) : Col L := fun z => pivot z.2.1 c t
def ideal (c : ℝ) (t : ℕ) : Family (N (L := L)) :=
  fun z i => value c t (col z.2.1 i.succ)

theorem X_eq (c : ℝ) (ht : t < L) : X c t = rowProbe (fresh L c t) := by
  funext z i
  simp [rowProbe, fresh_proj ht, row, X, rawX, select, ht]

theorem Y_eq (c : ℝ) (ht : t < L) : Y c t = colProbe (fresh L c t) := by
  funext z i
  simp [colProbe, fresh_proj ht, col, Y, rawY, select, ht]

theorem delta_row (c : ℝ) (ht : t < L) : diff c (residual (L := L) c) t = X c t := by
  rw [X_eq c ht]
  cases t with
  | zero => rfl
  | succ t =>
    funext z i
    simp only [diff, residual, rowProbe, dir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [proj_comm (_ + _), proj_add, proj_smul, proj_comm _ (dir _ _ _),
      add_sub_cancel_right, proj_comm]

theorem delta_col (c : ℝ) (ht : t < L) : diff c (field (L := L) c) t = Y c t := by
  rw [Y_eq c ht]
  cases t with
  | zero => rfl
  | succ t =>
    funext z i
    simp only [diff, field, colProbe, dir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [proj_comm (_ + _), proj_add, proj_smul, proj_comm _ (dir _ _ _),
      add_sub_cancel_right, proj_comm]

theorem delta_input (L : ℕ) (c : ℝ) (t : ℕ) : diff c (V (L := L) c) t = U c t := by
  cases t <;> rfl

theorem row_law (L n : ℕ) : MeasurePreserving (fun w => row w.1)
    (experiment L n) (gaussian (trainingRows n) L) := by
  have h : MeasurePreserving (fun w : Tape L (trainingRows n) (n + 1) => fun i => (w i).1)
      (tapes L (trainingRows n) (n + 1)) (gaussian L (trainingRows n)) :=
    measurePreserving_pi _ _ (f := fun _ => Prod.fst) fun _ => measurePreserving_fst
  exact (tr_law _ _).comp (h.comp measurePreserving_fst)

theorem col_law (L n : ℕ) : MeasurePreserving (fun w => col w.1)
    (experiment L n) (gaussian (n + 1) L) := by
  have h : MeasurePreserving (fun w : Tape L (trainingRows n) (n + 1) => fun i => (w i).2)
      (tapes L (trainingRows n) (n + 1)) (gaussian L (n + 1)) :=
    measurePreserving_pi _ _ (f := fun _ => Prod.snd) fun _ => measurePreserving_snd
  exact (tr_law _ _).comp (h.comp measurePreserving_fst)

theorem tail_law (L n : ℕ) : MeasurePreserving (fun w i => col w.1 i.succ)
    (experiment L n) (gaussian n L) :=
  measurePreserving_snd.comp ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => normalVec L) 0).comp (col_law L n))

theorem tail_mean {f : Vec L → ℝ} (hm : Measurable f) (hf : MemLp f 2 (normalVec L)) :
    Tendsto (fun z : Path L => (∑ i : Fin (N z), f (col z.2.1 i.succ)) / M z)
      (likely L) (𝓝 (∫ x, f x ∂normalVec L)) := by
  have h := (pi_mean (r := id) (ν := experiment L)
    (X := fun _ w i => col w.1 i.succ) tendsto_id (tail_law L) hm hf).mul
      (inverse_ratio_limit.comp (dim L))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [(dim L).eventually (eventually_gt_atTop 0)] with z hz
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hz.ne')

theorem row_cov (p q : Vec L) : Overlap (likely L) M (rowProbe p) (rowProbe q) (projection p q) := by
  have h := pi_mean (ν := experiment L) (X := fun _ w => row w.1)
    rows_limit (row_law L) (by fun_prop) (lp_mul (lp_proj p) (lp_proj q))
  rw [proj_cov] at h
  exact h

theorem col_cov (p q : Vec L) : Overlap (likely L) M (colProbe p) (colProbe q) (projection p q) := by
  have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / trainingRows n) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero, Function.comp_def] using
      inverse_ratio_limit.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp rows_limit))
  have h := (pi_mean (ν := experiment L) (r := fun n => n + 1) (X := fun _ w => col w.1)
    (tendsto_add_atTop_nat 1) (col_law L) (by fun_prop) (lp_mul (lp_proj p) (lp_proj q))).mul
      (hr.comp (dim L))
  rw [proj_cov, mul_one] at h
  exact h.congr fun z => div_mul_div_cancel₀ (by positivity : (((N z + 1 : ℕ) : ℝ)) ≠ 0)

theorem head_limit (p : Vec L) :
    Tendsto (fun z : Path L => colProbe p z 0 / √(M z)) (likely L) (𝓝 0) := by
  have h := tail_mean (by fun_prop) (lp_mul (lp_proj p) (lp_proj p))
  rw [proj_cov] at h
  have h₁ := (Tendsto.sub (col_cov p p) h).sqrt
  rw [sub_self, sqrt_zero] at h₁
  rw [tendsto_iff_dist_tendsto_zero]
  refine h₁.congr fun z => ?_
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  change √((∑ i : Fin (P z), colProbe p z i * colProbe p z i) / M z -
    (∑ i : Fin (N z), colProbe p z i.succ * colProbe p z i.succ) / M z) = _
  rw [← sub_div, Fin.sum_univ_succ, add_sub_cancel_right, ← sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem col_input (p : Vec L) (c : ℝ) (t : ℕ) :
    Overlap (likely L) M (colProbe p) (V c t)
      (∫ x, projection p x * error c t x ∂normalVec L) := by
  have h := ((head_limit p).mul_const (√c)⁻¹).add
    (tail_mean (by fun_prop) (lp_mul (lp_proj p) (lp_error c t)))
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [positive L] with z hz
  have hm : (0 : ℝ) < M z := Nat.cast_pos.mpr hz.1
  rw [dot, projection, Fin.sum_univ_succ, add_div]
  congr 1
  change colProbe p z 0 / √(M z) * (√c)⁻¹ =
    colProbe p z 0 * (√(M z) * (√c)⁻¹) / M z
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hm.ne']
  linear_combination -colProbe p z 0 * (√c)⁻¹ * Real.sq_sqrt hm.le

theorem input_cov (hc : 0 < c) (hs : s ≤ t) (ht : t ≤ L) :
    Overlap (likely L) M (V c s) (V c t) (Scalar.variance c t) := by
  have h := (tail_mean (L := L) (by fun_prop)
    (lp_mul (lp_error c s) (lp_error c t))).const_add c⁻¹
  rw [error_cov hc hs ht, add_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [positive L] with z hz
  have hm : (0 : ℝ) < M z := Nat.cast_pos.mpr hz.1
  rw [dot, projection, Fin.sum_univ_succ, add_div]
  congr 1
  change c⁻¹ = (√(M z) * (√c)⁻¹) * (√(M z) * (√c)⁻¹) / M z
  rw [← sq, mul_pow, Real.sq_sqrt hm.le, inv_pow, Real.sq_sqrt hc.le,
    mul_div_cancel_left₀ _ hm.ne']

theorem residual_cov (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    Overlap (likely L) M (residual c s) (residual c t) (Scalar.variance c t) :=
  dir_cov hc hs ht ▸ row_cov (dir L c s) (dir L c t)

theorem mixed_cov (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    Overlap (likely L) M (field c s) (V c (t + 1)) (-onsager c t * Scalar.variance c t) := by
  have h := col_input (dir L c s) c (t + 1)
  rw [error_mixed hc ht, dir_cov hc hs ht] at h
  exact h

theorem Y_input (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    Overlap (likely L) M (Y c t) (V c s) 0 := by
  rw [Y_eq c ht]
  exact error_fresh hc hs ht ▸ col_input (fresh L c t) c s

theorem X_energy (hc : 0 < c) (ht : t < L) :
    Overlap (likely L) M (X c t) (X c t) (energy c t) := by
  rw [X_eq c ht]
  exact fresh_energy hc ht ▸ row_cov (fresh L c t) (fresh L c t)

theorem Y_energy (hc : 0 < c) (ht : t < L) :
    Overlap (likely L) M (Y c t) (Y c t) (energy c t) := by
  rw [Y_eq c ht]
  exact fresh_energy hc ht ▸ col_cov (fresh L c t) (fresh L c t)

theorem input_orthogonal (hc : 0 < c) (hs : s < t) (ht : t < L) :
    Overlap (likely L) M (V c s) (U c t) 0 := by
  rw [← delta_input]
  cases t with
  | zero => omega
  | succ t =>
    have h := (input_cov hc (Nat.le_of_lt_succ hs) (show t ≤ L by omega)).scale (shrink c t)
    rw [shrink, div_mul_cancel₀ _ (Scalar.variance_pos hc _).ne'] at h
    exact (input_cov hc hs.le ht.le).sub_zero h

theorem U_energy (hc : 0 < c) (ht : t < L) :
    Overlap (likely L) M (U c t) (U c t) (energy c t) := by
  cases t with
  | zero => exact input_cov hc le_rfl (Nat.zero_le _)
  | succ t =>
    have h₁ := ((input_cov hc le_rfl ht.le).sub
      ((input_cov hc (Nat.le_succ t) ht.le).symm.scale (shrink c t))).symm
    have h₂ := (input_orthogonal hc (Nat.lt_succ_self t) ht).symm.scale (shrink c t)
    have he : energy c (t + 1) =
        Scalar.variance c (t + 1) - shrink c t * Scalar.variance c (t + 1) - shrink c t * 0 := by
      rw [energy]; ring
    rw [he]
    exact h₁.sub h₂

theorem U_orthogonal (hc : 0 < c) (hs : s < t) (ht : t < L) :
    Overlap (likely L) M (U c t) (U c s) 0 := by
  cases s with
  | zero => exact (input_orthogonal hc hs ht).symm
  | succ s =>
    have h := (input_orthogonal hc hs ht).symm.sub
      ((input_orthogonal hc (show s < t by omega) ht).symm.scale (shrink c s))
    rw [mul_zero, sub_zero] at h
    exact h

theorem X_orthogonal (c : ℝ) (hs : s < t) (ht : t < L) :
    Overlap (likely L) M (X c t) (X c s) 0 := by
  rw [X_eq c ht, X_eq c (hs.trans ht)]
  have he : projection (fresh L c t) (fresh L c s) = 0 := by
    rw [fresh_proj ht]
    simp [fresh, axis, hs.ne']
  exact he ▸ row_cov (fresh L c t) (fresh L c s)

theorem Y_orthogonal (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    Overlap (likely L) M (Y c t) (U c s) 0 := by
  cases s with
  | zero => exact Y_input hc hs ht
  | succ s =>
    have h := (Y_input hc hs ht).sub ((Y_input hc (show s ≤ t by omega) ht).scale (shrink c s))
    rw [mul_zero, sub_zero] at h
    exact h

theorem rawX_bdd (hc : 0 < c) (ht : t < L) : Bdd (likely L) M (rawX t) := by
  have h := (X_energy hc ht).bdd.scale (√(energy c t))⁻¹
  rwa [X, inv_smul_smul₀ (sqrt_pos.mpr (energy_pos hc _)).ne'] at h

theorem rawY_bdd (hc : 0 < c) (ht : t < L) : Bdd (likely L) M (rawY t) := by
  have h := (Y_energy hc ht).bdd.scale (√(energy c t))⁻¹
  rwa [Y, inv_smul_smul₀ (sqrt_pos.mpr (energy_pos hc _)).ne'] at h

theorem ideal_test (hc : 0 < c) (ht : t < L) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 4) :
    let u := (Scalar.variance c t)⁻¹
    Tendsto (fun z => avg f (ideal c (t + 1) z)) (likely L)
      (𝓝 (∫ w, f (tanh (u + √u * w)) ∂gaussianReal 0 1)) := by
  have hm : Measurable (fun x : Vec L => f (value c (t + 1) x)) :=
    hf.comp (measurable_value _ _)
  have hi : MemLp (fun x : Vec L => f (value c (t + 1) x)) 2 (normalVec L) := by
    refine MemLp.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hb _ (value_bound _ _ _)
  have h := pi_mean (r := id) (ν := experiment L) (X := fun _ w i => col w.1 i.succ)
    tendsto_id (tail_law L) hm hi
  simp only [value, soft_integral (Scalar.variance_pos hc t) (dir_energy hc ht) hf] at h
  exact h

end MimoAllSNR.AllSNR.AMP.Innovation
