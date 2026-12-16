import MimoAllSNR.BitFirst.Recursion

/-! Scalar covariance identities for the fixed-depth Gaussian recursion.
Under the all-plus law, weighting by the posterior error makes the shifted
density even. This gives both the nested error covariance and the mixed
moment responsible for the Onsager term. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {L s t : ℕ} {c a : ℝ}

theorem proj_self (p : Vec L) : projection p p = sqNorm p := by
  simp only [projection, sqNorm, sq]

theorem proj_comm (p q : Vec L) : projection p q = projection q p := dotProduct_comm p q

theorem proj_smul (p q : Vec L) (r : ℝ) :
    projection p (r • q) = r * projection p q := dotProduct_smul r p q

theorem proj_add (p q x : Vec L) :
    projection p (q + x) = projection p q + projection p x := dotProduct_add p q x

theorem proj_sub (p q x : Vec L) :
    projection p (q - x) = projection p q - projection p x := dotProduct_sub p q x

theorem strict_mmse : StrictAntiOn Scalar.mmse (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hu => (Scalar.hasDerivAt_mmse hu).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro u hu
  rw [(Scalar.hasDerivAt_mmse hu).deriv, neg_lt_zero, Scalar.moment]
  let f := fun z => Scalar.sech (u + √u * z) ^ 4
  have hi : Integrable f (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f Scalar.sech; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Scalar.sech_pos _).le _)]
    exact pow_le_one₀ (Scalar.sech_pos _).le (Scalar.sech_le_one _)
  have he : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun _ => (pow_pos (Scalar.sech_pos _) _).ne'
  rw [integral_pos_iff_support_of_nonneg (fun _ => (pow_pos (Scalar.sech_pos _) _).le) hi, he]
  simp

theorem variance_step (hc : 0 < c) (t : ℕ) :
    Scalar.variance c (t + 1) < Scalar.variance c t := by
  induction t with
  | zero =>
    rw [Scalar.variance_succ]
    have h := inv_pos.mpr (Scalar.variance_pos hc 0)
    exact add_lt_add_right ((strict_mmse (half_pos h) h (half_lt_self h)).trans_le
      (Scalar.mmse_le_one _)) _
  | succ t ih =>
    rw [Scalar.variance_succ]
    conv_rhs => rw [Scalar.variance_succ]
    exact add_lt_add_right (strict_mmse (inv_pos.mpr (Scalar.variance_pos hc _))
      (inv_pos.mpr (Scalar.variance_pos hc _))
      ((inv_lt_inv₀ (Scalar.variance_pos hc _) (Scalar.variance_pos hc _)).mpr ih)) _

def shrink (c : ℝ) (t : ℕ) := Scalar.variance c (t + 1) / Scalar.variance c t

def energy (c : ℝ) : ℕ → ℝ
  | 0 => Scalar.variance c 0
  | t + 1 => Scalar.variance c (t + 1) * (1 - shrink c t)

theorem energy_pos (hc : 0 < c) (t : ℕ) : 0 < energy c t := by
  cases t with
  | zero => exact Scalar.variance_pos hc _
  | succ t =>
    exact mul_pos (Scalar.variance_pos hc _) (sub_pos.mpr
      ((div_lt_one (Scalar.variance_pos hc _)).mpr (variance_step hc t)))

def axis (L t : ℕ) : Vec L := fun i => if i.val = t then 1 else 0

def fresh (L : ℕ) (c : ℝ) (t : ℕ) := √(energy c t) • axis L t

def dir (L : ℕ) (c : ℝ) : ℕ → Vec L
  | 0 => fresh L c 0
  | t + 1 => fresh L c (t + 1) + shrink c t • dir L c t

theorem dir_support (L : ℕ) (c : ℝ) (t : ℕ) (i : Fin L) (hi : t < i.val) :
    dir L c t i = 0 := by
  induction t with
  | zero => simp [dir, fresh, axis, hi.ne']
  | succ t ih => simp [dir, fresh, axis, hi.ne', ih (by omega)]

theorem fresh_proj (ht : t < L) (c : ℝ) (x : Vec L) :
    projection (fresh L c t) x = √(energy c t) * x ⟨t, ht⟩ := by
  rw [proj_comm, fresh, proj_smul, proj_comm]
  simp [projection, axis, ← Fin.ext_iff (b := (⟨t, ht⟩ : Fin L))]

theorem past_fresh (ht : t < L) (hs : s < t) (c : ℝ) :
    projection (dir L c s) (fresh L c t) = 0 := by
  rw [proj_comm, fresh_proj ht, dir_support L c s _ hs, mul_zero]

theorem fresh_energy (hc : 0 < c) (ht : t < L) :
    projection (fresh L c t) (fresh L c t) = energy c t := by
  rw [fresh_proj ht]
  simp [fresh, axis, Real.mul_self_sqrt (energy_pos hc t).le]

theorem dir_energy (hc : 0 < c) (ht : t < L) :
    projection (dir L c t) (dir L c t) = Scalar.variance c t := by
  induction t with
  | zero => exact fresh_energy hc ht
  | succ t ih =>
    rw [dir, proj_add, proj_smul, proj_comm _ (fresh _ _ _), proj_add, fresh_energy hc ht,
      proj_smul, proj_comm (fresh _ _ _), past_fresh ht (Nat.lt_succ_self _),
      proj_comm _ (dir _ _ _), proj_add, proj_smul, past_fresh ht (Nat.lt_succ_self _),
      ih (by omega), energy, shrink]
    have := Scalar.variance_pos hc t
    field_simp
    ring

theorem dir_cov (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    projection (dir L c s) (dir L c t) = Scalar.variance c t := by
  induction t with
  | zero => rw [show s = 0 by omega]; exact dir_energy hc ht
  | succ t ih =>
    rcases hs.eq_or_lt with rfl | h
    · exact dir_energy hc ht
    rw [show dir L c (t + 1) = fresh L c (t + 1) + shrink c t • dir L c t from rfl,
      proj_add, past_fresh ht h, proj_smul, ih (by omega) (by omega),
      zero_add, shrink, div_mul_cancel₀ _ (Scalar.variance_pos hc _).ne']

def soft (a : ℝ) (q : Vec L) (x : Vec L) :=
  tanh (a⁻¹ * (1 + projection q x))

def err (a : ℝ) (q : Vec L) (x : Vec L) := 1 - soft a q x

@[fun_prop] theorem measurable_soft (a : ℝ) (q : Vec L) : Measurable (soft a q) := by
  unfold soft
  simp_rw [tanh_eq]
  fun_prop

@[fun_prop] theorem measurable_err (a : ℝ) (q : Vec L) : Measurable (err a q) :=
  measurable_const.sub (measurable_soft _ _)

theorem soft_bound (a : ℝ) (q x : Vec L) : |soft a q x| ≤ 1 := (abs_tanh_lt_one _).le

theorem lp_err (a : ℝ) (q : Vec L) : MemLp (err a q) 4 (normalVec L) := by
  refine MemLp.of_bound (measurable_err _ _).aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, err]
  exact (abs_sub _ _).trans ((add_le_add (abs_one (α := ℝ)).le (soft_bound a q x)).trans_eq
    (by norm_num))

theorem lp_proj (p : Vec L) : MemLp (projection p) 4 (normalVec L) := by
  have he : projection p = ∑ i : Fin L, fun x : Vec L => p i * x i := by
    ext x; simp [projection]
  rw [he]
  refine memLp_finsetSum' univ fun i _ => ?_
  exact ((memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin L => gaussianReal 0 1) i)).const_mul (p i)

theorem lp_mul {f g : Vec L → ℝ} (hf : MemLp f 4 (normalVec L))
    (hg : MemLp g 4 (normalVec L)) : MemLp (fun x => f x * g x) 2 (normalVec L) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    have h : Real.HolderTriple 4 4 2 := by norm_num [Real.holderTriple_iff]
    simpa using h.ennrealOfReal
  exact hf.fun_mul hg

theorem proj_mean (p : Vec L) : (∫ x, projection p x ∂normalVec L) = 0 := by
  rw [← integral_map (f := fun x : ℝ => x) (measurable_projection p).aemeasurable (by fun_prop),
    projection_law, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul, integral_id_gaussianReal, mul_zero]

theorem proj_cov (p q : Vec L) :
    (∫ x, projection p x * projection q x ∂normalVec L) = projection p q := by
  have mom (u : Vec L) : (∫ x, projection u x ^ 2 ∂normalVec L) = sqNorm u := by
    have h : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
      simpa [variance_eq_integral measurable_id'.aemeasurable] using
        (variance_fun_id_gaussianReal (μ := 0) (v := 1))
    rw [← integral_map (f := fun z : ℝ => z ^ 2) (measurable_projection u).aemeasurable
      (by fun_prop), projection_law, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg u), integral_const_mul, h, mul_one]
  have hi (u : Vec L) : Integrable (fun x => projection u x ^ 2) (normalVec L) := by
    simp only [sq]
    exact (lp_mul (lp_proj u) (lp_proj u)).integrable (by norm_num)
  have he (x) : projection p x * projection q x =
      (projection (p + q) x ^ 2 - projection p x ^ 2 - projection q x ^ 2) / 2 := by
    rw [proj_comm (p + q), proj_add, proj_comm x p, proj_comm x q]
    ring
  simp_rw [he]
  have hj : Integrable (fun x => projection (p + q) x ^ 2 - projection p x ^ 2)
      (normalVec L) := (hi _).sub (hi _)
  rw [integral_div, integral_sub hj (hi q), integral_sub (hi _) (hi _),
    mom, mom, mom, ← proj_self, ← proj_self, ← proj_self, proj_add, proj_comm (p + q) p,
    proj_comm (p + q) q, proj_add, proj_add, proj_comm q p]
  ring

theorem soft_integral {q : Vec L} (ha : 0 < a) (hq : projection q q = a)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (soft a q x) ∂normalVec L) =
      ∫ z, f (tanh (a⁻¹ + √a⁻¹ * z)) ∂gaussianReal 0 1 := by
  let g := fun z : ℝ => f (tanh (a⁻¹ * (1 + z)))
  have hg : Measurable g := hf.comp (by simp_rw [tanh_eq]; fun_prop)
  change (∫ x, g (projection q x) ∂normalVec L) = _
  rw [← integral_map (measurable_projection _).aemeasurable hg.aestronglyMeasurable,
    projection_law, ← proj_self, hq, integral_map (by fun_prop) hg.aestronglyMeasurable]
  have he : a⁻¹ * √a = √a⁻¹ := by
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt ha.le]
  simp only [g, mul_add, mul_one, ← mul_assoc, he]

private theorem tilt_even (p x : Vec L) :
    density p (-x) * (1 - tanh (projection p (-x))) =
      density p x * (1 - tanh (projection p x)) := by
  have hd (y : Vec L) : density p y =
      (√(2 * π))⁻¹ ^ L * exp (-sqNorm (y - p) / 2) := by
    simp [density, gaussianPDFReal, prod_mul_distrib, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib, sqNorm]
  have he : -sqNorm (-x - p) / 2 = -sqNorm (x - p) / 2 -
      projection p x - projection p x := by
    simp only [sqNorm, projection, ← Finset.sum_neg_distrib, Finset.sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  have hp : projection p (-x) = -projection p x := dotProduct_neg _ _
  rw [hd, hd, he, hp, tanh_neg, Real.tanh_eq, exp_sub, exp_sub, Real.exp_neg]
  have := exp_pos (projection p x)
  field_simp
  ring

theorem orthogonal {q : Vec L} (ha : 0 < a) (hq : projection q q = a)
    {f : Vec L → ℝ} (hf : Measurable f) (ho : ∀ x, f (-x) = -f x) :
    (∫ x, err a q x * f (a⁻¹ • q + x) ∂normalVec L) = 0 := by
  let p := a⁻¹ • q
  let g := fun x => (1 - tanh (projection p x)) * f x
  have hg : Measurable g := by unfold g; simp_rw [tanh_eq]; fun_prop
  have he (x : Vec L) : err a q x * f (p + x) = g (p + x) := by
    have h : projection p (p + x) = a⁻¹ * (1 + projection q x) := by
      rw [proj_comm, show p = a⁻¹ • q from rfl, proj_smul, proj_comm, proj_add, proj_smul,
        hq, inv_mul_cancel₀ ha.ne']
    dsimp only [g]
    rw [h]
    rfl
  change (∫ x, err a q x * f (p + x) ∂normalVec L) = 0
  simp_rw [he]
  rw [integral_shifted_normal p g hg]
  have h := integral_neg_eq_self (fun x => density p x * g x) volume
  have hn (x) : density p (-x) * g (-x) = -(density p x * g x) := by
    dsimp only [g]
    rw [ho, mul_neg, mul_neg, ← mul_assoc, tilt_even, mul_assoc]
  simp_rw [hn, integral_neg] at h
  linarith only [h]

private theorem earlier {p q : Vec L} (ha : 0 < a) (hq : projection q q = a)
    (hp : projection p q = a) (b : ℝ) :
    (∫ x, err a q x * err b p x ∂normalVec L) = ∫ x, err a q x ∂normalVec L := by
  have hz := orthogonal ha hq (f := fun x => tanh (b⁻¹ * projection p x))
    (by simp_rw [tanh_eq]; fun_prop) (fun x => by
      rw [show projection p (-x) = -projection p x from dotProduct_neg _ _, mul_neg, tanh_neg])
  simp only [proj_add, proj_smul, hp, inv_mul_cancel₀ ha.ne'] at hz
  have hi := (lp_err a q).integrable (by norm_num)
  have hj : Integrable (fun x => err a q x * soft b p x) (normalVec L) :=
    hi.mul_bdd (measurable_soft _ _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact soft_bound _ _ _)
  change (∫ x, err a q x * soft b p x ∂normalVec L) = 0 at hz
  simp_rw [show err b p = fun x => 1 - soft b p x from rfl, mul_sub, mul_one]
  rw [integral_sub hi hj, hz, sub_zero]

theorem err_mean {q : Vec L} (ha : 0 < a) (hq : projection q q = a) :
    (∫ x, err a q x ∂normalVec L) = Scalar.mmse a⁻¹ := by
  rw [← earlier ha hq hq a, ← scalar_loss (inv_nonneg.mpr ha.le),
    ← soft_integral ha hq (f := loss) (by unfold loss; fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold loss err; ring)

theorem err_cov {p q : Vec L} (ha : 0 < a) (hq : projection q q = a)
    (hp : projection p q = a) (b : ℝ) :
    (∫ x, err b p x * err a q x ∂normalVec L) = Scalar.mmse a⁻¹ := by
  simp_rw [mul_comm (err b p _)]
  rw [earlier ha hq hp, err_mean ha hq]

theorem mixed {q : Vec L} (ha : 0 < a) (hq : projection q q = a) (p : Vec L) :
    (∫ x, projection p x * err a q x ∂normalVec L) =
      -(Scalar.mmse a⁻¹ / a) * projection p q := by
  have h := orthogonal ha hq (measurable_projection p) (fun _ => dotProduct_neg _ _)
  have hi := ((lp_err a q).integrable (by norm_num)).mul_const (a⁻¹ * projection p q)
  have hj : MemLp (fun x => err a q x * projection p x) 2 (normalVec L) :=
    lp_mul (lp_err a q) (lp_proj p)
  simp only [proj_add, proj_smul, mul_add] at h
  rw [integral_add hi (hj.integrable (by norm_num)), integral_mul_const, err_mean ha hq] at h
  simp_rw [mul_comm (projection p _)]
  rw [div_eq_mul_inv]
  linarith only [h]

end MimoAllSNR.AllSNR.AMP.Innovation
