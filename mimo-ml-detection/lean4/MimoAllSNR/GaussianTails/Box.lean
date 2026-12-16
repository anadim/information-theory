import MimoAllSNR.GaussianTails

/-! Joint lower tails of the smallest singular values (`paper/paper.tex`, §3).

Use an independent rectangular Gaussian probe `G`. When `H` has a weak
frame, a diagonal shift and an anisotropic contraction on its span give
short solutions of `G vᵢ = eᵢ` in the `H` seminorm. In the other order of
integration, each solution costs a Gaussian tube of codimension `n-p+l`.
Only the probes, not a choice of singular vectors, need to be measurable. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

namespace MimoAllSNR.GaussianTails.Box

variable {n p l : ℕ}

private theorem translated_integral (y : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x, exp (-(2 * d ^ 2)⁻¹ * (x - y) ^ 2) ∂gaussianReal 0 1) ≤ d := by
  let t := (2 * d ^ 2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let f := fun x : ℝ => exp (-t * x ^ 2)
  have hf : Integrable f := integrable_exp_neg_mul_sq ht
  have hi : Integrable (fun x : ℝ => f (x - y)) :=
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable hf
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hm (x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith [sq_nonneg x]))
  have hle (x : ℝ) : gaussianPDFReal 0 1 x • f (x - y) ≤ (√(2 * π))⁻¹ * f (x - y) :=
    mul_le_mul_of_nonneg_right (hm x) (exp_pos _).le
  have hgi : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x • f (x - y)) := by
    refine (hi.const_mul (√(2 * π))⁻¹).mono' (by unfold f; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ gaussianPDFReal 0 1 x • f (x - y) from
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_pos _).le)]
    exact hle x
  refine (integral_mono hgi (hi.const_mul _) hle).trans_eq ?_
  rw [integral_const_mul, integral_sub_right_eq_self f y]
  unfold f
  rw [integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hd.le]
  congr 1
  unfold t
  field_simp

theorem translated_smallBall (y : Vec n) {d : ℝ} (hd : 0 < d) :
    (stdGaussian (Vec n)).real {x | ‖x - y‖ ^ 2 ≤ n * d ^ 2} ≤ (exp (1 / 2) * d) ^ n := by
  let t := -(2 * d ^ 2)⁻¹
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have hi : Integrable (fun x => exp (t * ‖x - y‖ ^ 2)) (stdGaussian (Vec n)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)
  refine (measure_le_le_exp_mul_mgf _ ht hi).trans ?_
  rw [show -t * (n * d ^ 2) = n * (1 / 2 : ℝ) by dsimp [t]; field_simp, exp_nat_mul,
    mul_pow, mgf, ← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply,
    Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (t * (x - y i) ^ 2)),
    show d ^ n = ∏ _ : Fin n, d by simp]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ =>
    integral_nonneg fun _ => (exp_pos _).le) fun i _ => translated_integral (y i) hd) (by positivity)

theorem translated_tube (V : Submodule ℝ (Vec n)) (y : Vec n) {q : ℕ}
    (h : q ≤ Module.finrank ℝ V) {d : ℝ} (hd : 0 < d) :
    (stdGaussian (Vec n)).real {x | ‖V.starProjection (x - y)‖ ≤ √q * d} ≤
      (exp (1 / 2) * d) ^ q := by
  rcases le_total 1 (exp (1 / 2) * d) with hb | hb
  · exact measureReal_le_one.trans (one_le_pow₀ hb)
  let L := (stdOrthonormalBasis ℝ V).repr
  let f := fun x => L (V.orthogonalProjectionOnto x)
  refine le_trans ?_ ((translated_smallBall (f y) hd).trans
    (pow_le_pow_of_le_one (by positivity) hb h))
  rw [← (projected_law V).map_eq, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  refine measureReal_mono ?_
  intro x hx
  change ‖L _ - L _‖ ^ 2 ≤ _
  rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  have he := pow_le_pow_left₀ (norm_nonneg _) (show ‖V.starProjection (x - y)‖ ≤ √q * d from hx) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _))

/-! A Gaussian component in any prescribed family of contractive directions. -/

abbrev Lin (a b : ℕ) := Vec a →ₗ[ℝ] Vec b

def Completes (Q : Lin p l) (R : Lin p p) : Prop :=
  ∀ x, ‖Q x‖ ^ 2 + ‖R x‖ ^ 2 = ‖x‖ ^ 2

theorem completion (Q : Lin p l) (hq : ∀ x, ‖Q x‖ ≤ ‖x‖) :
    ∃ R : Lin p p, Completes Q R := by
  let T := LinearMap.id - Q.adjoint.comp Q
  have ht : T.IsPositive := by
    refine (LinearMap.isPositive_iff _).mpr ⟨?_, fun x => ?_⟩
    · intro x y
      simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        inner_sub_left, inner_sub_right, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_sub_left,
      LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hq x) 2)
  let b := ht.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let s := ht.isSymmetric.eigenvalues finrank_euclideanSpace_fin
  let R : Lin p p :=
    { toFun := fun x => WithLp.toLp 2 fun i => √(s i) * ⟪b i, x⟫
      map_add' := by intros; ext; simp [inner_add_right, mul_add]
      map_smul' := by intros; ext; simp [real_inner_smul_right, mul_left_comm] }
  refine ⟨R, fun x => ?_⟩
  have he : ‖R x‖ ^ 2 = ⟪T x, x⟫ := by
    rw [EuclideanSpace.real_norm_sq_eq, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    change (√(s i) * ⟪b i, x⟫) ^ 2 = _
    rw [ht.isSymmetric x (b i), ht.isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin,
      real_inner_smul_right, real_inner_comm x, mul_pow,
      Real.sq_sqrt (ht.nonneg_eigenvalues finrank_euclideanSpace_fin i), sq, mul_assoc]
    rfl
  rw [he]
  simp only [T, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    inner_sub_left, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, add_sub_cancel]

private theorem char_adjoint (Q : Lin p l) (t : Vec p) :
    charFun ((stdGaussian (Vec l)).map Q.adjoint) t = charFun (stdGaussian (Vec l)) (Q t) := by
  rw [charFun_apply, integral_map Q.adjoint.continuous_of_finiteDimensional.measurable.aemeasurable
    (by fun_prop), charFun_apply]
  simp only [LinearMap.adjoint_inner_left]

theorem Completes.law {Q : Lin p l} {R : Lin p p} (h : Completes Q R) :
    MeasurePreserving (fun z : Vec l × Vec p => Q.adjoint z.1 + R.adjoint z.2)
      ((stdGaussian (Vec l)).prod (stdGaussian (Vec p))) (stdGaussian (Vec p)) := by
  have hq := Q.adjoint.continuous_of_finiteDimensional.measurable
  have hr := R.adjoint.continuous_of_finiteDimensional.measurable
  let _ : IsProbabilityMeasure ((stdGaussian (Vec l)).map Q.adjoint) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((stdGaussian (Vec p)).map R.adjoint) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  refine ⟨(hq.comp measurable_fst).add (hr.comp measurable_snd), ?_⟩
  change Measure.map ((fun z : Vec p × Vec p => z.1 + z.2) ∘ Prod.map Q.adjoint R.adjoint) _ = _
  rw [← Measure.map_map (by fun_prop) (hq.prodMap hr), ← Measure.map_prod_map _ _ hq hr]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply, char_adjoint, charFun_stdGaussian, ← Complex.exp_add]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← h t]
  push_cast
  congr 1
  ring

def mix (Q : Lin p l) (R : Lin p p) (z : (Fin n → Vec l) × (Fin n → Vec p)) :=
  fun i => Q.adjoint (z.1 i) + R.adjoint (z.2 i)

theorem mix_eq (Q : Lin p l) (R : Lin p p) (X : Fin n → Vec l) (Y : Fin n → Vec p)
    (v : Vec p) :
    channel (mix Q R (X, Y)) v = channel X (Q v) + channel Y (R v) := by
  ext i
  change ⟪v, Q.adjoint (X i) + R.adjoint (Y i)⟫ = ⟪Q v, X i⟫ + ⟪R v, Y i⟫
  rw [inner_add_right, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]

private theorem paired_pi {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {f : Fin n → α × β → γ} (hf : ∀ i, MeasurePreserving (f i) (μ.prod ν) ξ) :
    MeasurePreserving (fun z : (Fin n → α) × (Fin n → β) => fun i => f i (z.1 i, z.2 i))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ξ) :=
  (measurePreserving_pi _ _ hf).comp
    (measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _ => μ) (fun _ => ν)).symm

theorem mix_rows {Q : Fin n → Lin p l} {R : Fin n → Lin p p}
    (h : ∀ i, Completes (Q i) (R i)) :
    MeasurePreserving (fun z : (Fin n → Vec l) × (Fin n → Vec p) =>
      fun i => (Q i).adjoint (z.1 i) + (R i).adjoint (z.2 i))
      ((rows n l).prod (rows n p)) (rows n p) :=
  paired_pi (f := fun i (v : Vec l × Vec p) => (Q i).adjoint v.1 + (R i).adjoint v.2)
    fun i => (h i).law

theorem Completes.mix_law {Q : Lin p l} {R : Lin p p} (h : Completes Q R) :
    MeasurePreserving (mix (n := n) Q R) ((rows n l).prod (rows n p)) (rows n p) :=
  mix_rows (Q := fun _ => Q) (R := fun _ => R) fun _ => h

/-! ### Conditioning on the probe -/

def axis (i : Fin l) := EuclideanSpace.single i (1 : ℝ)

private theorem transpose_law :
    MeasurePreserving (fun X : Fin n → Vec l => fun i => channel X (axis i))
      (rows n l) (rows l n) := by
  let μ := Measure.pi fun _ : Fin n × Fin l => gaussianReal 0 1
  let U := fun (f : Fin n × Fin l → ℝ) (i : Fin n) => (WithLp.toLp 2 fun j => f (i, j) : Vec l)
  let V := fun (f : Fin n × Fin l → ℝ) (j : Fin l) => (WithLp.toLp 2 fun i => f (i, j) : Vec n)
  let L := fun X : Fin n → Vec l => fun i => channel X (axis i)
  have hU : Measurable U := by unfold U; fun_prop
  have hV : Measurable V := by unfold V; fun_prop
  have hL : Measurable L := Measurable.of_eval fun i => measurable_channel_apply _
  have hu : rows n l = μ.map U := by
    let R := fun (A : Fin n → Fin l → ℝ) (a : Fin n × Fin l) => A a.1 a.2
    have hr : μ = (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).map R := by
      refine Measure.pi_eq fun v hv => ?_
      have he : R ⁻¹' Set.univ.pi v = Set.univ.pi fun i => Set.univ.pi fun j => v (i,j) := by
        ext; simp [R, Set.mem_pi]
      rw [Measure.map_apply (by unfold R; fun_prop) (.univ_pi hv), he, Fintype.prod_prod_type]
      simp only [Measure.pi_pi]
    rw [hr, Measure.map_map hU (by unfold R; fun_prop)]
    exact (measurePreserving_pi (fun _ : Fin n => Measure.pi fun _ : Fin l => gaussianReal 0 1)
      (fun _ => stdGaussian (Vec l)) (f := fun _ => WithLp.toLp 2)
      fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩).map_eq.symm
  have hv : rows l n = μ.map V := by
    let R := fun (A : Fin l → Fin n → ℝ) (a : Fin n × Fin l) => A a.2 a.1
    have hr : μ = (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).map R := by
      refine Measure.pi_eq fun v hv => ?_
      have he : R ⁻¹' Set.univ.pi v = Set.univ.pi fun j => Set.univ.pi fun i => v (i,j) := by
        ext; simp [R, Set.mem_pi]; exact forall_comm
      rw [Measure.map_apply (by unfold R; fun_prop) (.univ_pi hv), he, Fintype.prod_prod_type_right]
      simp only [Measure.pi_pi]
    rw [hr, Measure.map_map hV (by unfold R; fun_prop)]
    exact (measurePreserving_pi (fun _ : Fin l => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun _ => stdGaussian (Vec n)) (f := fun _ => WithLp.toLp 2)
      fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩).map_eq.symm
  refine ⟨hL, ?_⟩
  rw [hu, hv, Measure.map_map hL hU]
  congr 1
  funext f i
  ext j
  change ⟪axis i, U f j⟫ = f (j,i)
  rw [axis, EuclideanSpace.inner_single_left, map_one, one_mul]

def test (n p : ℕ) (a : Fin l → ℝ) : Set ((Fin n → Vec p) × (Fin l → Vec p)) :=
  {z | ‖channel z.2‖ ≤ 64 * √p ∧
    ∀ i, ∃ v, channel z.2 v = axis i ∧ ‖channel z.1 v‖ ≤ a i / √l}

theorem measurable_test (n p : ℕ) (a : Fin l → ℝ) : MeasurableSet (test n p a) := by
  let F := fun i => {z : ((Fin n → Vec p) × (Fin l → Vec p)) × Vec p |
    channel z.1.2 z.2 = axis i ∧ ‖channel z.1.1 z.2‖ ≤ a i / √l}
  have he (i) : IsClosed (F i) := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le
        ((continuous_channel.comp (continuous_fst.fst)).clm_apply continuous_snd).norm
        (continuous_const (y := a i / √l))
  have hm (i) : MeasurableSet (Prod.fst '' F i) := by
    obtain ⟨K, hk, hK⟩ := (isSigmaCompact_univ.of_isClosed_subset (he i)
      (Set.subset_univ _)).image continuous_fst
    rw [← hK]
    exact MeasurableSet.iUnion fun j => (hk j).measurableSet
  have eq : test n p a = {z : (Fin n → Vec p) × (Fin l → Vec p) |
      ‖channel z.2‖ ≤ 64 * √p} ∩ ⋂ i, Prod.fst '' F i := by
    ext z
    simp [test, F]
  rw [eq]
  exact (measurableSet_le (by fun_prop) measurable_const).inter (MeasurableSet.iInter hm)

private theorem tube_product (V : Submodule ℝ (Vec n)) (y : Fin l → Vec n)
    {d : Fin l → ℝ} (hd : ∀ i, 0 < d i) {q : ℕ} (hq : q ≤ Module.finrank ℝ V) :
    (rows n l).real {X | ∀ i, ‖V.starProjection (channel X (axis i) - y i)‖ ≤ √q * d i} ≤
      ∏ i, (exp (1 / 2) * d i) ^ q := by
  let T := fun i => {x | ‖V.starProjection (x - y i)‖ ≤ √q * d i}
  refine le_trans (measureReal_mono (s₂ := (fun X : Fin n → Vec l => fun i =>
    channel X (axis i)) ⁻¹' Set.univ.pi T) fun _ h i _ => h i) ?_
  refine (transpose_law.measureReal_preimage (MeasurableSet.univ_pi fun i =>
    measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet).le.trans ?_
  rw [measureReal_def, rows, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => translated_tube V (y i) hq (hd i)

private theorem ker_bound {L : Lin p l} {w : Fin l → Vec p} (h : ∀ i, L (w i) = axis i) :
    Module.finrank ℝ (LinearMap.ker L) + l = p := by
  have hs : Function.Surjective L := by
    intro y
    refine ⟨∑ i, y i • w i, ?_⟩
    rw [map_sum]
    simp only [map_smul, h]
    ext j
    simp [axis, Pi.single_apply]
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, add_comm] at he
  exact he

private theorem test_section (G : Fin l → Vec p) (Y : Fin n → Vec p)
    {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ n)
    (R : Lin p p) :
    let K := 64 * √p
    let Q := K⁻¹ • (channel G).toLinearMap
    (rows n l).real {X | (mix Q R (X, Y), G) ∈ test n p a} ≤
      ∏ i, (exp (1 / 2) * (K * a i / l)) ^ (n - p + l) := by
  intro K Q
  let A := (channel G).toLinearMap
  let B := (channel Y).toLinearMap.comp R
  have hp₀ := hl.trans_le hlp
  have hk : 0 < K := by unfold K; positivity
  by_cases hw : ∀ i, ∃ v, A v = axis i
  · choose w hw using hw
    let V := A.ker.map B
    have hdim : n - p + l ≤ Module.finrank ℝ Vᗮ := by
      have hd := V.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hd
      have he : Module.finrank ℝ V ≤ Module.finrank ℝ A.ker := Submodule.finrank_map_le _ _
      have := ker_bound hw
      omega
    let y := fun i => -K • B (w i)
    let d := fun i => K * a i / l
    have hd (i) : 0 < d i := by have := ha i; unfold d; positivity
    refine (measureReal_mono ?_).trans (tube_product Vᗮ y hd hdim)
    intro X hX i
    obtain ⟨v, hv, hv'⟩ := hX.2 i
    have he : B (v - w i) ∈ V :=
      Submodule.mem_map.mpr ⟨v - w i, by rw [LinearMap.mem_ker, map_sub, hw]; exact sub_eq_zero.mpr hv,
        rfl⟩
    have hz : Vᗮ.starProjection (B (v - w i)) = 0 := by
      rw [Submodule.starProjection_orthogonal_val, V.starProjection_eq_self_iff.mpr he, sub_self]
    have eq : channel X (axis i) - y i =
        K • channel (mix Q R (X,Y)) v - K • B (v - w i) := by
      rw [mix_eq, show Q v = K⁻¹ • axis i by change K⁻¹ • A v = _; rw [show A v = _ from hv],
        map_smul, smul_add, smul_inv_smul₀ hk.ne', map_sub B, smul_sub]
      change _ - -K • B (w i) = _ + K • B v - _
      rw [neg_smul]
      abel
    rw [eq, map_sub, map_smul, map_smul, hz, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg hk.le]
    refine (mul_le_mul_of_nonneg_left ((Vᗮ.norm_starProjection_apply_le _).trans hv') hk.le).trans ?_
    have he' : K * (a i / √l) = √l * d i := by
      unfold d
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    rw [he']
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) (hd i).le
  · have he : {X : Fin n → Vec l | (mix Q R (X, Y), G) ∈ test n p a} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro X hx
      exact hw fun i => (hx.2 i).imp fun _ hv => hv.1
    rw [he, measureReal_empty]
    exact prod_nonneg fun i _ => by have := ha i; positivity

theorem test_upper (G : Fin l → Vec p) {a : Fin l → ℝ} (ha : ∀ i, 0 < a i)
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ n) :
    (rows n p).real {H | (H, G) ∈ test n p a} ≤
      ∏ i, (exp (1 / 2) * (64 * √p * a i / l)) ^ (n - p + l) := by
  let K := 64 * √p
  let Q := K⁻¹ • (channel G).toLinearMap
  have hp₀ := hl.trans_le hlp
  have hk : 0 < K := by unfold K; positivity
  by_cases hg : ‖channel G‖ ≤ K
  · obtain ⟨R, hR⟩ := completion Q (fun x => by
      change ‖K⁻¹ • channel G x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hk]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
    have hm := (measurable_test n p a).preimage (measurable_id.prodMk (measurable_const (a := G)))
    have h := tube_inter (μ := rows n l) (ν := rows n p)
      (hm.preimage hR.mix_law.measurable) Set.univ (fun Y => test_section G Y ha hl hlp hp R)
    rw [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul,
      hR.mix_law.measureReal_preimage hm.nullMeasurableSet] at h
    exact h
  · rw [Set.eq_empty_of_forall_notMem (s := {H | (H, G) ∈ test n p a}) (fun _ h => hg h.1),
      measureReal_empty]
    exact prod_nonneg fun i _ => by have := ha i; positivity

/-! ### Perturbing a square Gaussian block -/

def mult (a : Fin l → ℝ) : Lin l l where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

@[simp] theorem mult_apply (a : Fin l → ℝ) (x : Vec l) (i : Fin l) :
    mult a x i = a i * x i := rfl

theorem mult_adjoint (a : Fin l → ℝ) : (mult a).adjoint = mult a := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp [mul_assoc, mul_left_comm]

def shrink (c : Fin l → Fin l → ℝ) (Y : Fin l → Vec l) := fun i => mult (c i) (Y i)

private theorem op_tail (hl : 0 < l) (hp : l ≤ p) :
    (rows l p).real {X | 16 * √p < ‖channel X‖} ≤ 1 / 16 := by
  have hp₀ := hl.trans_le hp
  rw [show 16 * √p = 2 * (8 * √p) by ring]
  refine (operator_upper l p (by positivity : 0 ≤ 8 * √p)).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), show -((8 : ℝ) ^ 2 * p) / 4 = p * (-16 : ℝ)
    by ring, exp_nat_mul]
  have h₂ : √2 ^ l ≤ (2 : ℝ) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by norm_num [Real.sqrt_le_iff] : √2 ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) hp)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ exp (-16) ^ p)) (by positivity : 0 ≤ (5 : ℝ) ^ p)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) ?_ p).trans
    (pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hp₀.ne')
  rw [exp_neg]
  have he : (2 : ℝ) ^ 16 ≤ exp 16 := by
    rw [show (16 : ℝ) = (16 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  field_simp
  linarith

private theorem shrink_tail (hl : 0 < l) {c : Fin l → Fin l → ℝ}
    (hc : ∀ i j, |c i j| ≤ 1) :
    (rows l l).real {Y | 16 * √l < ‖channel (shrink c Y)‖} ≤ 1 / 8 := by
  have h (i) (x : Vec l) : ‖mult (c i) x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine sum_le_sum fun j _ => ?_
    rw [mult_apply, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hc i j) 2)
  choose R hR using fun i => completion _ (h i)
  let μ := rows l l
  let f := fun (r : Fin l → Lin l l) (z : (Fin l → Vec l) × (Fin l → Vec l)) =>
    fun i => (mult (c i)).adjoint (z.1 i) + (r i).adjoint (z.2 i)
  let U := {X : Fin l → Vec l | 16 * √l < ‖channel X‖}
  have ht (r : Fin l → Lin l l) (hr : ∀ i, Completes (mult (c i)) (r i)) :
      (μ.prod μ).real (f r ⁻¹' U) ≤ 1 / 16 := by
    have hm : MeasurePreserving (f r) (μ.prod μ) μ := mix_rows hr
    rw [hm.measureReal_preimage (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet]
    exact op_tail hl le_rfl
  have hneg (i) : Completes (mult (c i)) ((-R) i) := by
    intro x
    simpa only [Pi.neg_apply, LinearMap.neg_apply, norm_neg] using hR i x
  let T := {Y | 16 * √l < ‖channel (shrink c Y)‖}
  have hs : T ×ˢ Set.univ ⊆ (f R ⁻¹' U) ∪ (f (-R) ⁻¹' U) := by
    intro z hz
    by_contra hu
    have h₁ : ‖channel (f R z)‖ ≤ 16 * √l := le_of_not_gt fun h => hu (.inl h)
    have h₂ : ‖channel (f (-R) z)‖ ≤ 16 * √l := le_of_not_gt fun h => hu (.inr h)
    have he : channel (f R z) + channel (f (-R) z) = (2 : ℝ) • channel (shrink c z.1) := by
      ext x i
      change ⟪x, f R z i⟫ + ⟪x, f (-R) z i⟫ = 2 * ⟪x, mult (c i) (z.1 i)⟫
      simp only [f, mult_adjoint, Pi.neg_apply, map_neg, LinearMap.neg_apply,
        inner_add_right, inner_neg_right]
      ring
    have hh := (norm_add_le (channel (f R z)) (channel (f (-R) z))).trans (add_le_add h₁ h₂)
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    exact (show 16 * √l < ‖channel (shrink c z.1)‖ from hz.1).not_ge (by linarith)
  have hp := (measureReal_mono (μ := μ.prod μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (ht R hR) (ht (-R) hneg)))
  rw [measureReal_prod_prod, probReal_univ, mul_one] at hp
  exact hp.trans_eq (by norm_num)

private theorem pi_domination {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {c : Fin l → ℝ≥0} {f : Fin l → α → α}
    (hf : ∀ i, Measurable (f i)) (h : ∀ i, μ.map (f i) ≤ c i • μ) :
    (Measure.pi fun _ : Fin l => μ).map (fun a i => f i (a i)) ≤
      (∏ i, c i) • Measure.pi (fun _ => μ) := by
  let ν := fun i => μ.map (f i)
  have (i : Fin l) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have he : Measure.pi (fun i => c i • μ) = (∏ i, c i) • Measure.pi (fun _ => μ) := by
    refine Measure.pi_eq fun s _ => ?_
    have hc (t : Finset (Fin l)) : (↑(∏ i ∈ t, c i) : ℝ≥0∞) = ∏ i ∈ t, (c i : ℝ≥0∞) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => rw [prod_insert hi, prod_insert hi, ENNReal.coe_mul, ih]
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
      hc, prod_mul_distrib]
  have ho : (Measure.pi ν).toOuterMeasure ≤
      OuterMeasure.pi (fun i => (c i • μ).toOuterMeasure) := by
    refine OuterMeasure.le_pi.mpr fun s _ => ?_
    change Measure.pi ν (Set.univ.pi s) ≤ _
    rw [Measure.pi_pi]
    exact prod_le_prod fun i _ => h i (s i)
  rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable), ← he]
  refine Measure.le_iff.mpr fun s hs => ?_
  conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hs]
  exact ho s

private theorem scalar_shift (b : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    (gaussianReal 0 1).map (fun x => b + c * x) ≤
      (exp (b ^ 2) / c).toNNReal • gaussianReal 0 1 := by
  have hv : NNReal.mk (c ^ 2) (sq_nonneg _) * 1 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    simp [hc.ne']
  rw [show (fun x => b + c * x) = (b + ·) ∘ (c * ·) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ENNReal.smul_def,
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  refine withDensity_mono (ae_of_all _ fun y => ?_)
  have ht : gaussianPDFReal (c * 0 + b) (NNReal.mk (c ^ 2) (sq_nonneg _) * 1) y ≤
      exp (b ^ 2) / c * gaussianPDFReal 0 1 y := by
    have he := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hc.ne' (y - b)
    rw [abs_of_pos hc] at he
    rw [← gaussianPDFReal_sub, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c, ← he]
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_left_comm (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have hq := mul_le_mul_of_nonneg_right (show c ^ 2 ≤ 1 / 2 by nlinarith)
      (sq_nonneg (c⁻¹ * (y - b)))
    rw [← mul_pow, mul_inv_cancel_left₀ hc.ne'] at hq
    nlinarith only [hq, sq_nonneg (y - 2 * b)]
  simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF, ENNReal.coe_nnreal_eq]
  rw [Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ht

def changeBlock (b c : Fin l → Fin l → ℝ) (Y : Fin l → Vec l) :=
  fun i => WithLp.toLp 2 (fun j => b i j + c i j * Y i j)

def densityCost (b c : Fin l → Fin l → ℝ) : ℝ≥0 :=
  ∏ i, ∏ j, (exp ((b i j) ^ 2) / c i j).toNNReal

private theorem block_shift (b c : Fin l → Fin l → ℝ) (hc : ∀ i j, 0 < c i j)
    (hc' : ∀ i j, c i j ≤ 1 / 2) :
    (rows l l).map (changeBlock b c) ≤ densityCost b c • rows l l := by
  let f := fun i (x : Vec l) => (WithLp.toLp 2 (fun j => b i j + c i j * x j) : Vec l)
  refine pi_domination (f := f) (c := fun i => ∏ j, (exp ((b i j) ^ 2) / c i j).toNNReal)
    (fun _ => by unfold f; fun_prop) fun i => ?_
  let g := fun j x => b i j + c i j * x
  have h := pi_domination (μ := gaussianReal 0 1) (f := g)
    (c := fun j => (exp ((b i j) ^ 2) / c i j).toNNReal) (fun _ => by unfold g; fun_prop)
    (fun j => scalar_shift _ (hc i j) (hc' i j))
  have hm : Measurable (WithLp.toLp 2 : (Fin l → ℝ) → Vec l) := by fun_prop
  have ht := Measure.map_mono h hm
  rw [Measure.map_map hm (by unfold g; fun_prop), Measure.map_smul _ hm.aemeasurable] at ht
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by unfold f; fun_prop) hm]
  exact ht

def bias (l : ℕ) (i j : Fin l) : ℝ := if j = i then 32 * √l else 0

def taper (a : Fin l → ℝ) (i j : Fin l) : ℝ := min (a i) (a j) / (2 * a i)

theorem taper_bounds {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (i j : Fin l) :
    0 < taper a i j ∧ taper a i j ≤ 1 / 2 := by
  have := ha i
  have := ha j
  unfold taper
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    (by linarith only [min_le_left (a i) (a j)])⟩

private theorem shifted_action (c : Fin l → Fin l → ℝ) (Y : Fin l → Vec l) (x : Vec l) :
    channel (changeBlock (bias l) c Y) x = (32 * √l) • x + channel (shrink c Y) x := by
  ext i
  have he : changeBlock (bias l) c Y i = (32 * √l) • axis i + shrink c Y i := by
    ext j
    simp [changeBlock, bias, axis, shrink]
  change ⟪x, changeBlock (bias l) c Y i⟫ = (32 * √l) * x i + ⟪x, shrink c Y i⟫
  rw [he, inner_add_right, real_inner_smul_right, axis, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]

private theorem weighted_action {a : Fin l → ℝ} (ha : ∀ i, 0 < a i)
    (Y : Fin l → Vec l) (x : Vec l) :
    mult a (channel (changeBlock (bias l) (taper a) Y) x) =
      (32 * √l) • mult a x + channel (shrink (Function.swap (taper a)) Y) (mult a x) := by
  rw [shifted_action, map_add, map_smul]
  congr 1
  ext i
  change a i * ⟪x, mult (taper a i) (Y i)⟫ =
    ⟪mult a x, mult (Function.swap (taper a) i) (Y i)⟫
  simp only [PiLp.inner_apply, Real.inner_apply, mult_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi := ha i
  have hj := ha j
  simp only [Function.swap, taper, min_comm (a j) (a i)]
  field_simp

private theorem regular_gain (X : Fin l → Vec l) (hX : ‖channel X‖ ≤ 16 * √l)
    (x : Vec l) :
    √l * ‖x‖ ≤ ‖(32 * √l) • x + channel X x‖ ∧
    ‖(32 * √l) • x + channel X x‖ ≤ 48 * √l * ‖x‖ := by
  have hu := (ContinuousLinearMap.le_opNorm (channel X) x).trans
    (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have h := norm_sub_norm_le ((32 * √l) • x) (-channel X x)
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  refine ⟨by linarith only [h, hu, show 0 ≤ √l * ‖x‖ by positivity], (norm_add_le _ _).trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith only [hu]

/-- The same perturbation, conjugated by `diag a`, interchanges the two
triangles of the variance profile. No inverse spectral gap is used. -/
private theorem probe_block {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (hl : 0 < l)
    {Y : Fin l → Vec l} (h₁ : ‖channel (shrink (taper a) Y)‖ ≤ 16 * √l)
    (h₂ : ‖channel (shrink (Function.swap (taper a)) Y)‖ ≤ 16 * √l) :
    let T := channel (changeBlock (bias l) (taper a) Y)
    (∀ x, ‖T x‖ ≤ 48 * √l * ‖x‖) ∧
      ∀ i, ∃ v, T v = axis i ∧ ‖mult a v‖ ≤ a i / √l := by
  intro T
  have hg (x) : √l * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 48 * √l * ‖x‖ := by
    unfold T
    rw [shifted_action]
    exact regular_gain _ h₁ x
  have hs : Function.Surjective T.toLinearMap := by
    apply LinearMap.injective_iff_surjective.mp
    intro x y he
    have h0 : T (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact he
    have hm := (hg (x - y)).1
    rw [h0, norm_zero] at hm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hm (by positivity)))
  refine ⟨fun x => (hg x).2, fun i => ?_⟩
  obtain ⟨v, hv⟩ := hs (axis i)
  refine ⟨v, hv, (le_div_iff₀' (by positivity)).mpr ?_⟩
  have he : mult a (axis i) = a i • axis i := by
    ext j
    by_cases hj : j = i <;> simp [axis, hj]
  have h := (regular_gain _ h₂ (mult a v)).1
  rw [← weighted_action ha, show channel (changeBlock (bias l) (taper a) Y) v = _ from hv, he,
    norm_smul, Real.norm_of_nonneg (ha i).le, show ‖axis i‖ = 1 by simp [axis], mul_one] at h
  exact h

/-! ### Conditioning on the channel -/

def WeakFrame (T : Lin p n) (a : Fin l → ℝ) : Prop :=
  ∃ U : Lin l p, (∀ x y, ⟪U x, U y⟫ = ⟪x, y⟫) ∧ ∀ x, ‖T (U x)‖ ≤ ‖mult a x‖

theorem weakFrame_of_singular {T : Lin p n} {a : Fin l → ℝ} (hlp : l ≤ p)
    (h : ∀ i : Fin l, T.singularValues (p - 1 - i.val) ≤ a i) :
    WeakFrame T a := by
  let f := fun i : Fin l => (⟨p - 1 - i.val, by omega⟩ : Fin p)
  have hf : Function.Injective f := by
    intro i j hij
    have he : p - 1 - i.val = p - 1 - j.val := congrArg Fin.val hij
    exact Fin.ext (by omega)
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin
  let v := b ∘ f
  have hv : Orthonormal ℝ v := b.orthonormal.comp _ hf
  let U : Lin l p :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }
  have he (i) : T.adjoint (T (v i)) = T.singularValues (p - 1 - i.val) ^ 2 • v i := by
    rw [T.sq_singularValues_fin finrank_euclideanSpace_fin (f i)]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin (f i)
  refine ⟨U, ?_, fun x => ?_⟩
  · intro x y
    change ⟪∑ i, x i • v i, ∑ i, y i • v i⟫ = _
    rw [hv.inner_sum, PiLp.inner_apply]
    simp [mul_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← T.adjoint_inner_left, EuclideanSpace.real_norm_sq_eq]
  change ⟪T.adjoint (T (∑ i, x i • v i)), ∑ i, x i • v i⟫ ≤ _
  simp only [map_sum, map_smul, he, smul_smul, hv.inner_sum, starRingEnd_apply, star_trivial,
    mult_apply]
  refine sum_le_sum fun i _ => ?_
  have hq := pow_le_pow_left₀ (T.singularValues_nonneg _) (h i) 2
  convert mul_le_mul_of_nonneg_right hq (sq_nonneg (x i)) using 1 <;> ring

private theorem frame_components {U : Lin l p} (hi : ∀ x y, ⟪U x, U y⟫ = ⟪x, y⟫) :
    ∃ Q : Lin p l, ∃ R : Lin p p, Completes Q R ∧ (∀ x, Q (U x) = x) ∧ (∀ x, R (U x) = 0) := by
  let Q := U.adjoint
  have he (x) : Q (U x) = x := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, hi]
  have hn (x) : ‖U x‖ = ‖x‖ := (U.isometryOfInner hi).norm_map x
  have hq (x) : ‖Q x‖ ≤ ‖x‖ := by
    rcases (norm_nonneg (Q x)).eq_or_lt with hz | hz
    · rw [← hz]; exact norm_nonneg _
    have h := real_inner_le_norm x (U (Q x))
    rw [← LinearMap.adjoint_inner_left, hn, real_inner_self_eq_norm_sq, sq] at h
    exact (mul_le_mul_iff_left₀ hz).mp h
  obtain ⟨R, hr⟩ := completion Q hq
  refine ⟨Q, R, hr, he, fun x => ?_⟩
  have h := hr (U x)
  rw [he, hn] at h
  exact norm_eq_zero.mp (by nlinarith)

private theorem test_of_good {H : Fin n → Vec p} {a : Fin l → ℝ}
    {U : Lin l p} (hw : ∀ x, ‖channel H (U x)‖ ≤ ‖mult a x‖)
    {Q : Lin p l} {R : Lin p p} (hr : Completes Q R) (hq : ∀ x, Q (U x) = x)
    (h₀ : ∀ x, R (U x) = 0) (ha : ∀ i, 0 < a i) (hl : 0 < l) (hp : l ≤ p)
    {Y : Fin l → Vec l} (h₁ : ‖channel (shrink (taper a) Y)‖ ≤ 16 * √l)
    (h₂ : ‖channel (shrink (Function.swap (taper a)) Y)‖ ≤ 16 * √l)
    {Z : Fin l → Vec p} (hZ : ‖channel Z‖ ≤ 16 * √p) :
    (H, mix Q R (changeBlock (bias l) (taper a) Y, Z)) ∈ test n p a := by
  obtain ⟨hb, hs⟩ := probe_block ha hl h₁ h₂
  refine ⟨ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_, fun i => ?_⟩
  · intro x hx
    have he := hr x
    rw [hx, one_pow] at he
    have hq' : ‖Q x‖ ≤ 1 := by nlinarith [sq_nonneg ‖R x‖]
    have hr' : ‖R x‖ ≤ 1 := by nlinarith [sq_nonneg ‖Q x‖]
    rw [mix_eq]
    refine (norm_add_le _ _).trans ?_
    have hu := (ContinuousLinearMap.le_opNorm (channel Z) (R x)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hr')
    linarith only [hu, hZ, Real.sqrt_le_sqrt (Nat.cast_le.mpr hp),
      (hb (Q x)).trans (mul_le_of_le_one_right (by positivity) hq')]
  · obtain ⟨v, hv, hd⟩ := hs i
    exact ⟨U v, by rw [mix_eq, hq, h₀, map_zero, add_zero, hv], (hw v).trans hd⟩

private theorem shifted_preimage {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → α} {c : ℝ≥0} (hf : Measurable f) (hd : μ.map f ≤ c • μ)
    {S : Set (α × β)} (hs : MeasurableSet S) :
    (μ.prod ν).real (Prod.map f id ⁻¹' S) ≤ c * (μ.prod ν).real S := by
  have h := Measure.prod_mono hd (le_refl ν)
  rw [Measure.prod_smul_left] at h
  rw [← map_measureReal_apply (hf.prodMap measurable_id) hs,
    ← Measure.map_prod_map μ ν hf measurable_id, Measure.map_id, ← measureReal_nnreal_smul_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h S)

theorem test_lower {H : Fin n → Vec p} {a : Fin l → ℝ} (ha : ∀ i, 0 < a i)
    (hl : 0 < l) (hp : l ≤ p) (hw : WeakFrame (channel H).toLinearMap a) :
    1 ≤ 2 * (densityCost (bias l) (taper a) : ℝ) *
      (rows l p).real {G | (H, G) ∈ test n p a} := by
  obtain ⟨U, hi, hw⟩ := hw
  obtain ⟨Q, R, hr, hq, h₀⟩ := frame_components hi
  let T := {G | (H, G) ∈ test n p a}
  let S := mix Q R ⁻¹' T
  have ht : MeasurableSet T := (measurable_test n p a).preimage measurable_prodMk_left
  have hs : MeasurableSet S := ht.preimage hr.mix_law.measurable
  let μ := rows l l
  let ν := rows l p
  let f := changeBlock (bias l) (taper a)
  let B := fun c : Fin l → Fin l → ℝ => {Y | 16 * √l < ‖channel (shrink c Y)‖}
  let C := {Z : Fin l → Vec p | 16 * √p < ‖channel Z‖}
  have hb (i j) : |taper a i j| ≤ 1 := by
    rw [abs_of_pos (taper_bounds ha i j).1]
    exact (taper_bounds ha i j).2.trans (by norm_num)
  have hbad : (μ.prod ν).real
      ((B (taper a) ∪ B (Function.swap (taper a))) ×ˢ Set.univ ∪ Set.univ ×ˢ C) ≤
      1 / 8 + 1 / 8 + 1 / 16 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one, one_mul]
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add (shrink_tail hl hb)
      (shrink_tail hl fun i j => hb j i))) (op_tail hl hp)
  have hgood := shifted_preimage (μ := μ) (ν := ν) (f := f)
    (by unfold f changeBlock; fun_prop)
    (block_shift _ _ (fun i j => (taper_bounds ha i j).1) (fun i j => (taper_bounds ha i j).2)) hs
  rw [show (μ.prod ν).real S = ν.real T from hr.mix_law.measureReal_preimage ht.nullMeasurableSet]
    at hgood
  have h := (measureReal_union_le _ _).trans (add_le_add hbad hgood)
  have hu : 1 ≤ 1 / 8 + 1 / 8 + 1 / 16 + (densityCost (bias l) (taper a) : ℝ) * ν.real T := by
    refine (probReal_univ (μ := μ.prod ν)).ge.trans (le_trans ?_ h)
    refine measureReal_mono ?_
    rintro ⟨Y, Z⟩ -
    refine or_iff_not_imp_left.mpr fun h' => ?_
    apply test_of_good hw hr hq h₀ ha hl hp
    · exact le_of_not_gt fun h => h' (.inl ⟨.inl h, trivial⟩)
    · exact le_of_not_gt fun h => h' (.inl ⟨.inr h, trivial⟩)
    · exact le_of_not_gt fun h => h' (.inr ⟨trivial, h⟩)
  change 1 ≤ 2 * _ * ν.real T
  linarith only [hu]

private theorem double_count {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (he : MeasurableSet E) {S : Set α} {c b : ℝ} (hc : 0 ≤ c)
    (hl : ∀ x ∈ S, 1 ≤ c * ν.real {y | (x, y) ∈ E})
    (hu : ∀ y, μ.real {x | (x, y) ∈ E} ≤ b) : μ.real S ≤ c * b := by
  have ht := tube_inter (μ := μ) (ν := ν) he Set.univ hu
  rw [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul] at ht
  have hi := (Measure.integrable_measure_prodMk_left he (measure_ne_top (μ.prod ν) E)).const_mul c
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => mul_nonneg hc measureReal_nonneg) hi 1
  rw [one_mul, integral_const_mul] at hm
  refine (measureReal_mono (fun x hx => hl x hx)).trans
    (hm.trans (mul_le_mul_of_nonneg_left (le_trans ?_ ht) hc))
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left he).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _), Measure.prod_apply he]

theorem weakFrame_bound {a : Fin l → ℝ} (ha : ∀ i, 0 < a i)
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ n) :
    (rows n p).real {H | WeakFrame (channel H).toLinearMap a} ≤
      2 * (densityCost (bias l) (taper a) : ℝ) *
      ∏ i, (exp (1 / 2) * (64 * √p * a i / l)) ^ (n - p + l) :=
  double_count (measurable_test n p a) (by positivity) (fun _ h => test_lower ha hl hlp h)
    fun G => test_upper G ha hl hlp hp

/-! ### Counting the powers lost to the change of variables -/

private def skew (a : Fin l → ℝ) := ∏ i, ∏ j, a i / min (a i) (a j)

private theorem density_eq {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) :
    (densityCost (bias l) (taper a) : ℝ) = (2 * exp 1024) ^ (l * l) * skew a := by
  have hb (i : Fin l) : ∏ j, exp ((bias l i j) ^ 2) = exp 1024 ^ l := by
    rw [← Real.exp_sum, ← Real.exp_nat_mul]
    have h (j) : (bias l i j) ^ 2 = if j = i then (32 * √l) ^ 2 else 0 := by
      simp [bias, ite_pow]
    simp only [h, sum_ite_eq', mem_univ, ↓reduceIte, mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
    congr 1
    ring
  have he (i j) : (((exp ((bias l i j) ^ 2) / taper a i j).toNNReal) : ℝ) =
      (2 * exp ((bias l i j) ^ 2)) * (a i / min (a i) (a j)) := by
    have hi := ha i
    have hj := ha j
    rw [Real.coe_toNNReal _ (div_nonneg (exp_pos _).le (taper_bounds ha i j).1.le), taper]
    field_simp
  simp only [densityCost, NNReal.coe_prod, he, prod_mul_distrib, hb, prod_const, card_univ,
    Fintype.card_fin, skew, mul_pow, pow_mul]

private theorem skew_scale {a : Fin l → ℝ} {t : ℝ} (ht : 0 < t) :
    skew (fun i => t * a i) = skew a := by
  unfold skew
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [← mul_min_of_nonneg _ _ ht.le, mul_div_mul_left _ _ ht.ne']

private theorem skew_eq {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (hm : Monotone a) :
    skew a = ∏ i, a i ^ i.val / a i ^ (l - 1 - i.val) := by
  have he (i j) : a i / min (a i) (a j) =
      (if j < i then a i else 1) / (if j < i then a j else 1) := by
    rcases lt_or_ge j i with h | h
    · rw [min_eq_right (hm h.le), ite_eq_left h, ite_eq_left h]
    · rw [min_eq_left (hm h), div_self (ha i).ne', ite_eq_right h.not_gt, ite_eq_right h.not_gt,
        div_one]
  have h₁ (i : Fin l) : ∏ j, (if j < i then a i else 1) = a i ^ i.val := by
    simp_rw [← Finset.mem_Iio]
    rw [Fintype.prod_ite_mem, prod_const, Fin.card_Iio]
  have h₂ (j : Fin l) : ∏ i, (if j < i then a j else 1) = a j ^ (l - 1 - j.val) := by
    simp_rw [← Finset.mem_Ioi]
    rw [Fintype.prod_ite_mem, prod_const, Fin.card_Ioi]
  simp only [skew, he, prod_div_distrib, h₁]
  rw [prod_comm (f := fun i j => if j < i then a j else 1)]
  simp only [h₂]

def power (D : ℕ) (i : Fin l) := D + 2 * i.val + 1

private theorem skew_cancel {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (hm : Monotone a)
    (D : ℕ) {t : ℝ} (ht : 0 < t) :
    skew a * (∏ i, (t * a i) ^ (D + l)) = ∏ i, (t * a i) ^ power D i := by
  rw [← skew_scale ht, skew_eq (fun i => mul_pos ht (ha i))
    (fun _ _ h => mul_le_mul_of_nonneg_left (hm h) ht.le), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have := ha i
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), ← pow_add, ← pow_add]
  congr 1
  unfold power
  omega

def constant := 2 * (2 * exp 1024) * (exp (1 / 2) * 64)

theorem constant_pos : 0 < constant := by unfold constant; positivity

private theorem overhead (D : ℕ) (hl : 0 < l) :
    2 * (2 * exp 1024) ^ (l * l) ≤ (2 * (2 * exp 1024)) ^ ((D + l) * l) := by
  have h : 0 < (D + l) * l := by positivity
  have h₁ : 1 ≤ 2 * exp 1024 := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp (by norm_num))
  rw [mul_pow _ _ ((D + l) * l)]
  exact mul_le_mul (le_self_pow₀ (by norm_num) h.ne')
    (pow_le_pow_right₀ h₁ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (by positivity)
    (by positivity)

theorem ordered_weakFrame {a : Fin l → ℝ} (ha : ∀ i, 0 < a i) (hm : Monotone a)
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ n) :
    (rows n p).real {H | WeakFrame (channel H).toLinearMap a} ≤
      ∏ i, (constant * √p / l * a i) ^ power (n - p) i := by
  have hp₀ := hl.trans_le hlp
  have ht : 0 < constant * √p / l := by have := constant_pos; positivity
  have hn : 0 ≤ skew a := prod_nonneg fun i _ => prod_nonneg fun j _ =>
    div_nonneg (ha i).le (le_min (ha i).le (ha j).le)
  refine (weakFrame_bound ha hl hlp hp).trans ?_
  rw [density_eq ha, ← skew_cancel ha hm _ ht, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (overhead (n - p) hl) hn)
    (prod_nonneg fun i _ => by have := ha i; positivity)).trans_eq ?_
  have h (i : Fin l) : constant * √p / l * a i =
      2 * (2 * exp 1024) * (exp (1 / 2) * (64 * √p * a i / l)) := by
    unfold constant
    ring
  simp only [h, mul_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  ring

/-- Joint box bound for the first `l` singular values in *increasing* order,
for a raw rectangular Gaussian channel. Even the cutoffs can be unordered.
The one-based exponents are `n-p+2i-1`, hence `2i+2` at excess three. -/
theorem singular_box {a : Fin l → ℝ} (ha : ∀ i, 0 < a i)
    (hl : 0 < l) (hlp : l ≤ p) (hp : p ≤ n) :
    (rows n p).real {H | ∀ i : Fin l,
      (channel H).toLinearMap.singularValues (p - 1 - i.val) ≤ a i} ≤
      ∏ i, (constant * √p / l * a i) ^ power (n - p) i := by
  let b := fun i => (Ici i).inf' (nonempty_Ici) a
  have hb (i) : 0 < b i := (lt_inf'_iff _).mpr fun j _ => ha j
  have hm : Monotone b := by
    intro i j hij
    exact le_inf' _ _ fun k hk => inf'_le _ (mem_Ici.mpr (hij.trans (mem_Ici.mp hk)))
  refine (measureReal_mono ?_).trans ((ordered_weakFrame hb hm hl hlp hp).trans ?_)
  · intro H h
    refine weakFrame_of_singular hlp fun i => le_inf' _ _ fun j hj => ?_
    exact ((channel H).toLinearMap.singularValues_antitone
      (Nat.sub_le_sub_left (Fin.le_def.mp (mem_Ici.mp hj)) _)).trans (h j)
  · have := constant_pos
    refine prod_le_prod₀ (fun i _ => by have := hb i; positivity) fun i _ => ?_
    have h : b i ≤ a i := inf'_le _ (mem_Ici.mpr le_rfl)
    have := hb i
    gcongr

end MimoAllSNR.GaussianTails.Box
