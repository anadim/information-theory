import MimoAllSNR.LinearLift

/-! Gaussian embedding of a failed shifted halving step (`paper/paper.tex` §5, `cubic` §4).
Use the flag of the small singular directions, not a measurable choice of eigenbasis.
A fixed rotation aligns this flag with the column prefixes of each good Gaussian
sample. A second, Haar-distributed rotation then restores the independent row law. -/

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Real RealInnerProductSpace

namespace MimoAllSNR.Tail.Shifted

open GaussianTails (Rotation rot rotations rows channel)

variable {n p m k : ℕ} {D u : ℝ}

def weightedSq (s : ℕ → ℝ) (v : Vec m) : ℝ := ∑ i : Fin m, (s i * v i) ^ 2

def form (M : Mat m m) (v : Vec m) : ℝ := v.ofLp ⬝ᵥ M *ᵥ v.ofLp

/-- The independent-row test. The two matrices represent the positive parts
separately. The quadratic evaluation uses their *difference*. -/
def rowTest (p m k : ℕ) (s : ℕ → ℝ) (D u : ℝ) : Set (Fin p → Vec m) :=
  {G | (∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖) ∧
    ∃ (b : Vec m) (P N : Mat m m), P.PosSemidef ∧ N.PosSemidef ∧
      1 / 128 ≤ ‖b‖ ∧ ‖b‖ ≤ 320 ∧ weightedSq s b ≤ 65536 * u ^ 2 / k ∧
      (P + N).trace ≤ 7168 * √k / √p ∧
      (∑ i : Fin m, s i ^ 2 * (P + N) i i) ≤ 4480 * u ^ 2 / (√p * √k) ∧
      (∀ v, form N v ≤ 1024 * √k / (√p * (p + 1)) * ‖v‖ ^ 2) ∧
      ∑ i, |form (P - N) (G i) - ⟪b, G i⟫| ≤ p * (256 * D * u / √k)}

private theorem measurable_coefficients
    {f : (Fin p → Vec m) → Vec m → Mat m m → Mat m m → Prop}
    (hc : IsClosed {z : (Fin p → Vec m) × Vec m × Mat m m × Mat m m |
      f z.1 z.2.1 z.2.2.1 z.2.2.2}) :
    MeasurableSet {G | ∃ b P N, f G b P N} := by
  let _ : SigmaCompactSpace (Mat m m) :=
    inferInstanceAs (SigmaCompactSpace (Fin m → Fin m → ℝ))
  convert measurable_closed_projection hc using 1
  ext G
  constructor
  · rintro ⟨b, P, N, h⟩
    exact ⟨(G, b, P, N), h, rfl⟩
  · rintro ⟨⟨G, b, P, N⟩, h, rfl⟩
    exact ⟨b, P, N, h⟩

theorem measurable_rowTest (p m k : ℕ) (s : ℕ → ℝ) (D u : ℝ) :
    MeasurableSet (rowTest p m k s D u) := by
  rw [rowTest, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le
      (GaussianTails.continuous_channel.clm_apply continuous_const).norm continuous_const).measurableSet
  apply measurable_coefficients
  simp only [Set.ofPred_and, Set.ofPred_forall, weightedSq, form]
  refine (posSemidef_is_closed.preimage continuous_snd.snd.fst).inter
    ((posSemidef_is_closed.preimage continuous_snd.snd.snd).inter ?_)
  repeat' first
    | apply IsClosed.inter
    | apply isClosed_iInter; intro v
    | apply isClosed_le
  all_goals fun_prop

namespace Embedding

abbrev Lin (p n : ℕ) := Vec p →ₗ[ℝ] Vec n

def gains (B : Lin p n) (i : ℕ) : ℝ := B.singularValues (p - 1 - i)

private def basis (B : Lin p n) := (rightBasis B).reindex Fin.revPerm

private theorem spectral_sum (B : Lin p n) (v : Vec p) :
    ‖B v‖ ^ 2 = ∑ i : Fin p, (gains B i * ⟪basis B i, v⟫) ^ 2 := by
  rw [singular_energy, ← Equiv.sum_comp (Fin.revPerm (n := p))]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, basis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm]
  have hi : (Fin.revPerm i).val = p - 1 - i.val := by simp [Fin.rev]; omega
  rw [hi, gains]

private theorem align {f g : Fin m → Vec p} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) :
    ∃ P : Rotation p, ∀ i, rot P (f i) = g i := by
  classical
  suffices ∀ s : Finset (Fin m), ∃ P : Rotation p, ∀ i ∈ s, rot P (f i) = g i by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P, hP⟩ := ih
    let V := (Submodule.span ℝ ({rot P (f i) - g i} : Set (Vec p)))ᗮ
    let R : Rotation p := (Unitary.linearIsometryEquiv.symm V.reflection)⁻¹
    have hR : rot R = V.reflection := by simp [R, rot]
    refine ⟨P * R, fun j hj => ?_⟩
    rw [GaussianTails.rot_mul, hR]
    rcases mem_insert.mp hj with rfl | hj
    · exact Submodule.reflection_sub ((rot P).norm_map _ |>.trans ((hf.1 j).trans (hg.1 j).symm))
    have hne : i ≠ j := by rintro rfl; contradiction
    refine (Submodule.reflection_mem_subspace_eq_self ?_).trans (hP j hj)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      LinearIsometryEquiv.inner_map_map, hP j hj, hf.2 hne, hg.2 hne, sub_zero]

def Regular (F : Lin m p) : Prop :=
  ∀ v, ‖v‖ ≤ 16 * ‖F v‖ ∧ ‖F v‖ ≤ 16 * ‖v‖

theorem Regular.injective {F : Lin m p} (h : Regular F) : Function.Injective F := by
  intro x y he
  have hl := (h (x - y)).1
  rw [map_sub, he, sub_self, norm_zero, mul_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)

/-- Each low direction is in the corresponding prefix span. This is
exactly the triangular property needed for a weighted inverse bound. -/
def Aligned (F : Lin m p) (b : OrthonormalBasis (Fin p) ℝ (Vec p)) : Prop :=
  ∀ i : Fin p, i.val < m → ∃ v, F v = b i ∧ ∀ j : Fin m, i.val < j.val → v j = 0

private theorem align_flag (b : OrthonormalBasis (Fin p) ℝ (Vec p)) {F : Lin m p}
    (hmp : m ≤ p) (hf : Regular F) : ∃ P : Rotation p, Aligned F (b.map (rot P)) := by
  let a := EuclideanSpace.basisFun (Fin m) ℝ
  let f := F ∘ a
  have hi : LinearIndependent ℝ f :=
    a.orthonormal.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hf.injective)
  obtain ⟨P, hP⟩ := align (b.orthonormal.comp _ (Fin.castLE_injective hmp))
    (InnerProductSpace.gramSchmidtNormed_orthonormal hi)
  refine ⟨P, fun i h => ?_⟩
  let t : Fin m := ⟨i.val, h⟩
  have hm : b.map (rot P) i ∈ Submodule.span ℝ (f '' Set.Iic t) := by
    rw [show b.map (rot P) i = _ from hP t, InnerProductSpace.gramSchmidtNormed]
    exact Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span ℝ f le_rfl)
  generalize b.map (rot P) i = w at hm ⊢
  induction hm using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, rfl⟩ := hw
    refine ⟨a j, rfl, fun l hl => ?_⟩
    have hj' : j.val ≤ i.val := hj
    simp [a, EuclideanSpace.basisFun_apply, show l ≠ j by omega]
  | zero => exact ⟨0, map_zero _, fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, rfl, hx⟩ := hv
    obtain ⟨y, rfl, hy⟩ := hw
    exact ⟨x + y, map_add _ _ _, fun j hj => by simp [hx j hj, hy j hj]⟩
  | smul c v _ hv =>
    obtain ⟨x, rfl, hx⟩ := hv
    exact ⟨c • x, map_smul _ _ _, fun j hj => by simp [hx j hj]⟩

private theorem rotate_flag {b : OrthonormalBasis (Fin p) ℝ (Vec p)} {F : Lin m p}
    {P Q : Rotation p} (h : Aligned F (b.map (rot P)))
    {G : Lin m p} (hr : ∀ v, G v = rot Q (F v)) : Aligned G (b.map (rot (P * Q))) := by
  intro i hi
  obtain ⟨v, hv, hz⟩ := h i hi
  exact ⟨v, by rw [hr, hv, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply,
    GaussianTails.rot_mul], hz⟩

private def inverse (F : Lin m p) (h : Regular F) : Lin p m where
  toFun := leastSquares F
  map_add' x y := h.injective (by rw [map_add, leastSquares_spec, leastSquares_spec,
    leastSquares_spec, map_add])
  map_smul' c x := h.injective (by simp only [RingHom.id_apply, map_smul, leastSquares_spec])

private theorem inverse_spec (F : Lin m p) (h : Regular F) (v : Vec p) :
    F (inverse F h v) = F.range.starProjection v := leastSquares_spec F v

private theorem inverse_left (F : Lin m p) (h : Regular F) (v : Vec m) :
    inverse F h (F v) = v := by
  apply h.injective
  rw [inverse_spec]
  exact F.range.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)

private theorem inverse_norm (F : Lin m p) (h : Regular F) (v : Vec p) :
    ‖inverse F h v‖ ≤ 16 * ‖v‖ := by
  refine (h (inverse F h v)).1.trans ?_
  rw [inverse_spec]
  exact mul_le_mul_of_nonneg_left (F.range.norm_starProjection_apply_le _) (by norm_num)

private def tail (b : OrthonormalBasis (Fin p) ℝ (Vec p)) (v : Vec p) (j : ℕ) : Vec p :=
  ∑ i : Fin p, (if j ≤ i.val then ⟪b i, v⟫ else 0) • b i

private theorem tail_sq (b : OrthonormalBasis (Fin p) ℝ (Vec p)) (v : Vec p) (j : ℕ) :
    ‖tail b v j‖ ^ 2 = ∑ i : Fin p, if j ≤ i.val then ⟪b i, v⟫ ^ 2 else 0 := by
  rw [← real_inner_self_eq_norm_sq, tail, b.orthonormal.inner_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [sq]

private theorem inverse_tail {F : Lin m p} (h : Regular F)
    {b : OrthonormalBasis (Fin p) ℝ (Vec p)} (ha : Aligned F b) (v : Vec p) (j : ℕ) :
    (∑ i : Fin m, if j ≤ i.val then (inverse F h v i) ^ 2 else 0) ≤
      16 ^ 2 * ∑ i : Fin p, if j ≤ i.val then ⟪b i, v⟫ ^ 2 else 0 := by
  have he (i : Fin m) (hi : j ≤ i.val) : inverse F h v i = inverse F h (tail b v j) i := by
    conv_lhs => rw [← b.sum_repr' v]
    let coord := (EuclideanSpace.projₗ i : Vec m →ₗ[ℝ] ℝ)
    change coord (inverse F h _) = coord (inverse F h _)
    simp only [tail, map_sum, map_smul]
    refine sum_congr rfl fun l _ => ?_
    split
    · rfl
    · obtain ⟨c, hc, hz⟩ := ha l (by omega)
      rw [← hc, inverse_left, show coord c = 0 from hz i (by omega), smul_zero, smul_zero]
  rw [← tail_sq, ← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (inverse_norm F h (tail b v j)) 2)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi; rw [he i hi]
  · exact sq_nonneg _

private theorem inverse_residual {F : Lin m p} (h : Regular F)
    {b : OrthonormalBasis (Fin p) ℝ (Vec p)} (ha : Aligned F b) (v : Vec p) :
    ‖v - F (inverse F h v)‖ ≤ ‖tail b v m‖ := by
  have he : v - tail b v m ∈ F.range := by
    nth_rw 1 [← b.sum_repr' v]
    rw [tail, ← sum_sub_distrib]
    refine F.range.sum_mem fun i _ => ?_
    split
    · rw [sub_self]; exact F.range.zero_mem
    · obtain ⟨c, hc, _⟩ := ha i (by omega)
      rw [zero_smul, sub_zero]
      exact F.range.smul_mem _ (LinearMap.mem_range.mpr ⟨c, hc⟩)
  have hp := F.range.starProjection_eq_self_iff.mpr he
  rw [map_sub] at hp
  have heq : v - F.range.starProjection v =
      tail b v m - F.range.starProjection (tail b v m) := by
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr hp.symm using 1
    abel
  rw [inverse_spec, heq, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

private def weight (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => s i ^ 2

private theorem sum_tails (s : ℕ → ℝ) (v : Fin m → ℝ) (hmp : m ≤ p) :
    (∑ i : Fin m, (s i * v i) ^ 2) =
      ∑ j ∈ range p, (weight s (j + 1) - weight s j) *
        ∑ i : Fin m, if j ≤ i.val then v i ^ 2 else 0 := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show {j ∈ range p | j ≤ i.val} = range (i.val + 1) by
    ext j; simp only [mem_filter, mem_range]; omega, ← sum_mul, sum_range_sub]
  simp [weight, mul_pow]

private theorem weighted_inverse {F : Lin m p} (h : Regular F)
    {b : OrthonormalBasis (Fin p) ℝ (Vec p)} (ha : Aligned F b) (hmp : m ≤ p)
    {s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hm : Monotone s) (v : Vec p) :
    weightedSq s (inverse F h v) ≤ 16 ^ 2 * ∑ i : Fin p, (s i * ⟪b i, v⟫) ^ 2 := by
  have hw (j) : 0 ≤ weight s (j + 1) - weight s j := by
    cases j with
    | zero => simp [weight, sq_nonneg]
    | succ j => exact sub_nonneg.mpr (pow_le_pow_left₀ (hs j) (hm (Nat.le_succ j)) 2)
  rw [weightedSq, sum_tails s _ hmp, sum_tails s _ (le_refl p), Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (16 ^ 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (inverse_tail h ha v j) (hw j)

structure Compression (B : Lin p n) (F : Lin m p) (s : ℕ → ℝ) (D : ℝ) (L : Lin p m) :
    Prop where
  norm : ∀ v, ‖L v‖ ≤ 16 * ‖v‖
  weighted : ∀ v, weightedSq s (L v) ≤ 16 ^ 2 * ‖B v‖ ^ 2
  projected : ∀ v, ‖F (L v)‖ ≤ ‖v‖
  residual : ∀ v, ‖v - F (L v)‖ ≤ D * ‖B v‖

private theorem compress (B : Lin p n) (T : Lin p n) (R : Rotation p)
    (hr : ∀ v, T (rot R v) = B v) {F : Lin m p} (hf : Regular F) (hmp : m ≤ p)
    (ha : Aligned F ((basis B).map (rot R))) (hD : 1 ≤ D) (hgap : 1 ≤ D * gains B m) :
    Compression T F (gains B) D (inverse F hf) := by
  let b := (basis B).map (rot R)
  have hs (i : ℕ) : 0 ≤ gains B i := B.singularValues_nonneg _
  have hm : Monotone (gains B) :=
    fun _ _ hij => B.singularValues_antitone (Nat.sub_le_sub_left hij _)
  have he (v : Vec p) : ‖T v‖ ^ 2 = ∑ i : Fin p, (gains B i * ⟪b i, v⟫) ^ 2 := by
    obtain ⟨x, rfl⟩ := (rot R).surjective v
    rw [hr, spectral_sum]
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]
  refine ⟨inverse_norm _ hf, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [he]
    exact weighted_inverse hf ha hmp hs hm v
  · rw [inverse_spec]
    exact F.range.norm_starProjection_apply_le _
  · have hd : 0 ≤ D := by linarith
    refine (inverse_residual hf ha v).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [tail_sq, mul_pow, he, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      have h₁ : 1 ≤ D * gains B i := hgap.trans (mul_le_mul_of_nonneg_left (hm hi) hd)
      rw [← mul_pow, ← mul_assoc, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₁)
    · positivity

/-! ### Compressing both parts of the signed witness -/

variable {r t : ℕ} {s : ℕ → ℝ} {B : Mat n p} {F : Lin m p} {L : Lin p m}

private def gram (v : Fin r → Vec p) : Mat p p :=
  ∑ j, vecMulVec (v j).ofLp (v j).ofLp

private theorem gram_exists {P : Mat p p} (hp : P.PosSemidef) :
    ∃ (r : ℕ) (v : Fin r → Vec p), P = gram v := by
  obtain ⟨r, v, he⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hp
  simp only [star_trivial] at he
  exact ⟨r, euclid ∘ v, he⟩

private theorem gram_pos (v : Fin r → Vec p) : (gram v).PosSemidef := by
  refine posSemidef_iff_eq_sum_vecMulVec.mpr ⟨r, fun j => (v j).ofLp, ?_⟩
  simp only [star_trivial, gram]

private theorem gram_diag (v : Fin r → Vec p) (i : Fin p) :
    gram v i i = ∑ j, (v j i) ^ 2 := by
  simp only [gram, Matrix.sum_apply, vecMulVec_apply, sq]

private theorem gram_trace (v : Fin r → Vec p) :
    (gram v).trace = ∑ j, ‖v j‖ ^ 2 := by
  simp only [trace, diag_apply, gram_diag, EuclideanSpace.real_norm_sq_eq]
  rw [sum_comm]

private theorem gram_energy (B : Mat n p) (v : Fin r → Vec p) :
    energy B (gram v) = ∑ j, ‖B.toEuclideanLin (v j)‖ ^ 2 := by
  rw [energy, gram, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  exact sum_congr rfl fun j _ => energy_rankOne B (v j).ofLp

private theorem gram_form (v : Fin r → Vec p) (x : Vec p) :
    form (gram v) x = ∑ j, ⟪v j, x⟫ ^ 2 := by
  simp only [form, gram, Matrix.sum_mulVec, dotProduct_sum, vecMulVec_mulVec, dotProduct_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm (v j).ofLp, sq]
  rfl

private theorem gram_weight (s : ℕ → ℝ) (v : Fin r → Vec m) :
    ∑ i : Fin m, s i ^ 2 * gram v i i = ∑ j, weightedSq s (v j) := by
  simp only [gram_diag, Finset.mul_sum, weightedSq, mul_pow]
  rw [sum_comm]

private theorem sum_products {a b : Fin r → ℝ} {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h₁ : ∑ j, a j ^ 2 ≤ A ^ 2) (h₂ : ∑ j, b j ^ 2 ≤ C ^ 2) :
    ∑ j, a j * b j ≤ A * C := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hc)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul h₁ h₂ (sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))

private theorem sum_abs (v : Vec p) : ∑ i, |v i| ≤ √p * ‖v‖ := by
  simpa only [one_mul] using sum_products (a := fun _ : Fin p => 1) (b := fun i => |v i|)
    (Real.sqrt_nonneg (p : ℝ)) (norm_nonneg v) (by simp)
    (by simp only [sq_abs, EuclideanSpace.real_norm_sq_eq, le_refl])

private theorem square_error (v w : Vec p) :
    ∑ i, |v i ^ 2 - w i ^ 2| ≤ ‖v - w‖ * ‖v + w‖ := by
  simp_rw [sq_sub_sq, abs_mul]
  rw [mul_comm ‖v - w‖]
  exact sum_products (norm_nonneg _) (norm_nonneg _)
    (by simp only [sq_abs, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, le_refl])
    (by simp only [sq_abs, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, le_refl])

private theorem diag_error (hc : Compression B.toEuclideanLin F s D L) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (v : Fin r → Vec p) (ht : (gram v).trace ≤ 28 * k)
    (he : energy B (gram v) ≤ 35 * u ^ 2 / 2) :
    ∑ i, |gram v i i - gram (F ∘ L ∘ v) i i| ≤ 60 * D * u * √k := by
  have h (j : Fin r) :
      ∑ i, |v j i ^ 2 - F (L (v j)) i ^ 2| ≤
        2 * D * (‖v j‖ * ‖B.toEuclideanLin (v j)‖) := by
    refine (square_error _ _).trans ?_
    have ha : ‖v j + F (L (v j))‖ ≤ 2 * ‖v j‖ :=
      (norm_add_le _ _).trans (by linarith only [hc.projected (v j)])
    refine (mul_le_mul (hc.residual _) ha (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  simp only [gram_diag, Function.comp_apply, ← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_products (a := fun j => ‖v j‖)
    (b := fun j => ‖B.toEuclideanLin (v j)‖) (show 0 ≤ 6 * √k by positivity)
    (show 0 ≤ 5 * u by positivity) ?_ ?_) (by positivity : 0 ≤ 2 * D)).trans_eq (by ring)
  · rw [← gram_trace, mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [← gram_energy]
    nlinarith [sq_nonneg u]

private theorem trace_bound (hc : Compression B.toEuclideanLin F s D L)
    (v : Fin r → Vec p) :
    (gram (L ∘ v)).trace ≤ 16 ^ 2 * (gram v).trace := by
  rw [gram_trace, gram_trace, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc.norm _) 2

private theorem weight_bound (hc : Compression B.toEuclideanLin F s D L)
    (v : Fin r → Vec p) :
    ∑ i : Fin m, s i ^ 2 * gram (L ∘ v) i i ≤ 16 ^ 2 * energy B (gram v) := by
  rw [gram_weight, gram_energy, Finset.mul_sum]
  exact sum_le_sum fun j _ => hc.weighted _

private theorem adjoint_bound (hc : Compression B.toEuclideanLin F s D L) (v : Vec m) :
    ‖L.adjoint v‖ ≤ 16 * ‖v‖ := by
  rcases (norm_nonneg (L.adjoint v)).eq_or_lt with h | h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_right _ h
  rw [← real_inner_self_eq_norm_mul_norm, LinearMap.adjoint_inner_left]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hc.norm _) (norm_nonneg v)).trans_eq (by ring))

private theorem gram_negative (hc : Compression B.toEuclideanLin F s D L)
    {v : Fin r → Vec p}
    (hop : ∀ z, z ⬝ᵥ gram v *ᵥ z ≤ 4 * k / (p + 1) * ScaledNewton.normSq z) (x : Vec m) :
    form (gram (L ∘ v)) x ≤ 4 * k / (p + 1) * (16 * ‖x‖) ^ 2 := by
  have he : form (gram (L ∘ v)) x = form (gram v) (L.adjoint x) := by
    simp only [gram_form, Function.comp_apply, LinearMap.adjoint_inner_right]
  have h := hop (L.adjoint x).ofLp
  rw [normSq_euclid] at h
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (adjoint_bound hc x) 2) (by positivity))

private def coeff (k : ℕ) (L : Lin p m) (v : Vec p) := (√k)⁻¹ • L v

private def part (k : ℕ) (L : Lin p m) (v : Fin r → Vec p) :=
  (√p * √k)⁻¹ • gram (L ∘ v)

private theorem coeff_bounds (hc : Compression B.toEuclideanLin F s D L) (hf : Regular F)
    (hk : 0 < k) (hu : 0 ≤ u) (hD : 0 ≤ D) (hsmall : 128 * D * u ≤ √k)
    {v : Vec p} (hl : (k : ℝ) / 8 ≤ ‖v‖ ^ 2) (hh : ‖v‖ ^ 2 ≤ 392 * k)
    (he : ‖B.toEuclideanLin v‖ ^ 2 ≤ 245 * u ^ 2) :
    1 / 128 ≤ ‖coeff k L v‖ ∧ ‖coeff k L v‖ ≤ 320 ∧
      weightedSq s (coeff k L v) ≤ 65536 * u ^ 2 / k := by
  have hk' : 0 < √k := by positivity
  have h₁ : √k / 4 ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ : ‖v‖ ≤ 20 * √k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₃ : ‖B.toEuclideanLin v‖ ≤ 16 * u :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg u]) (by positivity)
  have h₄ := (hc.residual v).trans (mul_le_mul_of_nonneg_left h₃ hD)
  rw [coeff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_inv_mul_iff₀ hk']
    linarith only [h₁, h₄, hsmall, norm_sub_norm_le v (F (L v)), (hf (L v)).2]
  · rw [inv_mul_le_iff₀ hk']
    linarith only [h₂, hc.norm v]
  · have hscale : weightedSq s ((√k)⁻¹ • L v) = (k : ℝ)⁻¹ * weightedSq s (L v) := by
      simp only [weightedSq, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg k), Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hscale, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc.weighted v, he, sq_nonneg u])
      (by positivity)

private theorem part_pos (k : ℕ) (L : Lin p m) (v : Fin r → Vec p) :
    (part k L v).PosSemidef := (gram_pos _).smul (by positivity)

private theorem part_bounds (hc : Compression B.toEuclideanLin F s D L)
    (hp : 0 < p) (hk : 0 < k) {v : Fin r → Vec p} {w : Fin t → Vec p}
    (ht : (gram v + gram w).trace ≤ 28 * k) (he : energy B (gram v + gram w) ≤ 35 * u ^ 2 / 2) :
    (part k L v + part k L w).trace ≤ 7168 * √k / √p ∧
      (∑ i : Fin m, s i ^ 2 * (part k L v + part k L w) i i) ≤
        4480 * u ^ 2 / (√p * √k) := by
  rw [trace_add] at ht
  have he' : energy B (gram v) + energy B (gram w) ≤ 35 * u ^ 2 / 2 := by
    simpa only [energy, Matrix.mul_add, Matrix.add_mul, trace_add] using he
  rw [part, part, ← smul_add, trace_smul, smul_eq_mul, trace_add]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity), show √p * √k * (7168 * √k / √p) = 7168 * k by
      field_simp; rw [Real.sq_sqrt (by positivity)]]
    linarith only [trace_bound hc v, trace_bound hc w, ht]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    simp_rw [mul_left_comm (s _ ^ 2) (√p * √k)⁻¹, mul_add]
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [weight_bound hc v, weight_bound hc w, he'])
      (by positivity)

private theorem form_smul (c : ℝ) (P : Mat m m) (z : Vec m) :
    form (c • P) z = c * form P z := by
  rw [form, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

private theorem part_negative (hc : Compression B.toEuclideanLin F s D L)
    (hp : 0 < p) (hk : 0 < k) {w : Fin t → Vec p}
    (hop : ∀ z, z ⬝ᵥ gram w *ᵥ z ≤ 4 * k / (p + 1) * ScaledNewton.normSq z) (z : Vec m) :
    form (part k L w) z ≤ 1024 * √k / (√p * (p + 1)) * ‖z‖ ^ 2 := by
  rw [part, form_smul]
  refine (mul_le_mul_of_nonneg_left (gram_negative hc hop z)
    (by positivity : 0 ≤ (√p * √k)⁻¹)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private def sample (G : Fin p → Vec m) : Lin m p := (√p)⁻¹ • (channel G).toLinearMap

private def signedRows (x : Word p) (G : Fin p → Vec m) := fun i => sign (x i) • G i

variable {G : Fin p → Vec m}

private theorem sample_apply (hp : 0 < p) (G : Fin p → Vec m) (v : Vec m) (i : Fin p) :
    ⟪v, G i⟫ = √p * sample G v i := by
  change _ = √p * ((√p)⁻¹ * ⟪v, G i⟫)
  rw [mul_inv_cancel_left₀ (by positivity)]

private theorem signed_norm (hp : 0 < p) (hg : Regular (sample G)) (x : Word p) (v : Vec m) :
    ‖channel (signedRows x G) v‖ ≤ 16 * √p * ‖v‖ := by
  have he : ‖channel (signedRows x G) v‖ = ‖channel G v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    change ⟪v, sign (x i) • G i⟫ ^ 2 = ⟪v, G i⟫ ^ 2
    rw [real_inner_smul_right, mul_pow, sign_sq, one_mul]
  have h := (hg v).2
  change ‖(√p)⁻¹ • channel G v‖ ≤ _ at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h
  rw [he]
  exact h.trans_eq (by ring)

private theorem part_eval (hp : 0 < p) (hk : 0 < k) (G : Fin p → Vec m)
    (x : Word p) (v : Fin r → Vec p) (L : Lin p m) (i : Fin p) :
    form (part k L v) (signedRows x G i) =
      √p / √k * gram (sample G ∘ L ∘ v) i i := by
  rw [part, form_smul, gram_form, gram_diag]
  simp only [signedRows, real_inner_smul_right, Function.comp_apply, mul_pow, sign_sq, one_mul]
  simp_rw [sample_apply hp G, mul_pow]
  rw [← Finset.mul_sum]
  field_simp

private theorem coeff_eval (hp : 0 < p) (G : Fin p → Vec m)
    (x : Word p) (v : Vec p) (L : Lin p m) (i : Fin p) :
    ⟪coeff k L v, signedRows x G i⟫ =
      √p / √k * (sign (x i) * sample G (L v) i) := by
  rw [coeff, signedRows, real_inner_smul_left, real_inner_smul_right, sample_apply hp]
  ring

private theorem diag_difference {a b d a' b' d' : ℝ} {x : Bool}
    (h : a - b = sign x * d) :
    |a' - b' - sign x * d'| ≤ |a - a'| + |b - b'| + |d - d'| := by
  rw [show a' - b' - sign x * d' = ((b - b') - (a - a')) + sign x * (d - d') by
    linarith only [h]]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [add_comm]
    exact abs_sub _ _
  · rw [abs_mul, show |sign x| = 1 by cases x <;> norm_num [sign], one_mul]

private theorem mean_error (hc : Compression B.toEuclideanLin F s D L)
    (hkp : k ≤ p) (hu : 0 ≤ u) (hD : 0 ≤ D) {x : Word p} {d : Vec p}
    {v : Fin r → Vec p} {w : Fin t → Vec p}
    (hd : ∀ i, (gram v - gram w) i i = sign (x i) * d i)
    (he : ‖B.toEuclideanLin d‖ ^ 2 ≤ 245 * u ^ 2)
    (ht : (gram v + gram w).trace ≤ 28 * k) (hE : energy B (gram v + gram w) ≤ 35 * u ^ 2 / 2) :
    ∑ i, |gram (F ∘ L ∘ v) i i - gram (F ∘ L ∘ w) i i - sign (x i) * F (L d) i| ≤
      256 * D * u * √p := by
  rw [trace_add] at ht
  have hE' : energy B (gram v) + energy B (gram w) ≤ 35 * u ^ 2 / 2 := by
    simpa only [energy, Matrix.mul_add, Matrix.add_mul, trace_add] using hE
  have h₁ := diag_error (k := k) hc hD hu v
    (by linarith only [ht, (gram_pos w).trace_nonneg])
    (by linarith only [hE', energy_nonneg B (gram_pos w)])
  have h₂ := diag_error (k := k) hc hD hu w
    (by linarith only [ht, (gram_pos v).trace_nonneg])
    (by linarith only [hE', energy_nonneg B (gram_pos v)])
  have h₃ := (sum_abs (d - F (L d))).trans (mul_le_mul_of_nonneg_left
    ((hc.residual d).trans (mul_le_mul_of_nonneg_left
      (show ‖B.toEuclideanLin d‖ ≤ 16 * u by
        exact le_of_sq_le_sq (by nlinarith [sq_nonneg u]) (by positivity)) hD))
    (Real.sqrt_nonneg _))
  refine (sum_le_sum fun i _ => diag_difference (a := gram v i i) (b := gram w i i)
    (d := d i) (hd i)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkp))
    (show 0 ≤ D * u by positivity)
  linarith only [h, show 0 ≤ D * u * √p by positivity]

private theorem row_error (hc : Compression B.toEuclideanLin (sample G) s D L)
    (hk : 0 < k) (hkp : k ≤ p) (hu : 0 ≤ u) (hD : 0 ≤ D) {x : Word p} {d : Vec p}
    {v : Fin r → Vec p} {w : Fin t → Vec p}
    (hd : ∀ i, (gram v - gram w) i i = sign (x i) * d i)
    (he : ‖B.toEuclideanLin d‖ ^ 2 ≤ 245 * u ^ 2)
    (ht : (gram v + gram w).trace ≤ 28 * k) (hE : energy B (gram v + gram w) ≤ 35 * u ^ 2 / 2) :
    ∑ i, |form (part k L v - part k L w) (signedRows x G i) -
      ⟪coeff k L d, signedRows x G i⟫| ≤ p * (256 * D * u / √k) := by
  have hp := hk.trans_le hkp
  have hs : 0 ≤ √p / √k := by positivity
  have hf (P N : Mat m m) (z : Vec m) : form (P - N) z = form P z - form N z := by
    rw [form, sub_mulVec, dotProduct_sub]; rfl
  simp only [hf, part_eval hp hk, coeff_eval hp, ← mul_sub, abs_mul, abs_of_nonneg hs]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mean_error hc hkp hu hD hd he ht hE) hs).trans_eq ?_
  rw [show √p / √k * (256 * D * u * √p) = √p ^ 2 * (256 * D * u / √k) by ring,
    Real.sq_sqrt (by positivity)]

/-- A signed witness for an aligned channel gives a single simultaneous
independent-row test, not an intersection of tests with unrelated witnesses. -/
private theorem rowTest_of_compression (hc : Compression B.toEuclideanLin (sample G) s D L)
    (hg : Regular (sample G)) (hk : 0 < k) (hkp : k ≤ p) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hsmall : 128 * D * u ≤ √k) {x : Word p} (hw : Witness B x k u) :
    signedRows x G ∈ rowTest p m k s D u := by
  obtain ⟨d, P, N, hP, hN, hd, hl, hh, he, ht, hE, hop⟩ := hw
  obtain ⟨r, v, rfl⟩ := gram_exists hP
  obtain ⟨t, w, rfl⟩ := gram_exists hN
  have hp := hk.trans_le hkp
  obtain ⟨hb, hb', hb''⟩ := coeff_bounds hc hg hk hu hD hsmall hl hh he
  obtain ⟨ht', hE'⟩ := part_bounds hc hp hk ht hE
  exact ⟨signed_norm hp hg x, coeff k L (euclid d), part k L v, part k L w,
    part_pos _ _ _, part_pos _ _ _, hb, hb', hb'', ht', hE', part_negative hc hp hk hop,
    row_error hc hk hkp hu hD (x := x) (d := euclid d) hd he ht hE⟩

/-! ### The independent rectangular Gaussian sample -/

open Real (exp)

private theorem upper_cost (hp : 0 < p) (hmp : m ≤ p) :
    5 ^ m * (exp (-((8 * √p) ^ 2) / 4) * √2 ^ p) ≤ 1 / 8 := by
  rw [mul_pow, Real.sq_sqrt (by positivity),
    show -((8 : ℝ) ^ 2 * p) / 4 = p * (-16 : ℝ) by ring, Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hmp)
    (by positivity)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) ?_ p).trans
    (pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) hp.ne')
  have he : 81 ≤ exp 16 := by
    rw [show (16 : ℝ) = (2 : ℕ) * (8 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [Real.add_one_le_exp 8]
  rw [Real.exp_neg]
  field_simp
  linarith [show √2 ≤ 2 by norm_num [Real.sqrt_le_iff]]

private theorem lower_cost (hm : 0 < m) (hmp : 100 * m ≤ p) :
    (1 + 2 / (1 / 256)) ^ m * (exp (p / 2) * (2 * (1 / 16)) ^ p) ≤ 1 / 4 := by
  have h : (1 + 2 / (1 / 256) : ℝ) ^ m ≤ 2 ^ p := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num :
      (1 + 2 / (1 / 256) : ℝ) ≤ 2 ^ 10) m).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [show (p : ℝ) / 2 = p * (1 / 2 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow, ← mul_pow]
  have h' : 2 * (exp (1 / 2) * (2 * (1 / 16))) ≤ 3 / 4 := by
    linarith [Real.exp_one_lt_three, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)]
  refine (pow_le_pow_left₀ (by positivity) h' _).trans ?_
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 5 ≤ p by omega)).trans
    (by norm_num)

private theorem regular_probability (hm : 0 < m) (hmp : 100 * m ≤ p) :
    1 / 2 ≤ (rows p m).real {G | Regular (sample G)} := by
  have hp : 0 < p := by omega
  have hu := GaussianTails.operator_upper p m (show 0 ≤ 8 * √p by positivity)
  have hl := GaussianTails.singular_lower p (show m - 1 < m by omega)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 256)
    (by positivity : 0 ≤ 8 * √p) (by linarith)
  have hb := (measureReal_union_le _ _).trans (add_le_add hu hl)
  have ht := (measureReal_union_le {G | Regular (sample G)} _).trans (add_le_add le_rfl hb)
  have htop := (probReal_univ (μ := rows p m)).ge
  have hsum := htop.trans ((measureReal_mono (by
    intro G _
    rcases lt_or_ge (2 * (8 * √p)) ‖channel G‖ with h | h
    · exact Or.inr (Or.inl h)
    rcases le_or_gt ((channel G).toLinearMap.singularValues (m - 1)) (√p * (1 / 16)) with g | g
    · exact Or.inr (Or.inr g)
    left
    intro v
    have h₁ := (mul_le_mul_of_nonneg_right g.le (norm_nonneg v)).trans
      (smallest_gain (channel G).toLinearMap v)
    have h₂ := ((channel G).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    change ‖v‖ ≤ 16 * ‖(√p)⁻¹ • channel G v‖ ∧ ‖(√p)⁻¹ • channel G v‖ ≤ 16 * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm (16 : ℝ),
      le_inv_mul_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    simp only [ContinuousLinearMap.coe_coe] at h₁
    constructor <;> linarith only [h₁, h₂])).trans ht)
  linarith only [hsum, upper_cost hp (show m ≤ p by omega), lower_cost hm hmp]

private def turn (Q : Rotation p) (G : Fin p → Vec m) :=
  Signed.columns (rot Q ∘ Signed.columns G)

private theorem channel_columns (G : Fin p → Vec m) (v : Vec m) :
    channel G v = ∑ j, v j • Signed.columns G j := by
  ext i
  change ⟪v, G i⟫ =
    (EuclideanSpace.projₗ i : Vec p →ₗ[ℝ] ℝ) (∑ j, v j • Signed.columns G j)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, map_sum]
  refine sum_congr rfl fun j _ => ?_
  exact mul_comm (G i j) (v j)

private theorem sample_turn (Q : Rotation p) (G : Fin p → Vec m) (v : Vec m) :
    sample (turn Q G) v = rot Q (sample G v) := by
  change (√p)⁻¹ • channel (turn Q G) v = rot Q ((√p)⁻¹ • channel G v)
  rw [map_smul, channel_columns, channel_columns, map_sum]
  refine congrArg ((√p)⁻¹ • ·) (sum_congr rfl fun j _ => ?_)
  rw [map_smul]
  rfl

private theorem turn_regular (Q : Rotation p) (hg : Regular (sample G)) :
    Regular (sample (turn Q G)) := by
  intro v
  rw [sample_turn, LinearIsometryEquiv.norm_map]
  exact hg v

private theorem signed_law (x : Word p) :
    MeasurePreserving (signedRows x) (rows p m) (rows p m) := by
  refine measurePreserving_pi (fun _ : Fin p => stdGaussian (Vec m))
    (fun _ => stdGaussian (Vec m)) (f := fun i v => sign (x i) • v) fun i => ?_
  cases x i <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
  · exact ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  · exact MeasurePreserving.id _

private theorem turn_law (hmp : m ≤ p) (Q : Rotation p) :
    MeasurePreserving (turn Q) (rows p m) (rows p m) := by
  have h := Signed.columns_preserving hmp
  have hm : Measurable (Signed.columns (n := m) (p := p)) := by
    unfold Signed.columns euclid; fun_prop
  have h' : MeasurePreserving Signed.columns (rows m p) (rows p m) := by
    refine ⟨hm, ?_⟩
    rw [← h.map_eq, Measure.map_map hm h.measurable]
    exact Measure.map_id
  exact h'.comp ((GaussianTails.rotated_rows Q).comp h)

private theorem measurable_turn :
    Measurable (fun z : (Fin p → Vec m) × Rotation p => turn z.2 z.1) := by
  have hc : Measurable (Signed.columns (n := m) (p := p)) := by
    unfold Signed.columns euclid; fun_prop
  have hg : Measurable (Signed.columns (n := p) (p := m)) := by
    unfold Signed.columns euclid; fun_prop
  exact hc.comp (Measurable.of_eval fun j =>
    GaussianTails.measurable_rot_apply (Ω := (Fin p → Vec m) × Rotation p)
      (q := Prod.snd) (v := fun z => Signed.columns z.1 j)
      measurable_snd ((measurable_pi_apply j).comp (hg.comp measurable_fst)))

private theorem average_test (x : Word p) (hm : 0 < m) (hmp : 100 * m ≤ p)
    {R : Set (Fin p → Vec m)} (hr : MeasurableSet R) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ G, Regular (sample G) →
      b ≤ (rotations p).real {Q | signedRows x (turn Q G) ∈ R}) :
    b ≤ 2 * (rows p m).real R := by
  let E := {z : (Fin p → Vec m) × Rotation p | signedRows x (turn z.2 z.1) ∈ R}
  have he : MeasurableSet E := hr.preimage ((signed_law x).measurable.comp measurable_turn)
  have ht := GaussianTails.tube_inter (μ := rows p m) (ν := rotations p)
    he Set.univ (b := (rows p m).real R) fun Q =>
      ((signed_law x).comp (turn_law (by omega : m ≤ p) Q)).measureReal_preimage
        hr.nullMeasurableSet |>.le
  rw [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul] at ht
  have hi := Measure.integrable_measure_prodMk_left he
    (measure_ne_top ((rows p m).prod (rotations p)) E)
  have hl := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) hi b
  have hg := (regular_probability hm hmp).trans (measureReal_mono
    (s₂ := {G | b ≤ (rotations p).real (Prod.mk G ⁻¹' E)}) fun G hG => h G hG)
  have hs := (mul_le_mul_of_nonneg_left hg hb).trans hl
  have heq : (∫ G, (rotations p).real (Prod.mk G ⁻¹' E) ∂rows p m) =
      ((rows p m).prod (rotations p)).real E := by
    simp only [measureReal_def]
    rw [integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _), Measure.prod_apply he]
  rw [heq] at hs
  linarith only [hs, ht]

end Embedding

open MimoAllSNR.Tail.Shifted.Embedding in
/-- Fixed-channel Gaussian embedding of `paper/paper.tex` §5 with the two signed
parts of `cubic` §4. No conditioning on a selected QR or singular frame:
the alignment is fixed separately in each regular Gaussian fiber. -/
theorem rotation_le (H : Fin n → Vec p) (x : Word p) {m k : ℕ} {u D : ℝ}
    (hm : 0 < m) (hmp : 100 * m ≤ p) (hk : 0 < k) (hkp : k ≤ p)
    (hu : 0 ≤ u) (hD : 1 ≤ D)
    (hgap : 1 ≤ D * (normalizedChannel H).toEuclideanLin.singularValues (p - 1 - m))
    (hsmall : 128 * D * u ≤ √k) :
    (rotations p).real {Q | Witness (normalizedChannel (rot Q ∘ H)) x k u} ≤
      2 * (rows p m).real (rowTest p m k
        (fun i => (normalizedChannel H).toEuclideanLin.singularValues (p - 1 - i)) D u) := by
  let B := (normalizedChannel H).toEuclideanLin
  let T := fun Q => (normalizedChannel (rot Q ∘ H)).toEuclideanLin
  have hr (Q : Rotation p) (v : Vec p) : T Q (rot Q v) = B v := by
    unfold T B
    rw [normalizedChannel_apply, normalizedChannel_apply]
    congr 1
    ext i
    exact (rot Q).inner_map_map v (H i)
  refine average_test x hm hmp (measurable_rowTest _ _ _ _ _ _) measureReal_nonneg ?_
  intro G hg
  have hm' : m ≤ p := by omega
  obtain ⟨P, hP⟩ := align_flag (basis B) hm' hg
  rw [measureReal_def, ← measure_preimage_mul (rotations p) P]
  refine measureReal_mono ?_
  intro Q hQ
  have ha := rotate_flag (Q := Q) hP (sample_turn Q G)
  have hf := turn_regular Q hg
  have hc := compress B (T (P * Q)) (P * Q) (hr _) hf hm' ha hD hgap
  exact rowTest_of_compression hc hf hk hkp hu (zero_le_one.trans hD) hsmall hQ

end MimoAllSNR.Tail.Shifted
