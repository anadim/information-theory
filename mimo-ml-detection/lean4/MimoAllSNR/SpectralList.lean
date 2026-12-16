import MimoAllSNR.LineSweep
import MimoAllSNR.GaussianTails

/-! Deterministic spectral list search (`paper/paper.tex`, §§2–4). The exact
rule is an instance of a search with a supplied weak space and center.
The latter allows nonzero cross terms between the two channel images. -/

noncomputable section

open Finset
open scoped Real RealInnerProductSpace Classical
open MimoAllSNR.Tail

namespace MimoAllSNR.Spectral

variable {n : ℕ}

abbrev Map (n : ℕ) := Vec n →L[ℝ] Vec n

def roundWord (z : Vec n) : Word n := rounding z

theorem signal_norm (x : Word n) : ‖signal x‖ = √n := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp

theorem inner_eq (v w : Vec n) : ⟪v, w⟫ = ∑ i, v i * w i := by
  simp [PiLp.inner_apply, mul_comm]

theorem round_mul (t : ℝ) : sign (decide (0 ≤ t)) * t = |t| := by
  by_cases h : 0 ≤ t
  · simp [sign, h, abs_of_nonneg h]
  · simp [sign, h, abs_of_neg (lt_of_not_ge h)]

theorem round_inner (z : Vec n) : ⟪signal (roundWord z), z⟫ = ∑ i, |z i| := by
  simp [inner_eq, roundWord, rounding, round_mul]

def meanSq (z : Vec n) := ‖z‖ ^ 2 / n

def mask (z : Vec n) : Word n := rounding (fun i => (z i) ^ 2 - meanSq z)

def centered (s : Word n) (i : Fin n) : ℝ :=
  sign (s i) - (∑ j, sign (s j)) / n

def diag (s : Word n) : Vec n →ₗ[ℝ] Vec n where
  toFun v := WithLp.toLp 2 (fun i => centered s i * v i)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

def spread (z : Vec n) := ∑ i, |z i ^ 2 - meanSq z|

theorem centered_sum (s : Word n) : ∑ i, centered s i = 0 := by
  by_cases hn : n = 0
  · subst n; simp
  simp [centered, sum_sub_distrib, hn, mul_div_cancel₀]

theorem centered_abs (s : Word n) (i : Fin n) : |centered s i| ≤ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h (j : Fin n) : |sign (s j)| = 1 := by cases s j <;> simp [sign]
  have hs : |∑ j, sign (s j)| ≤ (n : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans_eq (by simp [h])
  refine (abs_sub _ _).trans ?_
  rw [h, abs_div, abs_of_pos hn]
  linarith [(div_le_iff₀ hn).mpr (show |∑ j, sign (s j)| ≤ 1 * n by simpa)]

theorem diag_symmetric (s : Word n) : (diag s).IsSymmetric := by
  intro x y
  rw [inner_eq, inner_eq]
  refine sum_congr rfl fun i _ => ?_
  change centered s i * x i * y i = x i * (centered s i * y i)
  ring

theorem diag_norm (s : Word n) (v : Vec n) : ‖diag s v‖ ≤ 2 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change (centered s i * v i) ^ 2 ≤ _
  rw [mul_pow, ← sq_abs (centered s i)]
  gcongr
  exact centered_abs _ _

theorem diag_quad (s : Word n) (v : Vec n) :
    ⟪diag s v, v⟫ = ∑ i, centered s i * v i ^ 2 := by
  rw [inner_eq]
  refine sum_congr rfl fun i _ => ?_
  change centered s i * v i * v i = _
  ring

theorem binary_quad (s x : Word n) : ⟪diag s (signal x), signal x⟫ = 0 := by
  simp [diag_quad, centered_sum]

theorem mask_quad (z : Vec n) : ⟪diag (mask z) z, z⟫ = spread z := by
  have h : spread z = ∑ i, sign (mask z i) * (z i ^ 2 - meanSq z) := by
    simp only [spread, mask, rounding, round_mul]
  rw [h, diag_quad]
  simp only [centered, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
    ← EuclideanSpace.real_norm_sq_eq, meanSq]
  ring

theorem spread_controls_rounding (z : Vec n) :
    ‖z - √(meanSq z) • signal (roundWord z)‖ ^ 2 ≤ spread z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  let a := √(meanSq z)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : a ^ 2 = meanSq z := Real.sq_sqrt (by unfold meanSq; positivity)
  change (z i - a * sign (decide (0 ≤ z i))) ^ 2 ≤ |z i ^ 2 - meanSq z|
  have h : (z i - a * sign (decide (0 ≤ z i))) ^ 2 = (|z i| - a) ^ 2 := by
    by_cases hi : 0 ≤ z i
    · simp [sign, hi, abs_of_nonneg hi]
    · simp [sign, hi, abs_of_neg (lt_of_not_ge hi)]; ring
  rw [h, ← hsq, ← sq_abs (z i), sq_sub_sq, abs_mul, abs_of_nonneg
    (show 0 ≤ |z i| + a by positivity), ← sq_abs (|z i| - a), sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [abs_nonneg (z i)]))
    (abs_nonneg _)

variable (W : Submodule ℝ (Vec n))

/-- Homogeneous form of separation from spans of two binary vectors. -/
def Separated (δ : ℝ) : Prop :=
  ∀ u ∈ W, ∀ (x y : Word n) (a : ℝ),
    3 * δ * ‖u‖ ≤ ‖u - (signal x - a • signal y)‖

theorem spread_lower {δ H E : ℝ} (hsep : Separated W δ) (hδ : 0 ≤ δ)
    (hH : 0 ≤ H) (hsize : (1 + 3 * δ) * E ≤ 2 * δ * H)
    (x : Word n) (z : Vec n) (hfar : H ≤ ‖signal x - z‖)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    (δ * H) ^ 2 ≤ spread z := by
  let u := W.starProjection (signal x - z)
  let y := √(meanSq z) • signal (roundWord z)
  have h1 := hsep u (W.starProjection_apply_mem _) x (roundWord z) (√(meanSq z))
  have h2 : ‖u - (signal x - y)‖ ≤ E + ‖z - y‖ := by
    rw [show u - (signal x - y) = -(signal x - z - u) - (z - y) by abel]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rwa [norm_neg]
  have h3 : H - E ≤ ‖u‖ := by linarith [norm_sub_norm_le (signal x - z) u]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3 * δ by positivity)
  have h5 : δ * H ≤ ‖z - y‖ := by linarith only [hsize, h1.trans h2, h4]
  exact (pow_le_pow_left₀ (by positivity) h5 2).trans (spread_controls_rounding z)

def compression (s : Word n) : W →ₗ[ℝ] W :=
  W.orthogonalProjectionOnto.toLinearMap.comp ((diag s).comp W.subtype)

theorem compression_symmetric (s : Word n) : (compression W s).IsSymmetric := by
  intro u v
  change ⟪W.orthogonalProjectionOnto (diag s u), v⟫ =
    ⟪u, W.orthogonalProjectionOnto (diag s v)⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact diag_symmetric s _ _

/-! ### Measurable choice of a diagonalizing frame

The arbitrary eigenbasis of the spectral theorem need not be a Borel
function of the matrix. Freeze one coordinate at a time at its minimum on
the remaining compact fiber. Only projections of *closed* sets with a
compact second factor are used. This also handles repeated eigenvalues. -/

private theorem compact_coordinates {X Y ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [CompactSpace Y] [Fintype ι]
    (F : Set (X × Y)) (hF : IsClosed F) (c : ι → Y → ℝ) (hc : ∀ i, Continuous (c i))
    (I : Finset ι) :
    ∃ g : X → ι → ℝ, Measurable g ∧ ∀ x, (∃ y, (x, y) ∈ F) →
      ∃ y, (x, y) ∈ F ∧ ∀ i ∈ I, g x i = c i y := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, measurable_const, fun x h => by simpa using h⟩
  | @insert i I hi ih =>
    obtain ⟨g, hg, hu⟩ := ih
    let E := {p : (X × (ι → ℝ)) × Y | (p.1.1, p.2) ∈ F ∧
      ∀ j ∈ I, p.1.2 j = c j p.2}
    have hE : IsClosed E := by
      simp only [E, Set.ofPred_and, Set.ofPred_forall]
      exact (hF.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (by fun_prop) ((hc j).comp continuous_snd))
    let A := Prod.fst '' F
    have ha : MeasurableSet A := (isClosedMap_fst_of_compactSpace F hF).measurableSet
    have hm (x : X) (hx : x ∈ A) :
        ∃ y, ((x, g x), y) ∈ E ∧ ∀ z, ((x, g x), z) ∈ E → c i y ≤ c i z := by
      obtain ⟨⟨_, z⟩, hz, rfl⟩ := hx
      obtain ⟨y, hy, hy'⟩ := hu _ ⟨z, hz⟩
      exact (hE.preimage (continuous_const.prodMk continuous_id)).isCompact.exists_isMinOn
        ⟨y, hy, hy'⟩ (hc i).continuousOn
    let f := fun x => if h : x ∈ A then c i (hm x h).choose else 0
    have hf : Measurable f := by
      refine measurable_of_Iic fun t => ?_
      let B := E ∩ {p | c i p.2 ≤ t}
      have hb : IsClosed B :=
        hE.inter (isClosed_le ((hc i).comp continuous_snd) continuous_const)
      have he : f ⁻¹' Set.Iic t =
          (fun x => (x, g x)) ⁻¹' (Prod.fst '' B) ∪ (Aᶜ ∩ {x | (0 : ℝ) ≤ t}) := by
        ext x
        change f x ≤ t ↔ _
        constructor
        · intro hx
          by_cases h : x ∈ A
          · rw [show f x = _ from dite_eq_left h] at hx
            exact Or.inl ⟨((x, g x), (hm x h).choose), ⟨(hm x h).choose_spec.1, hx⟩, rfl⟩
          · exact Or.inr ⟨h, by simpa [f, h] using hx⟩
        · rintro (h | ⟨h, ht⟩)
          · obtain ⟨⟨u, y⟩, ⟨hy, ht⟩, he⟩ := h
            change u = (x, g x) at he
            subst u
            have hx : x ∈ A := ⟨(x, y), hy.1, rfl⟩
            rw [show f x = _ from dite_eq_left hx]
            exact ((hm x hx).choose_spec.2 y hy).trans ht
          · rw [show f x = 0 from dite_eq_right h]
            exact ht
      rw [he]
      exact (((isClosedMap_fst_of_compactSpace B hb).measurableSet).preimage
        (measurable_id.prodMk hg)).union (ha.compl.inter (MeasurableSet.const _))
    refine ⟨fun x j => if j = i then f x else g x j, measurable_pi_iff.mpr fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · simpa [hj] using hf
      · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp hg
    intro x hx
    obtain ⟨z, hz⟩ := hx
    have h : x ∈ A := ⟨(x, z), hz, rfl⟩
    refine ⟨_, (hm x h).choose_spec.1.1, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · simp [f, h]
    · have hji : j ≠ i := by rintro rfl; contradiction
      simpa only [ite_eq_right hji] using (hm x h).choose_spec.1.2 j hj

def IsFrame (P T : Map n) {d : ℕ} (b : Fin d → Vec n) : Prop :=
  Orthonormal ℝ b ∧ (∀ i, P (b i) = b i) ∧
    ∀ i, P (T (b i)) = ⟪T (b i), b i⟫ • b i

set_option maxHeartbeats 800000 in
private theorem frame_choice (n d : ℕ) :
    ∃ f : Map n × Map n → Fin d → Vec n, Measurable f ∧
      ∀ x, (∃ b : Fin d → Vec n, IsFrame x.1 x.2 b) → IsFrame x.1 x.2 (f x) := by
  let K := Metric.closedBall (0 : Fin d → Vec n) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := {p : (Map n × Map n) × K | IsFrame p.1.1 p.1.2 p.2.val}
  have hF : IsClosed F := by
    have hv (i : Fin d) : Continuous fun p : (Map n × Map n) × K => p.2.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have ht (i : Fin d) : Continuous fun p : (Map n × Map n) × K => p.1.2 (p.2.val i) :=
      continuous_fst.snd.clm_apply (hv i)
    simp only [F, IsFrame, Orthonormal, Pairwise, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_eq (hv i).norm continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((hv i).inner (hv j)) continuous_const
    · exact isClosed_iInter fun i => isClosed_eq (continuous_fst.fst.clm_apply (hv i)) (hv i)
    · exact isClosed_iInter fun i => isClosed_eq (continuous_fst.fst.clm_apply (ht i))
        (((ht i).inner (𝕜 := ℝ) (hv i)).smul (hv i))
  have hc (ij : Fin d × Fin n) : Continuous (fun b : K => b.val ij.1 ij.2) :=
    (show Continuous (fun v : Vec n => v ij.2) by fun_prop).comp
      ((continuous_apply ij.1).comp continuous_subtype_val)
  obtain ⟨g, hg, hu⟩ := compact_coordinates F hF
    (fun (ij : Fin d × Fin n) (b : K) => b.val ij.1 ij.2) hc univ
  refine ⟨fun x i => WithLp.toLp 2 (fun j => g x (i, j)), ?_, ?_⟩
  · refine measurable_pi_iff.mpr fun i => ?_
    exact (show Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) by fun_prop).comp
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply (i, j)).comp hg)
  rintro x ⟨b, hb⟩
  have hk : b ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun i => (hb.1.1 i).le
  obtain ⟨u, hf, he⟩ := hu x ⟨⟨b, hk⟩, hb⟩
  have h : (fun i => WithLp.toLp 2 (fun j => g x (i, j))) = u.val := by
    ext i j
    exact he (i, j) (mem_univ _)
  exact (congrArg (IsFrame x.1 x.2) h).mpr hf

def chosen (d : ℕ) := (frame_choice n d).choose

theorem measurable_chosen (d : ℕ) : Measurable (chosen (n := n) d) :=
  (frame_choice n d).choose_spec.1

theorem chosen_spec (d : ℕ) (P T : Map n) (h : ∃ b : Fin d → Vec n, IsFrame P T b) :
    IsFrame P T (chosen d (P, T)) :=
  (frame_choice n d).choose_spec.2 (P, T) h

def asBasis {d : ℕ} {b : Fin d → Vec n} (hb : Orthonormal ℝ b)
    (hm : ∀ i, b i ∈ W) (hd : d = Module.finrank ℝ W) : OrthonormalBasis (Fin d) ℝ W :=
  let ho : Orthonormal ℝ (fun i => (⟨b i, hm i⟩ : W)) := ⟨hb.1, hb.2⟩
  OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    ((Fintype.card_fin d).trans hd)).ge

theorem asBasis_apply {d : ℕ} {b : Fin d → Vec n} (hb : Orthonormal ℝ b)
    (hm : ∀ i, b i ∈ W) (hd : d = Module.finrank ℝ W) (i : Fin d) :
    (asBasis W hb hm hd i : Vec n) = b i := by
  have ho : Orthonormal ℝ (fun i => (⟨b i, hm i⟩ : W)) := ⟨hb.1, hb.2⟩
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin d).trans hd)
  exact congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk ho hsp.ge) i)

abbrev Index := Fin (Module.finrank ℝ W)

def vectors (s : Word n) :=
  chosen (Module.finrank ℝ W) (W.starProjection, (diag s).toContinuousLinearMap)

theorem vectors_spec (s : Word n) :
    IsFrame W.starProjection (diag s).toContinuousLinearMap (vectors W s) := by
  apply chosen_spec
  let b := (compression_symmetric W s).eigenvectorBasis (n := Module.finrank ℝ W) rfl
  refine ⟨fun i => (b i : Vec n), b.orthonormal.comp_linearIsometry W.subtypeₗᵢ,
    fun i => W.starProjection_eq_self_iff.mpr (b i).property, fun i => ?_⟩
  have he := (compression_symmetric W s).apply_eigenvectorBasis rfl i
  have h : W.starProjection (diag s (b i)) =
      (compression_symmetric W s).eigenvalues rfl i • (b i : Vec n) :=
    congrArg Subtype.val he
  have hk := congrArg (fun v => ⟪v, (b i : Vec n)⟫) h
  rw [Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr
    (b i).property, real_inner_smul_left, real_inner_self_eq_norm_sq,
    show ‖(b i : Vec n)‖ = 1 from b.norm_eq_one _, one_pow, mul_one] at hk
  change W.starProjection (diag s (b i)) = ⟪diag s (b i), (b i : Vec n)⟫ • (b i : Vec n)
  rw [hk, h]

def frame (s : Word n) : OrthonormalBasis (Index W) ℝ W :=
  asBasis W (vectors_spec W s).1
    (fun i => W.starProjection_eq_self_iff.mp ((vectors_spec W s).2.1 i)) rfl

theorem frame_val (s : Word n) (i : Index W) : (frame W s i : Vec n) = vectors W s i :=
  asBasis_apply W _ _ _ i

def eigen (s : Word n) (i : Index W) :=
  ⟪diag s (frame W s i), (frame W s i : Vec n)⟫

theorem frame_eq (s : Word n) (i : Index W) :
    compression W s (frame W s i) = eigen W s i • frame W s i := by
  apply Subtype.ext
  change W.starProjection (diag s (frame W s i)) = eigen W s i • (frame W s i : Vec n)
  rw [eigen, frame_val]
  exact (vectors_spec W s).2.2 i

theorem frame_inner (s : Word n) (i : Index W) (u : W) :
    ⟪frame W s i, compression W s u⟫ = eigen W s i * ⟪frame W s i, u⟫ := by
  rw [← compression_symmetric W s, frame_eq]
  exact real_inner_smul_left (frame W s i) u (eigen W s i)

theorem eigen_eq (s : Word n) (i : Index W) :
    eigen W s i = ⟪diag s (frame W s i), (frame W s i : Vec n)⟫ := rfl

theorem eigen_abs (s : Word n) (i : Index W) : |eigen W s i| ≤ 2 := by
  rw [eigen_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hu : ‖(frame W s i : Vec n)‖ = 1 := (frame W s).norm_eq_one _
  rw [hu, mul_one]
  exact (diag_norm _ _).trans_eq (by rw [hu, mul_one])

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Squared off-diagonal Frobenius norm in the supplied orthonormal basis. -/
def offDiagSq (b : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E) :=
  ∑ i, ‖T (b i) - ⟪T (b i), b i⟫ • b i‖ ^ 2

theorem form_error (b : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (h : offDiagSq b T ≤ ζ ^ 2) (u v : E) :
    |⟪T u, v⟫ - ∑ i, ⟪T (b i), b i⟫ * (⟪b i, u⟫ * ⟪b i, v⟫)| ≤ ζ * (‖u‖ * ‖v‖) := by
  let e := fun i => T (b i) - ⟪T (b i), b i⟫ • b i
  have he : ⟪T u, v⟫ - ∑ i, ⟪T (b i), b i⟫ * (⟪b i, u⟫ * ⟪b i, v⟫) =
      ∑ i, ⟪b i, u⟫ * ⟪e i, v⟫ := by
    conv_lhs => lhs; rw [← b.sum_repr' u, map_sum, sum_inner]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_smul, real_inner_smul_left, e, inner_sub_left]
    ring
  have hv : ∑ i, ⟪e i, v⟫ ^ 2 ≤ ζ ^ 2 * ‖v‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    rw [offDiagSq, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [b.sum_sq_inner_right]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring)

end Approximation

abbrev Masks := Word n → OrthonormalBasis (Index W) ℝ W

def MaskAccuracy (B : Masks W) (θ : ℝ) : Prop :=
  ∀ s, offDiagSq (B s) (compression W s) ≤ θ ^ 2

theorem exact_masks (θ : ℝ) : MaskAccuracy W (frame W) θ := by
  intro s
  have h (i : Index W) : ⟪compression W s (frame W s i), frame W s i⟫ = eigen W s i := by
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (frame W s i) _
  simp only [offDiagSq, h]
  simp only [frame_eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
  exact sq_nonneg _

def selected (B : Masks W) (s : Word n) (θ : ℝ) : Finset (Index W) :=
  univ.filter fun i => θ < |⟪diag s (B s i), (B s i : Vec n)⟫|

/-- Only the exceptional diagonal entries are needed. Asking for the bound
for *every* frame makes the mask and frame allowed to depend on the data. -/
def SparseFrames (θ : ℝ) (J : ℕ) : Prop :=
  ∀ (s : Word n) (b : OrthonormalBasis (Index W) ℝ W),
    (univ.filter fun i => θ < |⟪diag s (b i), (b i : Vec n)⟫|).card ≤ J

theorem card_selected {θ : ℝ} {J : ℕ} (hs : SparseFrames W θ J) (B : Masks W) (s : Word n) :
    (selected W B s θ).card ≤ J := hs s (B s)

theorem quadratic_expansion (s : Word n) (r : Vec n) :
    ⟪diag s (W.starProjection r), W.starProjection r⟫ =
      ∑ i, eigen W s i * ⟪(frame W s i : Vec n), r⟫ ^ 2 := by
  let u := W.orthogonalProjectionOnto r
  have hq : ⟪diag s (W.starProjection r), W.starProjection r⟫ = ⟪compression W s u, u⟫ :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u _).symm
  rw [hq, ← (frame W s).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (frame W s i) (compression W s u), frame_inner]
  have hi : ⟪frame W s i, u⟫ = ⟪(frame W s i : Vec n), r⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  rw [hi]
  ring

theorem quadratic_bound {θ α : ℝ} {J : ℕ} {B : Masks W}
    (hθ : 0 ≤ θ) (hs : SparseFrames W θ J) (hb : MaskAccuracy W B θ)
    (s : Word n) (r : Vec n)
    (halign : ∀ i ∈ selected W B s θ, |⟪(B s i : Vec n), r⟫| ≤ α) :
    |⟪diag s (W.starProjection r), W.starProjection r⟫| ≤
      2 * θ * ‖r‖ ^ 2 + J * (2 * α ^ 2) := by
  let c := fun i => ⟪(B s i : Vec n), r⟫
  let d := fun i => ⟪diag s (B s i), (B s i : Vec n)⟫
  let u := W.orthogonalProjectionOnto r
  have hproj : ‖u‖ ^ 2 ≤ ‖r‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le r) 2
  have hsum : ∑ i, c i ^ 2 ≤ ‖r‖ ^ 2 := by
    have h := (B s).sum_sq_inner_right (W.orthogonalProjectionOnto r)
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    exact h.le.trans hproj
  have hq (v : W) : ⟪compression W s v, v⟫ = ⟪diag s v, (v : Vec n)⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _
  have herr : |⟪diag s (W.starProjection r), W.starProjection r⟫ - ∑ i, d i * c i ^ 2| ≤
      θ * ‖r‖ ^ 2 := by
    have h := form_error (B s) (compression W s) hθ (hb s) u u
    simp only [hq, ← sq, u, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hproj hθ)
  suffices |∑ i, d i * c i ^ 2| ≤ θ * ‖r‖ ^ 2 + J * (2 * α ^ 2) by
    linarith only [this, herr, abs_sub_abs_le_abs_sub ⟪diag s (W.starProjection r),
      W.starProjection r⟫ (∑ i, d i * c i ^ 2)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (θ * c i ^ 2 + if i ∈ selected W B s θ then 2 * α ^ 2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (c i))]
      split
      next hi =>
        have hd : |d i| ≤ 2 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hu : ‖(B s i : Vec n)‖ = 1 := (B s).norm_eq_one _
          rw [hu, mul_one]
          exact (diag_norm _ _).trans_eq (by rw [hu, mul_one])
        refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul hd ?_ (sq_nonneg _) (by norm_num))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (halign i hi) 2
      next hi =>
        simp only [selected, mem_filter, mem_univ, true_and, not_lt] at hi
        exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq (add_zero _).symm
    _ = θ * (∑ i, c i ^ 2) + (selected W B s θ).card * (2 * α ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum hθ)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_selected W hs B s) (by positivity))

def directions (B : Masks W) (J : ℕ) (θ : ℝ) (z : Vec n) : Finset (Vec n) :=
  let S := selected W B (mask z) θ
  insert (NormedSpace.normalize (W.starProjection (diag (mask z) z)))
    ((if S.card ≤ J then S else ∅).image fun i => (B (mask z) i : Vec n))

theorem card_directions (B : Masks W) (J : ℕ) (θ : ℝ) (z : Vec n) :
    (directions W B J θ z).card ≤ J + 1 := by
  unfold directions
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
  split <;> simp_all

theorem direction_properties {B : Masks W} {J : ℕ} {θ : ℝ} {z u : Vec n}
    (hu : u ∈ directions W B J θ z) : u ∈ W ∧ ‖u‖ ≤ 1 := by
  rcases mem_insert.mp hu with rfl | hv
  · constructor
    · exact W.smul_mem _ (W.starProjection_apply_mem _)
    · by_cases h : W.starProjection (diag (mask z) z) = 0
      · simp [h]
      · exact (NormedSpace.norm_normalize h).le
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact ⟨Subtype.coe_prop _, ((B (mask z)).norm_eq_one i).le⟩

theorem diag_form_bound (s : Word n) (u v : Vec n) :
    |⟪diag s u, v⟫| ≤ 2 * ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (diag_norm _ _) (norm_nonneg _))

theorem spread_upper (x : Word n) (z : Vec n) {E : ℝ}
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    spread z ≤ (4 * √n * E + 2 * E ^ 2) +
      2 * |⟪W.starProjection (diag (mask z) z), signal x - z⟫| +
      |⟪diag (mask z) (W.starProjection (signal x - z)), W.starProjection (signal x - z)⟫| := by
  let s := mask z
  let v := W.starProjection (signal x - z)
  let e := signal x - z - v
  have he' : ‖e‖ ≤ E := he
  have h1 := diag_form_bound s (signal x) e
  rw [signal_norm] at h1
  have h2 := diag_form_bound s e e
  have h3 : ⟪diag s (signal x - e), signal x - e⟫ ≤ 4 * √n * E + 2 * E ^ 2 := by
    rw [map_sub, inner_sub_left, inner_sub_right _ (signal x) e,
      inner_sub_right _ (signal x) e, binary_quad,
      diag_symmetric s e (signal x), real_inner_comm (diag s (signal x)) e]
    have h4 := mul_le_mul_of_nonneg_left he' (show 0 ≤ 2 * √n by positivity)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) he' 2
    linarith only [(abs_le.mp h1).1, (abs_le.mp h2).2, h4, h5]
  rw [show signal x - e = z + v by unfold e; abel, map_add, inner_add_left,
    inner_add_right, inner_add_right, diag_symmetric s v z, real_inner_comm (diag s z) v] at h3
  rw [← mask_quad, Submodule.inner_starProjection_left_eq_right]
  linarith only [h3, (neg_le_abs ⟪diag s z, v⟫), (neg_le_abs ⟪diag s v, v⟫)]

/-- Finite-dimensional slack for the coarse search. In the manuscript `H`
is `δ√n/100`, `E` is `3J²`, and `l = √n/J`. -/
structure CoarseScale (n J : ℕ) (δ θ H E α l : ℝ) : Prop where
  delta : 0 ≤ δ
  theta : 0 ≤ θ
  near : 0 ≤ H
  align : 0 ≤ α
  step : 0 ≤ l
  leakage : (1 + 3 * δ) * E ≤ 2 * δ * H
  gap : (4 * √n * E + 2 * E ^ 2) + 2 * (2 * (√n + 2 * √n) * α) +
    (2 * θ * (2 * √n) ^ 2 + J * (2 * α ^ 2)) < (δ * H) ^ 2
  progress : 0 < 2 * l * α - l ^ 2

variable {J : ℕ} {δ θ H E α l : ℝ}

theorem aligned_direction {B : Masks W} (hb : MaskAccuracy W B θ)
    (hsep : Separated W δ) (hs : SparseFrames W θ J)
    (sc : CoarseScale n J δ θ H E α l) (x : Word n) (z : Vec n)
    (hfar : H ≤ ‖signal x - z‖) (hr : ‖signal x - z‖ ≤ 2 * √n)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    ∃ u ∈ directions W B J θ z, α < |⟪u, signal x - z⟫| := by
  by_contra! h
  let r := signal x - z
  let v := W.starProjection (diag (mask z) z)
  have hlin : |⟪v, r⟫| ≤ 2 * (√n + 2 * √n) * α := by
    have h1 : ‖z‖ ≤ √n + 2 * √n := by
      linarith [norm_sub_norm_le z (signal x), norm_sub_rev z (signal x), signal_norm x]
    have h2 : ‖v‖ ≤ 2 * (√n + 2 * √n) :=
      (W.norm_starProjection_apply_le _).trans
        ((diag_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    have h3 := h (NormedSpace.normalize v) (mem_insert_self _ _)
    have hid := congrArg (fun u => |⟪u, r⟫|) (NormedSpace.norm_smul_normalize v)
    simp only [real_inner_smul_left, abs_mul, abs_norm] at hid
    exact hid.symm.le.trans (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
  have hquad := quadratic_bound W sc.theta hs hb (mask z) r (α := α) (by
    intro i hi
    refine h _ (mem_insert_of_mem (mem_image.mpr ⟨i, ?_, rfl⟩))
    rw [ite_eq_left (card_selected W hs B _)]
    exact hi)
  have hθ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) sc.theta
  have hlo := spread_lower W hsep sc.delta sc.near sc.leakage x z hfar he
  have hup := spread_upper W x z he
  linarith only [hlo, hup, hlin, hquad, hθ, sc.gap]

def coarseStep (B : Masks W) (J : ℕ) (θ l : ℝ) (z : Vec n) : Finset (Vec n) :=
  insert z ((directions W B J θ z).biUnion fun u => {z + l • u, z - l • u})

theorem card_coarseStep (B : Masks W) (J : ℕ) (θ l : ℝ) (z : Vec n) :
    (coarseStep W B J θ l z).card ≤ 2 * J + 3 := by
  refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right
    (card_biUnion_le_card_mul _ _ 2 ?_) 1) ?_)
  · intro u _
    exact (card_insert_le _ _).trans (by simp)
  · have := card_directions W B J θ z
    omega

def tree {β : Type*} [DecidableEq β] (next : β → Finset β) : ℕ → β → Finset β
  | 0, x => {x}
  | d + 1, x => (next x).biUnion (tree next d)

theorem tree_card {β : Type*} [DecidableEq β] (next : β → Finset β) {b : ℕ}
    (h : ∀ x, (next x).card ≤ b) (d : ℕ) (x : β) :
    (tree next d x).card ≤ b ^ d := by
  induction d generalizing x with
  | zero => simp [tree]
  | succ d ih =>
    rw [tree, pow_succ']
    exact (card_biUnion_le_card_mul _ _ _ (fun y _ => ih y)).trans (Nat.mul_le_mul_right _ (h x))

theorem tree_self {β : Type*} [DecidableEq β] (next : β → Finset β) (d : ℕ)
    (x : β) (h : x ∈ next x) : x ∈ tree next d x := by
  induction d with
  | zero => simp [tree]
  | succ d ih => exact mem_biUnion.mpr ⟨x, h, ih⟩

theorem weak_move (x z y : Vec n) (hy : y - z ∈ W) :
    x - y - W.starProjection (x - y) = x - z - W.starProjection (x - z) := by
  rw [show x - y = x - z - (y - z) by abel, map_sub, W.starProjection_eq_self_iff.mpr hy]
  abel

theorem coarse_progress {B : Masks W} (hb : MaskAccuracy W B θ)
    (hsep : Separated W δ) (hs : SparseFrames W θ J)
    (sc : CoarseScale n J δ θ H E α l) (x : Word n) (z : Vec n)
    (hfar : H ≤ ‖signal x - z‖) (hr : ‖signal x - z‖ ≤ 2 * √n)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    ∃ y ∈ coarseStep W B J θ l z, y - z ∈ W ∧
      ‖signal x - y‖ ^ 2 ≤ ‖signal x - z‖ ^ 2 - (2 * l * α - l ^ 2) := by
  obtain ⟨u, hu, hal⟩ := aligned_direction W hb hsep hs sc x z hfar hr he
  obtain ⟨hw, hn⟩ := direction_properties W hu
  have hstep : ‖l • u‖ ^ 2 ≤ l ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg sc.step]
    exact pow_le_pow_left₀ (by have := sc.step; positivity)
      (mul_le_of_le_one_right sc.step hn) 2
  rw [lt_abs] at hal
  rcases hal with hal | hal
  · refine ⟨z + l • u, mem_insert_of_mem (mem_biUnion.mpr ⟨u, hu, by simp⟩),
      by simpa using W.smul_mem l hw, ?_⟩
    rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u]
    linarith only [hstep, mul_le_mul_of_nonneg_left hal.le sc.step]
  · refine ⟨z - l • u, mem_insert_of_mem (mem_biUnion.mpr ⟨u, hu, by simp⟩), ?_, ?_⟩
    · rw [show z - l • u - z = -(l • u) by abel]
      exact W.neg_mem (W.smul_mem l hw)
    · rw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_sq_real,
        real_inner_smul_right, real_inner_comm u]
      linarith only [hstep, mul_le_mul_of_nonneg_left hal.le sc.step]

/-- Retaining the old center means a *single* progressing branch suffices. -/
theorem coarse_list {B : Masks W} (hb : MaskAccuracy W B θ)
    (hsep : Separated W δ) (hs : SparseFrames W θ J)
    (sc : CoarseScale n J δ θ H E α l) (x : Word n) (z : Vec n) (depth : ℕ)
    (hr : ‖signal x - z‖ ≤ 2 * √n)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E)
    (hd : ‖signal x - z‖ ^ 2 ≤ H ^ 2 + depth * (2 * l * α - l ^ 2)) :
    ∃ y ∈ tree (coarseStep W B J θ l) depth z, ‖signal x - y‖ ≤ H ∧
      ‖signal x - y - W.starProjection (signal x - y)‖ ≤ E := by
  induction depth generalizing z with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hd
    exact ⟨z, mem_singleton_self _, le_of_sq_le_sq hd sc.near, he⟩
  | succ d ih =>
    rcases le_or_gt ‖signal x - z‖ H with h | h
    · exact ⟨z, tree_self _ _ _ (mem_insert_self _ _), h, he⟩
    obtain ⟨y, hy, hw, hprog⟩ := coarse_progress W hb hsep hs sc x z h.le hr he
    have hr' : ‖signal x - y‖ ≤ ‖signal x - z‖ :=
      le_of_sq_le_sq (by linarith only [hprog, sc.progress]) (norm_nonneg _)
    rw [Nat.cast_succ] at hd
    obtain ⟨v, hv, hdist, hev⟩ := ih y (hr'.trans hr)
      (by rw [weak_move W _ _ _ hw]; exact he) (by linarith only [hd, hprog])
    exact ⟨v, mem_biUnion.mpr ⟨y, hy, hv⟩, hdist, hev⟩

/-! ### Projected refinement -/

def Incompressible (δ : ℝ) : Prop :=
  ∀ v ∈ W, ∀ S : Finset (Fin n), 4 * S.card ≤ n →
    (3 * δ * ‖v‖) ^ 2 ≤ ∑ i, if i ∈ S then 0 else v i ^ 2

/-- Truncate at four times the mean absolute coordinate. This avoids dividing
by a rounded-down dimension when bounding the discarded mass. -/
theorem l1_lower (hw : Incompressible W δ) (v : Vec n) (hv : v ∈ W) :
    δ * √n * ‖v‖ ≤ ∑ i, |v i| := by
  let A := ∑ i, |v i|
  have ha : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  let S := univ.filter fun i => 4 * A < n * |v i|
  have hc : 4 * S.card ≤ n := by
    by_contra! hc
    have hs : S.Nonempty := card_pos.mp (by omega)
    have h : ∑ _ ∈ S, 4 * A < ∑ i ∈ S, n * |v i| :=
      sum_lt_sum_of_nonempty hs fun i hi => (mem_filter.mp hi).2
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h
    have h1 : ∑ i ∈ S, |v i| ≤ A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    have h2 : (n : ℝ) < 4 * S.card := by exact_mod_cast hc
    linarith only [h, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right h2.le ha]
  have h : (n : ℝ) * (3 * δ * ‖v‖) ^ 2 ≤ 4 * A * A := by
    refine (mul_le_mul_of_nonneg_left (hw v hv S hc) (Nat.cast_nonneg _)).trans ?_
    change _ ≤ 4 * A * ∑ i, |v i|
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    split
    next => rw [mul_zero]; positivity
    next hi =>
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at hi
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  apply le_of_sq_le_sq _ ha
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith only [h, sq_nonneg A]

def correction (z : Vec n) : Vec n :=
  signal (roundWord (signal (roundWord z) - z))

theorem wrong_distance {b : Bool} {t : ℝ} (h : decide (0 ≤ t) ≠ b) :
    1 ≤ |sign b - t| := by
  cases b <;> simp [sign] at h ⊢
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

theorem round_errors (x : Word n) (z : Vec n) :
    (hammingDist (roundWord z) x : ℝ) ≤ ‖signal x - z‖ ^ 2 := by
  rw [hammingDist, ← sum_boole, EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  split
  next hi =>
    have h := wrong_distance (b := x i) (t := z i) hi
    change 1 ≤ (sign (x i) - z i) ^ 2
    nlinarith [sq_abs (sign (x i) - z i)]
  next => exact sq_nonneg _

theorem correction_coord (t : ℝ) (b : Bool) :
    |sign b - t| - 2 * (sign b - t) ^ 2 ≤
      sign (decide (0 ≤ sign (decide (0 ≤ t)) - t)) * (sign b - t) := by
  by_cases h : decide (0 ≤ t) = b
  · rw [h, round_mul]
    linarith [sq_nonneg (sign b - t)]
  · have h1 := wrong_distance h
    have h2 (c : Bool) : -|sign b - t| ≤ sign c * (sign b - t) := by
      cases c
      · change -|sign b - t| ≤ (-1 : ℝ) * (sign b - t)
        rw [neg_one_mul, neg_le_neg_iff]
        exact le_abs_self _
      · change -|sign b - t| ≤ (1 : ℝ) * (sign b - t)
        rw [one_mul]
        exact neg_abs_le _
    refine le_trans ?_ (h2 _)
    nlinarith [sq_abs (sign b - t)]

theorem correction_inner (x : Word n) (z : Vec n) :
    (∑ i, |(signal x - z) i|) - 2 * ‖signal x - z‖ ^ 2 ≤
      ⟪correction z, signal x - z⟫ := by
  rw [inner_eq, EuclideanSpace.real_norm_sq_eq, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => correction_coord (z i) (x i)

theorem l1_perturb (v r : Vec n) :
    (∑ i, |v i|) ≤ (∑ i, |r i|) + √n * ‖r - v‖ := by
  have h : ⟪signal (roundWord v), r⟫ ≤ ∑ i, |r i| := by
    rw [inner_eq]
    refine sum_le_sum fun i _ => ?_
    rw [signal_apply]
    cases roundWord v i <;> simp [sign, le_abs_self, neg_le_abs]
  have h1 := abs_real_inner_le_norm (signal (roundWord v)) (r - v)
  rw [inner_sub_right, signal_norm, round_inner] at h1
  linarith only [h, (abs_le.mp h1).1]

theorem projected_inner (hw : Incompressible W δ) (hδ : 0 ≤ δ) (x : Word n) (z : Vec n)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    δ * √n * ‖signal x - z‖ - (δ + 2) * √n * E - 2 * ‖signal x - z‖ ^ 2 ≤
      ⟪W.starProjection (correction z), signal x - z⟫ := by
  let r := signal x - z
  let v := W.starProjection r
  have h1 := l1_lower W hw v (W.starProjection_apply_mem _)
  have h2 := l1_perturb v r
  have h3 := correction_inner x z
  have h4 := abs_real_inner_le_norm (correction z) (r - v)
  rw [inner_sub_right, show ‖correction z‖ = √n from signal_norm _] at h4
  have h5 := mul_le_mul_of_nonneg_left (norm_sub_norm_le r v)
    (show 0 ≤ δ * √n by positivity)
  have h6 := mul_le_mul_of_nonneg_left he (show 0 ≤ (δ + 2) * √n by positivity)
  rw [Submodule.inner_starProjection_left_eq_right]
  linarith only [h1, h2, h3, (abs_le.mp h4).2, h5, h6]

def unitCorrection (z : Vec n) := (√n)⁻¹ • W.starProjection (correction z)

theorem unitCorrection_norm (z : Vec n) : ‖unitCorrection W z‖ ≤ 1 := by
  rw [unitCorrection, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := W.norm_starProjection_apply_le (correction z)
  rw [show ‖correction z‖ = √n from signal_norm _] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  by_cases hn : √n = 0
  · simp [hn]
  exact (inv_mul_cancel₀ hn).le

structure RefineScale (n : ℕ) (δ H E L η : ℝ) : Prop where
  dim : 0 < n
  delta : 0 ≤ δ
  near : 0 ≤ H
  step : 0 ≤ η
  small : η ≤ 1 / 4
  align : 6 * η ≤ δ
  distance : 4 * H ≤ δ * √n / 4
  leakage : (δ + 2) * √n * E ≤ δ * √n * L / 4
  guard : η * √n ≤ H
  guard' : η * √n ≤ δ * H

variable {L η R : ℝ}

theorem local_alignment (hw : Incompressible W δ) (sc : RefineScale n δ H E L η)
    (x : Word n) (z : Vec n) (hL : L ≤ ‖signal x - z‖) (hH : ‖signal x - z‖ ≤ 2 * H)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E) :
    δ / 2 * ‖signal x - z‖ ≤ ⟪unitCorrection W z, signal x - z⟫ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast sc.dim
  have hδ := sc.delta
  rw [unitCorrection, real_inner_smul_left, le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (projected_inner W hw hδ x z he)
  have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ δ * √n by positivity)
  have h2 : 2 * ‖signal x - z‖ ≤ δ * √n / 4 := by linarith only [sc.distance, hH]
  linarith only [h1, sc.leakage, mul_le_mul_of_nonneg_right h2 (norm_nonneg (signal x - z))]

theorem refinement_step (sc : RefineScale n δ H E L η)
    (u r : Vec n) (hu : ‖u‖ ≤ 1) (hal : δ / 2 * ‖r‖ ≤ ⟪u, r⟫)
    (hr : ‖r‖ ≤ R) (hH : ‖r‖ ≤ 2 * H) (hR : R ≤ √n) :
    ‖r - (η * R) • u‖ ≤ (1 - η ^ 2) * R ∧ ‖r - (η * R) • u‖ ≤ 2 * H := by
  have hη := sc.step
  have hd := sc.delta
  have hR0 := (norm_nonneg _).trans hr
  have hde : 0 ≤ 1 - η ^ 2 := by nlinarith [sc.small]
  have hstep : ‖(η * R) • u‖ ≤ η * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hu
  have htri := (norm_sub_le r ((η * R) • u)).trans (add_le_add le_rfl hstep)
  have hsq : ‖r - (η * R) • u‖ ^ 2 ≤ ‖r‖ ^ 2 - η * R * (δ * ‖r‖) + (η * R) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u]
    linarith only [mul_le_mul_of_nonneg_left hal (show 0 ≤ η * R by positivity),
      pow_le_pow_left₀ (norm_nonneg _) hstep 2]
  constructor
  · rcases le_total ‖r‖ (R / 2) with h | h
    · have h1 : (1 / 2 + η) ≤ 1 - η ^ 2 := by nlinarith [sc.small]
      linarith only [htri, h, mul_le_mul_of_nonneg_right h1 hR0]
    · refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : 3 * (η * R) ≤ δ * ‖r‖ := by
        linarith only [mul_le_mul_of_nonneg_right sc.align hR0, mul_le_mul_of_nonneg_left h hd]
      linarith only [hsq, pow_le_pow_left₀ (norm_nonneg _) hr 2,
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ η * R by positivity), sq_nonneg (η ^ 2 * R)]
  · rcases le_total ‖r‖ H with h | h
    · linarith only [htri, h, mul_le_mul_of_nonneg_left hR hη, sc.guard]
    · have h1 : η * R ≤ δ * ‖r‖ := (mul_le_mul_of_nonneg_left hR hη).trans
        (sc.guard'.trans (mul_le_mul_of_nonneg_left h hd))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ η * R by positivity)
      exact le_trans (le_of_sq_le_sq (by linarith only [hsq, h2]) (norm_nonneg r)) hH

def records (η : ℝ) : ℕ → ℝ → Vec n → Finset (Word n)
  | 0, _, z => {roundWord z}
  | d + 1, R, z => insert (roundWord z)
      (records η d ((1 - η ^ 2) * R) (z + (η * R) • unitCorrection W z))

theorem records_card (η : ℝ) (d : ℕ) (R : ℝ) (z : Vec n) :
    (records W η d R z).card ≤ d + 1 := by
  induction d generalizing R z with
  | zero => simp [records]
  | succ d ih => exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _ _) 1)

theorem refinement_list (hw : Incompressible W δ) (sc : RefineScale n δ H E L η)
    (x : Word n) (z : Vec n) (depth : ℕ)
    (hr : ‖signal x - z‖ ≤ R) (hR : R ≤ √n) (hH : ‖signal x - z‖ ≤ 2 * H)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E)
    (hd : (1 - η ^ 2) ^ depth * R ≤ L) :
    ∃ p ∈ records W η depth R z, (hammingDist p x : ℝ) ≤ L ^ 2 := by
  induction depth generalizing R z with
  | zero =>
    rw [pow_zero, one_mul] at hd
    exact ⟨roundWord z, mem_singleton_self _, (round_errors x z).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hr.trans hd) 2)⟩
  | succ d ih =>
    rcases le_total ‖signal x - z‖ L with h | h
    · exact ⟨roundWord z, mem_insert_self _ _, (round_errors x z).trans
        (pow_le_pow_left₀ (norm_nonneg _) h 2)⟩
    let y := z + (η * R) • unitCorrection W z
    obtain ⟨hr', hH'⟩ := refinement_step sc _ _ (unitCorrection_norm W z)
      (local_alignment W hw sc x z h hH he) hr hH hR
    rw [sub_sub] at hr' hH'
    have hR' : (1 - η ^ 2) * R ≤ √n :=
      (mul_le_of_le_one_left ((norm_nonneg _).trans hr) (by linarith [sq_nonneg η])).trans hR
    have hy : y - z ∈ W := by
      rw [show y - z = (η * R) • unitCorrection W z by unfold y; abel]
      exact W.smul_mem _ (W.smul_mem _ (W.starProjection_apply_mem _))
    rw [pow_succ, mul_assoc] at hd
    obtain ⟨p, hp, hp'⟩ := ih y hr' hR' hH' (by rw [weak_move W _ _ _ hy]; exact he) hd
    exact ⟨p, mem_insert_of_mem hp, hp'⟩

/-! ### Bounded repair: follow a correcting path, not a loss-decreasing path -/

def residual (A : Map n) (v : Vec n) (p : Word n) := v - A (signal p)

def gradient (A : Map n) (v : Vec n) (p : Word n) :=
  ContinuousLinearMap.adjoint A (residual A v p)

def score (A : Map n) (v : Vec n) (p : Word n) (i : Fin n) :=
  -sign (p i) * gradient A v p i

def DiscreteGain (A : Map n) (δ : ℝ) : Prop :=
  ∀ x p : Word n, δ * ‖signal x - signal p‖ ≤ ‖A (signal x - signal p)‖

theorem signal_distance (x p : Word n) :
    ‖signal x - signal p‖ ^ 2 = 4 * (hammingDist p x : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, hammingDist, ← sum_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, signal_apply]
  cases x i <;> cases p i <;> norm_num [sign]

theorem score_sum (A : Map n) (v : Vec n) (p x : Word n) :
    ⟪residual A v p, A (signal x - signal p)⟫ =
      2 * ∑ i ∈ univ.filter (fun i => p i ≠ x i), score A v p i := by
  rw [← ContinuousLinearMap.adjoint_inner_left A, inner_eq, sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change gradient A v p i * (sign (x i) - sign (p i)) =
    2 * (if p i ≠ x i then -sign (p i) * gradient A v p i else 0)
  cases p i <;> cases x i <;> norm_num [sign] <;> ring

variable {A : Map n} {v : Vec n} {x p : Word n}

theorem correcting_score (hg : DiscreteGain A δ) (hδ : 0 ≤ δ)
    (hbest : ‖residual A v x‖ ≤ ‖residual A v p‖) (hne : p ≠ x) :
    ∃ i, p i ≠ x i ∧ δ ^ 2 ≤ score A v p i := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hbest 2
  have he : residual A v x = residual A v p - A (signal x - signal p) := by
    unfold residual
    rw [map_sub]; abel
  rw [he, norm_sub_sq_real, score_sum] at h
  have hl := pow_le_pow_left₀ (mul_nonneg hδ (norm_nonneg _)) (hg x p) 2
  rw [mul_pow, signal_distance] at hl
  let S := univ.filter fun i => p i ≠ x i
  have hs : S.Nonempty := card_pos.mp (hammingDist_pos.mpr hne)
  by_contra! hno
  have hlt : ∑ i ∈ S, score A v p i < ∑ _ ∈ S, δ ^ 2 :=
    sum_lt_sum_of_nonempty hs fun i hi => hno i (mem_filter.mp hi).2
  rw [sum_const, nsmul_eq_mul] at hlt
  change δ ^ 2 * (4 * (S.card : ℝ)) ≤ _ at hl
  linarith only [h, hl, hlt]

/-- Discard a tie straddling the width cap. A guaranteed correcting score
will have its *entire* tie class inside the cap. -/
def top (f : Fin n → ℝ) (τ : ℝ) (width : ℕ) :=
  univ.filter fun i => τ < f i ∧ (univ.filter fun j => f i ≤ f j).card ≤ width

theorem card_top (f : Fin n → ℝ) (τ : ℝ) (width : ℕ) :
    (top f τ width).card ≤ width := by
  rcases (top f τ width).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ f h
  exact le_trans (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _, hmin j hj⟩))
    (mem_filter.mp hi).2.2

theorem score_energy (A : Map n) (v : Vec n) (p : Word n) :
    ∑ i, score A v p i ^ 2 = ‖gradient A v p‖ ^ 2 := by
  simp [score, mul_pow, EuclideanSpace.real_norm_sq_eq]

theorem mem_top {τ : ℝ} {width : ℕ} {i : Fin n}
    (ht : τ < δ ^ 2) (hδ : 0 < δ)
    (hgrad : ‖gradient A v p‖ ^ 2 ≤ width * (δ ^ 2) ^ 2)
    (hi : δ ^ 2 ≤ score A v p i) : i ∈ top (score A v p) τ width := by
  refine mem_filter.mpr ⟨mem_univ _, ht.trans_le hi, ?_⟩
  let S := univ.filter fun j => score A v p i ≤ score A v p j
  have h : ∑ _ ∈ S, (δ ^ 2) ^ 2 ≤ ∑ j ∈ S, score A v p j ^ 2 :=
    sum_le_sum fun j hj => pow_le_pow_left₀ (sq_nonneg _) (hi.trans (mem_filter.mp hj).2) 2
  rw [sum_const, nsmul_eq_mul] at h
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun j => score A v p j ^ 2)
    (subset_univ S) (fun _ _ _ => sq_nonneg _)
  rw [score_energy] at h1
  exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : 0 < (δ ^ 2) ^ 2)).mp
    (h.trans (h1.trans hgrad))

def repairStep (A : Map n) (v : Vec n) (τ : ℝ) (width : ℕ) (p : Word n) : Finset (Word n) :=
  insert p ((top (score A v p) τ width).image fun i => Function.update p i (!p i))

theorem card_repairStep (A : Map n) (v : Vec n) (τ : ℝ) (width : ℕ) (p : Word n) :
    (repairStep A v τ width p).card ≤ width + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_top _ _ _)) _)

theorem corrected_distance {i : Fin n} (hi : p i ≠ x i) :
    hammingDist (Function.update p i (!p i)) x + 1 = hammingDist p x := by
  have h : (!p i) = x i := by cases h1 : p i <;> cases h2 : x i <;> simp_all
  have he : univ.filter (fun j => Function.update p i (!p i) j ≠ x j) =
      (univ.filter fun j => p j ≠ x j).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [h]
    · simp [hj]
  have hm : i ∈ univ.filter (fun j => p j ≠ x j) := mem_filter.mpr ⟨mem_univ _, hi⟩
  rw [hammingDist, he, card_erase_add_one hm]
  rfl

theorem residual_le (A : Map n) (v : Vec n) (x p : Word n) :
    ‖residual A v p‖ ≤ ‖residual A v x‖ + ‖A‖ * ‖signal x - signal p‖ := by
  have he : residual A v p = residual A v x + A (signal x - signal p) := by
    rw [map_sub]; unfold residual; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (A.le_opNorm _))

theorem signal_distance_le {r : ℝ} (hr : 0 ≤ r) (h : (hammingDist p x : ℝ) ≤ r ^ 2) :
    ‖signal x - signal p‖ ≤ 2 * r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [signal_distance]
  linarith only [h]

variable {τ : ℝ} {width depth : ℕ}

theorem repair_exact (hg : DiscreteGain A δ) (hδ : 0 < δ) (ht : τ < δ ^ 2)
    (hbest : ∀ q, ‖residual A v x‖ ≤ ‖residual A v q‖)
    (hk : hammingDist p x ≤ depth)
    (hb : (‖A‖ * (‖residual A v x‖ + ‖A‖ * (2 * √depth))) ^ 2 ≤ width * (δ ^ 2) ^ 2) :
    x ∈ tree (repairStep A v τ width) depth p := by
  induction depth generalizing p with
  | zero =>
    have hx := eq_of_hammingDist_eq_zero (Nat.eq_zero_of_le_zero hk)
    simp [tree, hx]
  | succ d ih =>
    by_cases he : p = x
    · subst p; exact tree_self _ _ _ (mem_insert_self _ _)
    obtain ⟨i, hi, hscore⟩ := correcting_score hg hδ.le (hbest p) he
    have hdist := signal_distance_le (Real.sqrt_nonneg (↑(d + 1) : ℝ))
      (x := x) (p := p) (by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hk)
    have hr := (residual_le A v x p).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)))
    have hgrad := (ContinuousLinearMap.adjoint A).le_opNorm (residual A v p)
    rw [ContinuousLinearMap.adjoint.norm_map] at hgrad
    have hmem := mem_top ht hδ ((pow_le_pow_left₀ (norm_nonneg _)
      (hgrad.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))) 2).trans hb) hscore
    refine mem_biUnion.mpr ⟨_, mem_insert_of_mem (mem_image.mpr ⟨i, hmem, rfl⟩), ih ?_ ?_⟩
    · have := corrected_distance hi
      omega
    · refine le_trans ?_ hb
      gcongr
      omega

theorem incumbent_distance (hg : DiscreteGain A δ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (q : Word n) (hq : (hammingDist q x : ℝ) ≤ L ^ 2)
    (hp : ‖residual A v p‖ ≤ ‖residual A v q‖)
    (hdepth : 2 * ‖residual A v x‖ + ‖A‖ * (2 * L) ≤ δ * (2 * √depth)) :
    hammingDist p x ≤ depth := by
  have hu := (residual_le A v x q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (signal_distance_le hL hq) (norm_nonneg _)))
  have hdiff : A (signal x - signal p) = residual A v p - residual A v x := by
    rw [map_sub]; unfold residual; abel
  have h := hg x p
  rw [hdiff] at h
  have hdist : ‖signal x - signal p‖ ≤ 2 * √depth := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    linarith only [hp, hu, hdepth, h.trans (norm_sub_le _ _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [signal_distance, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast (show (hammingDist p x : ℝ) ≤ depth by linarith only [hsq])

def candidates (W : Submodule ℝ (Vec n)) (J : ℕ) (θ l η : ℝ) (c d : ℕ) (z : Vec n)
    (B : Masks W := frame W) :=
  (tree (coarseStep W B J θ l) c z).biUnion (records W η d (√n))

theorem candidates_card (J : ℕ) (θ l η : ℝ) (c d : ℕ) (z : Vec n) (B : Masks W := frame W) :
    (candidates W J θ l η c d z B).card ≤ (2 * J + 3) ^ c * (d + 1) :=
  (card_biUnion_le_card_mul _ _ _ (fun _ _ => records_card _ _ _ _ _)).trans
    (Nat.mul_le_mul_right _ (tree_card _ (card_coarseStep W B J θ l) _ _))

/-- Any word minimizing residual over a superset of the records is a valid
incumbent. This conclusion is list membership even if ML ties occur. -/
theorem spectral_list_exact {B : Masks W} (hb : MaskAccuracy W B θ)
    (hsep : Separated W δ) (hs : SparseFrames W θ J)
    (hw : Incompressible W δ) (hg : DiscreteGain A δ)
    (sc : CoarseScale n J δ θ H E α l) (sr : RefineScale n δ H E L η)
    (hδ : 0 < δ) (hL : 0 ≤ L) (ht : τ < δ ^ 2) (hH : H ≤ √n)
    (hbest : ∀ q, ‖residual A v x‖ ≤ ‖residual A v q‖)
    (z : Vec n) (c d : ℕ) (hr : ‖signal x - z‖ ≤ 2 * √n)
    (he : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E)
    (hc : ‖signal x - z‖ ^ 2 ≤ H ^ 2 + c * (2 * l * α - l ^ 2))
    (hd : (1 - η ^ 2) ^ d * √n ≤ L)
    (hp : ∀ q ∈ candidates W J θ l η c d z B, ‖residual A v p‖ ≤ ‖residual A v q‖)
    (hdepth : 2 * ‖residual A v x‖ + ‖A‖ * (2 * L) ≤ δ * (2 * √depth))
    (hwidth : (‖A‖ * (‖residual A v x‖ + ‖A‖ * (2 * √depth))) ^ 2 ≤ width * (δ ^ 2) ^ 2) :
    x ∈ tree (repairStep A v τ width) depth p := by
  obtain ⟨y, hy, hnear, hyE⟩ := coarse_list W hb hsep hs sc x z c hr he hc
  obtain ⟨q, hq, hq'⟩ := refinement_list W hw sr x y d (hnear.trans hH) le_rfl
    (by linarith only [sc.near, hnear]) hyE hd
  exact repair_exact hg hδ ht hbest
    (incumbent_distance hg hδ hL q hq' (hp q (mem_biUnion.mpr ⟨y, hy, hq⟩)) hdepth) hwidth

/-! ### Exact spectral initialization -/

open scoped InnerProductSpace

def weak (A : Map n) (κ : ℝ) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ {u | ∃ i : Fin n, A.toLinearMap.singularValues i ≤ κ ∧
    rightBasis A.toLinearMap i = u}

variable {κ : ℝ}

theorem weak_gain (hκ : 0 ≤ κ) (u : Vec n) (hu : u ∈ weak A κ) :
    ‖A u‖ ≤ κ * ‖u‖ := by
  let B := A.toLinearMap
  apply le_of_sq_le_sq _ (by positivity)
  change ‖B u‖ ^ 2 ≤ _
  rw [singular_energy, mul_pow, ← (rightBasis B).sum_sq_inner_right, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases le_or_gt (B.singularValues i) κ with hi | hi
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (B.singularValues_nonneg _) hi 2)
      (sq_nonneg _)
  have he : ⟪rightBasis B i, u⟫ = 0 := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      have hne : i ≠ j := by rintro rfl; exact hi.not_ge hj
      exact (rightBasis B).orthonormal.2 hne
    | zero => exact inner_zero_right _
    | add _ _ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [real_inner_smul_right, h, mul_zero]
  simp [he]

theorem strong_gain (hκ : 0 ≤ κ) (u : Vec n) (hu : u ∈ (weak A κ)ᗮ) :
    κ * ‖u‖ ≤ ‖A u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change _ ≤ ‖A.toLinearMap u‖ ^ 2
  rw [mul_pow, ← (rightBasis A.toLinearMap).sum_sq_inner_right, mul_sum, singular_energy]
  refine sum_le_sum fun i _ => ?_
  rcases le_total κ (A.toLinearMap.singularValues i) with hi | hi
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hi 2) (sq_nonneg _)
  · have hw : rightBasis A.toLinearMap i ∈ weak A κ :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [((weak A κ).mem_orthogonal u).mp hu _ hw]
    simp

theorem channel_orthogonal (u w : Vec n) (hu : u ∈ weak A κ) (hw : w ∈ (weak A κ)ᗮ) :
    ⟪A u, A w⟫ = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    let B := A.toLinearMap
    have hb : rightBasis B i ∈ weak A κ := Submodule.subset_span ⟨i, hi, rfl⟩
    have he : B.adjoint (B (rightBasis B i)) = B.singularValues i ^ 2 • rightBasis B i := by
      rw [B.sq_singularValues_fin finrank_euclideanSpace_fin]
      exact B.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    change ⟪B (rightBasis B i), B w⟫ = 0
    rw [← B.adjoint_inner_left, he, real_inner_smul_left,
      ((weak A κ).mem_orthogonal w).mp hw _ hb, mul_zero]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, inner_add_left, h1, h2, add_zero]
  | smul _ _ _ h => rw [map_smul, real_inner_smul_left, h, mul_zero]

def strongImage (A : Map n) (κ : ℝ) := (weak A κ)ᗮ.map A.toLinearMap

def center (A : Map n) (κ : ℝ) (v : Vec n) : Vec n :=
  Classical.choose (Submodule.mem_map.mp ((strongImage A κ).starProjection_apply_mem v))

theorem center_spec (A : Map n) (κ : ℝ) (v : Vec n) :
    center A κ v ∈ (weak A κ)ᗮ ∧ A (center A κ v) = (strongImage A κ).starProjection v :=
  Classical.choose_spec (Submodule.mem_map.mp ((strongImage A κ).starProjection_apply_mem v))

theorem strongImage_projection (A : Map n) (κ : ℝ) (u : Vec n) :
    (strongImage A κ).starProjection (A u) = A ((weak A κ)ᗮ.starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_map.mpr ⟨_, (weak A κ)ᗮ.starProjection_apply_mem u, rfl⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    rw [← map_sub, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact channel_orthogonal _ w ((weak A κ).starProjection_apply_mem _) hw

/-- A least-squares solve on the retained space costs at most
`‖residual‖ / κ + ζ √n / κ²` in that space. No gap between consecutive
singular values or perturbation estimate for a selected basis is needed. -/
theorem center_estimates_of_cross {z : Vec n} {ζ : ℝ} (hκ : 0 < κ) (hζ : 0 ≤ ζ)
    (hg : ∀ w ∈ Wᗮ, κ * ‖w‖ ≤ ‖A w‖)
    (hc : ∀ u ∈ W, ∀ w ∈ Wᗮ, |⟪A u, A w⟫| ≤ ζ * ‖u‖ * ‖w‖)
    (hz : z ∈ Wᗮ) (hls : ∀ w ∈ Wᗮ, ⟪v - A z, A w⟫ = 0)
    (hres : κ * ‖residual A v x‖ + ζ * √n ≤ κ * (κ * E)) :
    ‖signal x - z - W.starProjection (signal x - z)‖ ≤ E ∧ ‖signal x - z‖ ≤ √n + E := by
  let u := W.starProjection (signal x - z)
  let w := signal x - z - u
  have hw : w ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
  have hu : ‖u‖ ≤ √n := by
    have hp : W.starProjection z = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by rwa [sub_zero])
    unfold u
    rw [map_sub, hp, sub_zero, ← signal_norm x]
    exact W.norm_starProjection_apply_le _
  have he : ‖A w‖ ^ 2 ≤ ‖residual A v x‖ * ‖A w‖ + ζ * √n * ‖w‖ := by
    have h := hls w hw
    have hsum : v - A z = residual A v x + (A u + A w) := by
      rw [← map_add, show u + w = signal x - z by unfold w; abel, map_sub, residual]
      abel
    rw [hsum, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq] at h
    have hcross := (hc u (W.starProjection_apply_mem _) w hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hζ) (norm_nonneg w))
    linarith only [h, (abs_le.mp hcross).1,
      (abs_le.mp (abs_real_inner_le_norm (residual A v x) (A w))).1]
  have hbound : ‖w‖ ≤ E := by
    refine (mul_le_mul_iff_right₀ hκ).mp ((hg w hw).trans ?_)
    rcases (norm_nonneg (A w)).eq_or_lt with h | h
    · rw [← h]
      exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hres) hκ
    apply (mul_le_mul_iff_left₀ h).mp
    apply (mul_le_mul_iff_right₀ hκ).mp
    linarith only [mul_le_mul_of_nonneg_left he hκ.le,
      mul_le_mul_of_nonneg_right hres h.le,
      mul_le_mul_of_nonneg_left (hg w hw) (show 0 ≤ ζ * √n by positivity)]
  exact ⟨hbound, by linarith only [norm_sub_norm_le (signal x - z) u, hu, hbound]⟩

theorem center_estimates (hκ : 0 < κ) (hres : ‖residual A v x‖ ≤ κ * E) :
    ‖signal x - center A κ v - (weak A κ).starProjection (signal x - center A κ v)‖ ≤ E ∧
      ‖signal x - center A κ v‖ ≤ √n + E := by
  refine center_estimates_of_cross _ (v := v) hκ (le_refl 0) (strong_gain hκ.le)
    (fun u hu w hw => by simp [channel_orthogonal u w hu hw]) (center_spec A κ v).1 ?_ ?_
  · intro w hw
    rw [(center_spec A κ v).2]
    exact (strongImage A κ).starProjection_inner_eq_zero _ _ (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
  · simpa using mul_le_mul_of_nonneg_left hres hκ.le

/-! ### The weak projector and truncated least squares are Borel

Use the selected basis only for the coordinate formulas. The definitions
of `weak` and `center` above are independent of this choice. -/

def gramOp (A : Map n) : Map n := (ContinuousLinearMap.adjoint A).comp A

def singVec (A : Map n) := chosen n (ContinuousLinearMap.id ℝ _, gramOp A)

theorem singVec_spec (A : Map n) : IsFrame (ContinuousLinearMap.id ℝ _) (gramOp A) (singVec A) := by
  apply chosen_spec
  let B := A.toLinearMap
  refine ⟨rightBasis B, (rightBasis B).orthonormal, fun _ => rfl, fun i => ?_⟩
  have he : gramOp A (rightBasis B i) = B.singularValues i ^ 2 • rightBasis B i := by
    change B.adjoint (B (rightBasis B i)) = _
    rw [B.sq_singularValues_fin finrank_euclideanSpace_fin i]
    exact B.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [ContinuousLinearMap.id_apply, he, real_inner_smul_left, real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one, one_pow, mul_one]

def singBasis (A : Map n) : OrthonormalBasis (Fin n) ℝ (Vec n) :=
  OrthonormalBasis.mk (singVec_spec A).1
    ((singVec_spec A).1.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Vec])).ge

theorem singVec_eq (A : Map n) (i : Fin n) :
    ContinuousLinearMap.adjoint A (A (singVec A i)) = ‖A (singVec A i)‖ ^ 2 • singVec A i := by
  have he := (singVec_spec A).2.2 i
  rw [ContinuousLinearMap.id_apply, gramOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at he
  exact he

theorem singVec_split (κ : ℝ) (A : Map n) (i : Fin n) :
    (‖A (singVec A i)‖ ≤ κ → singVec A i ∈ weak A κ) ∧
    (κ < ‖A (singVec A i)‖ → singVec A i ∈ (weak A κ)ᗮ) := by
  let B := A.toLinearMap
  let u := singVec A i
  have he (j : Fin n) (hj : ⟪rightBasis B j, u⟫ ≠ 0) : B.singularValues j = ‖A u‖ := by
    have hb : ContinuousLinearMap.adjoint A (A (rightBasis B j)) =
        B.singularValues j ^ 2 • rightBasis B j := by
      rw [B.sq_singularValues_fin finrank_euclideanSpace_fin j]
      exact B.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    apply (sq_eq_sq₀ (B.singularValues_nonneg _) (norm_nonneg _)).mp
    apply mul_right_cancel₀ hj
    rw [← real_inner_smul_left, ← hb, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right, show u = singVec A i from rfl, singVec_eq,
      real_inner_smul_right]
  constructor
  · intro h
    change u ∈ _
    rw [← (rightBasis B).sum_repr' u]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : ⟪rightBasis B j, u⟫ = 0
    · rw [hj, zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (he j hj).le.trans h, rfl⟩)
  · intro h
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact Classical.byContradiction fun hn => h.not_ge ((he j hn).symm.le.trans hj)
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]

theorem weak_projection (κ : ℝ) (A : Map n) :
    (weak A κ).starProjection = ∑ i, if ‖A (singVec A i)‖ ≤ κ then
      InnerProductSpace.rankOne ℝ (singVec A i) (singVec A i) else (0 : Map n) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : ∑ i, ⟪singVec A i, x⟫ • singVec A i = x := by
    simpa only [singBasis, OrthonormalBasis.coe_mk] using (singBasis A).sum_repr' x
  conv_lhs => rw [← hx]
  rw [map_sum, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  split
  next h => rw [Submodule.starProjection_eq_self_iff.mpr ((singVec_split κ A i).1 h),
    InnerProductSpace.rankOne_apply]
  next h =>
    have hz : (weak A κ).starProjection (singVec A i) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
        (by rw [sub_zero]; exact (singVec_split κ A i).2 (lt_of_not_ge h))
    rw [hz, smul_zero, zero_apply]

theorem center_formula (hκ : 0 ≤ κ) (A : Map n) (v : Vec n) :
    center A κ v = ∑ i, if ‖A (singVec A i)‖ ≤ κ then 0 else
      (⟪A (singVec A i), v⟫ / ‖A (singVec A i)‖ ^ 2) • singVec A i := by
  have hx := (singBasis A).sum_repr' (center A κ v)
  simp only [singBasis, OrthonormalBasis.coe_mk] at hx
  refine hx.symm.trans (sum_congr rfl fun i _ => ?_)
  split
  next h =>
    rw [((weak A κ).mem_orthogonal _).mp (center_spec A κ v).1 _ ((singVec_split κ A i).1 h),
      zero_smul]
  next h =>
    have hi := (singVec_split κ A i).2 (lt_of_not_ge h)
    have hm : A (singVec A i) ∈ strongImage A κ := Submodule.mem_map.mpr ⟨_, hi, rfl⟩
    congr 1
    rw [eq_div_iff (pow_ne_zero _ (hκ.trans_lt (lt_of_not_ge h)).ne'), mul_comm,
      ← real_inner_smul_left, ← singVec_eq, ContinuousLinearMap.adjoint_inner_left,
      (center_spec A κ v).2, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hm]

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Map n} {y : Ω → Vec n}

theorem measurable_eval (hT : Measurable T) (hy : Measurable y) :
    Measurable fun z => T z (y z) :=
  (show Continuous (fun p : Map n × Vec n => p.1 p.2) by fun_prop).measurable.comp (hT.prodMk hy)

theorem measurable_singVec (hT : Measurable T) (i : Fin n) :
    Measurable fun z => singVec (T z) i := by
  have h : Continuous (gramOp (n := n)) := by unfold gramOp; fun_prop
  exact (measurable_pi_apply i).comp ((measurable_chosen n).comp
    (measurable_const.prodMk (h.measurable.comp hT)))

theorem measurable_weak (κ : ℝ) (hT : Measurable T) :
    Measurable fun z => (weak (T z) κ).starProjection := by
  simp_rw [weak_projection κ]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi := measurable_singVec hT i
  have hr : Continuous (fun x : Vec n => InnerProductSpace.rankOne ℝ x x) := by
    refine continuous_clm_apply.mpr fun v => ?_
    simp only [InnerProductSpace.rankOne_apply]
    have hid : Continuous fun x : Vec n => x := continuous_id
    have hv : Continuous fun x : Vec n => ⟪x, v⟫ := hid.inner continuous_const
    exact hv.smul hid
  exact Measurable.ite (measurableSet_le (measurable_eval hT hi).norm measurable_const)
    (hr.measurable.comp hi) measurable_const

theorem measurable_center (hκ : 0 ≤ κ) (hT : Measurable T) (hy : Measurable y) :
    Measurable fun z => center (T z) κ (y z) := by
  simp_rw [center_formula hκ]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi := measurable_singVec hT i
  have ha := measurable_eval hT hi
  exact Measurable.ite (measurableSet_le ha.norm measurable_const) measurable_const
    (((ha.inner hy).div (ha.norm.pow_const 2)).smul hi)

end Measurability

def best (A : Map n) (v : Vec n) (p₀ : Word n) (S : Finset (Word n)) : Word n :=
  (exists_min_image (insert p₀ S) (fun p => ‖residual A v p‖) (insert_nonempty _ _)).choose

theorem best_le (A : Map n) (v : Vec n) (p₀ : Word n) (S : Finset (Word n)) (q : Word n)
    (hq : q ∈ S) : ‖residual A v (best A v p₀ S)‖ ≤ ‖residual A v q‖ :=
  (exists_min_image (insert p₀ S) (fun p => ‖residual A v p‖) (insert_nonempty _ _)).choose_spec.2
    q (mem_insert_of_mem hq)

def decodeFrom (W : Submodule ℝ (Vec n)) (z : Vec n) (A : Map n) (v : Vec n) (p₀ : Word n)
    (J : ℕ) (θ : ℝ) (d : ℕ) (B : Masks W := frame W) : Word n :=
  let η := (J : ℝ)⁻¹
  let S := candidates W J θ (√n * η) η (J ^ 2) d z B
  let p := best A v p₀ S
  best A v p (tree (repairStep A v η (J ^ 14)) (J ^ 8) p)

/-- Exact-arithmetic version, retaining only eigenvectors above the cutoff
and discarding ties that would overflow a repair node. Neither pruning rule
removes the guaranteed path. No input to `decode` depends on a target word. -/
def decode (A : Map n) (v : Vec n) (p₀ : Word n) (J : ℕ) (θ : ℝ) (d : ℕ) : Word n :=
  decodeFrom (weak A (J : ℝ)⁻¹) (center A (J : ℝ)⁻¹ v) A v p₀ J θ d

/-! ### Measurability of the bounded searches

For a set of intermediate real centers it is not sufficient to show
measurability of membership of each fixed center. Instead, pull a Borel
test back through every branch of the finite search. -/

section SearchMeasurability

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Map n} {y : Ω → Vec n}
  {U : Ω → Submodule ℝ (Vec n)} {p₀ : Ω → Word n}

private theorem measurable_round (hy : Measurable y) : Measurable (fun z => roundWord (y z)) :=
  measurable_rounding.comp (show Measurable (fun z => WithLp.ofLp (y z)) by fun_prop)

private theorem measurable_signal (hp : Measurable p₀) : Measurable (fun z => signal (p₀ z)) :=
  (measurable_of_finite signal).comp hp

private theorem measurable_records (hU : Measurable fun z => (U z).starProjection)
    (η : ℝ) (d : ℕ) (R : ℝ) (hy : Measurable y) (q : Word n) :
    Measurable (fun z => q ∈ records (U z) η d R (y z)) := by
  induction d generalizing R y with
  | zero =>
    simp only [records, mem_singleton]
    exact measurable_const.eq (measurable_round hy)
  | succ d ih =>
    simp only [records, mem_insert]
    refine (measurable_const.eq (measurable_round hy)).or (ih _ ?_)
    have hc : Measurable (fun z => correction (y z)) :=
      measurable_signal (measurable_round ((measurable_signal (measurable_round hy)).sub hy))
    exact hy.add ((measurable_const (a := η * R)).smul
      ((measurable_const (a := (√n)⁻¹)).smul (measurable_eval hU hc)))

private theorem measurable_dimension (hU : Measurable fun z => (U z).starProjection) :
    Measurable fun z => Module.finrank ℝ (U z) := by
  have h : Measurable fun z =>
      ∑ i, ‖(U z).starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 :=
    Finset.measurable_sum _ fun i _ => (measurable_eval hU measurable_const).norm.pow_const _
  simp_rw [GaussianTails.projection_trace] at h
  simpa only [Nat.floor_natCast] using h.nat_floor

private theorem measurable_direction_test (hU : Measurable fun z => (U z).starProjection)
    (J : ℕ) (θ : ℝ) (hy : Measurable y)
    (R : Ω → Vec n → Prop) (hR : ∀ v : Ω → Vec n, Measurable v → Measurable fun z => R z (v z)) :
    Measurable fun z => ∃ u ∈ directions (U z) (frame (U z)) J θ (y z), R z u := by
  let D := fun z => (diag (mask (y z))).toContinuousLinearMap
  have hm : Measurable fun z => mask (y z) := by
    unfold mask meanSq
    exact measurable_rounding.comp (by fun_prop)
  have hD : Measurable D :=
    (measurable_of_finite (fun s : Word n => (diag s).toContinuousLinearMap)).comp hm
  let b := fun d z => chosen d ((U z).starProjection, D z)
  let S := fun d z => univ.filter fun i : Fin d => θ < |⟪D z (b d z i), b d z i⟫|
  let F := fun d z => ∃ i ∈ (if (S d z).card ≤ J then S d z else ∅), R z (b d z i)
  have hF (d : ℕ) : Measurable (F d) := by
    have hb (i : Fin d) : Measurable fun z => b d z i :=
      (measurable_pi_apply i).comp ((measurable_chosen d).comp (hU.prodMk hD))
    have hs : Measurable (S d) := by
      refine measurable_finset_iff.mpr fun i => ?_
      simp only [S, mem_filter, mem_univ, true_and]
      exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
        (((measurable_eval hD (hb i)).inner (hb i)).abs))
    have ht := (measurable_of_finite (fun s : Finset (Fin d) =>
      if s.card ≤ J then s else ∅)).comp hs
    exact Measurable.exists fun i => ((measurable_finset_mem i).comp ht).and (hR _ (hb i))
  have hu := measurable_switch (measurable_dimension hU) F hF
  have hv := measurable_eval hU (measurable_eval hD hy)
  have hw := hR (fun z => NormedSpace.normalize ((U z).starProjection (D z (y z))))
    (hv.norm.inv.smul hv)
  simp only [directions, exists_mem_insert, exists_mem_image, selected, frame_val]
  exact hw.or hu

private theorem exists_biUnion {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (P : β → Prop) :
    (∃ x ∈ s.biUnion f, P x) ↔ ∃ a ∈ s, ∃ x ∈ f a, P x := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hx
    exact ⟨a, ha, x, hx, h⟩
  · rintro ⟨a, ha, x, hx, h⟩
    exact ⟨x, mem_biUnion.mpr ⟨a, ha, hx⟩, h⟩

set_option maxHeartbeats 600000 in
private theorem measurable_candidates (hU : Measurable fun z => (U z).starProjection)
    (J : ℕ) (θ l η : ℝ) (c d : ℕ) (hy : Measurable y) :
    Measurable fun z => candidates (U z) J θ l η c d (y z) := by
  refine measurable_finset_iff.mpr fun q => ?_
  simp only [candidates, mem_biUnion]
  induction c generalizing y with
  | zero =>
    simp only [tree, mem_singleton, exists_eq_left]
    exact measurable_records hU η d _ hy q
  | succ c ih =>
    let G := fun z u => ∃ w ∈ tree (coarseStep (U z) (frame (U z)) J θ l) c u,
      q ∈ records (U z) η d (√n) w
    simp only [tree, exists_biUnion, coarseStep, exists_mem_insert, mem_singleton, exists_eq_left]
    refine (ih hy).or (measurable_direction_test hU J θ hy
      (fun z u => G z (y z + l • u) ∨ G z (y z - l • u)) ?_)
    intro u hu
    have hl : Measurable fun z => l • u z := (measurable_const (a := l)).smul hu
    exact (ih (hy.add hl)).or (ih (hy.sub hl))

private theorem measurable_best (hT : Measurable T) (hy : Measurable y)
    (hp : Measurable p₀) {S : Ω → Finset (Word n)} (hs : Measurable S) :
    Measurable fun z => best (T z) (y z) (p₀ z) (S z) := by
  have ht := (measurable_of_finite (fun a : Word n × Finset (Word n) => insert a.1 a.2)).comp
    (hp.prodMk hs)
  have hc (r : Word n) : Measurable fun z => ‖residual (T z) (y z) r‖ :=
    (hy.sub (measurable_eval hT measurable_const)).norm
  exact measurable_finite_choice
    (fun z => exists_min_image (insert (p₀ z) (S z)) (fun r => ‖residual (T z) (y z) r‖)
      (insert_nonempty _ _)) fun q => ((measurable_finset_mem q).comp ht).and
        (Measurable.forall fun r => ((measurable_finset_mem r).comp ht).imp
          (measurableSet_setOfPred.mp (measurableSet_le (hc q) (hc r))))

private theorem measurable_repair (hT : Measurable T) (hy : Measurable y)
    (τ : ℝ) (w d : ℕ) (p : Word n) (q : Word n) :
    Measurable fun z => q ∈ tree (repairStep (T z) (y z) τ w) d p := by
  induction d generalizing p with
  | zero => simp only [tree, mem_singleton]; exact measurable_const
  | succ d ih =>
    have hg := measurable_eval (ContinuousLinearMap.adjoint.continuous.measurable.comp hT)
      (hy.sub (measurable_eval hT (measurable_const (a := signal p))))
    have hf (i : Fin n) : Measurable fun z => score (T z) (y z) p i := by
      unfold score
      exact measurable_const.mul ((show Continuous (fun v : Vec n => v i) by fun_prop).measurable.comp hg)
    have ht : Measurable fun z => top (score (T z) (y z) p) τ w := by
      refine measurable_finset_iff.mpr fun i => ?_
      simp only [top, mem_filter, mem_univ, true_and]
      refine (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hf i))).and ?_
      refine (measurable_of_finite (fun s : Finset (Fin n) => s.card ≤ w)).comp ?_
      refine measurable_finset_iff.mpr fun j => ?_
      simp only [mem_filter, mem_univ, true_and]
      exact measurableSet_setOfPred.mp (measurableSet_le (hf i) (hf j))
    have hu := (measurable_of_finite (fun s : Finset (Fin n) =>
      insert p (s.image fun i => Function.update p i (!p i)))).comp ht
    simp only [tree, mem_biUnion]
    exact Measurable.exists fun r => ((measurable_finset_mem r).comp hu).and (ih r)

theorem measurable_decodeFrom {c : Ω → Vec n} (hU : Measurable fun z => (U z).starProjection)
    (hc : Measurable c) (hT : Measurable T) (hy : Measurable y) (hp : Measurable p₀)
    (J : ℕ) (θ : ℝ) (d : ℕ) :
    Measurable fun z => decodeFrom (U z) (c z) (T z) (y z) (p₀ z) J θ d := by
  let η := (J : ℝ)⁻¹
  let p := fun z => best (T z) (y z) (p₀ z) (candidates (U z) J θ (√n * η) η (J ^ 2) d (c z))
  have h : Measurable p := measurable_best hT hy hp (measurable_candidates hU _ _ _ _ _ _ hc)
  refine measurable_best hT hy h (measurable_switch h
    (fun r z => tree (repairStep (T z) (y z) η (J ^ 14)) (J ^ 8) r) ?_)
  exact fun r => measurable_finset_iff.mpr (measurable_repair hT hy _ _ _ r)

theorem measurable_decode (hT : Measurable T) (hy : Measurable y) (hp : Measurable p₀)
    (J : ℕ) (θ : ℝ) (d : ℕ) :
    Measurable fun z => decode (T z) (y z) (p₀ z) J θ d :=
  measurable_decodeFrom (measurable_weak (J : ℝ)⁻¹ hT)
    (measurable_center (by positivity) hT hy) hT hy hp J θ d

end SearchMeasurability

structure GeometryAt (A : Map n) (J : ℕ) (δ θ : ℝ) (U : Submodule ℝ (Vec n)) : Prop where
  op : ‖A‖ ≤ √J
  gain : DiscreteGain A δ
  separated : Separated U δ
  incompressible : Incompressible U δ
  sparse : SparseFrames U θ J

abbrev Geometry (A : Map n) (J : ℕ) (δ θ : ℝ) :=
  GeometryAt A J δ θ (weak A (J : ℝ)⁻¹)

def Thin (A : Map n) (J : ℕ) (U : Submodule ℝ (Vec n)) : Prop :=
  ∀ u ∈ U, ‖A u‖ ≤ 2 * (J : ℝ)⁻¹ * ‖u‖

/-- The event tests *every* low-gain space, even one selected from the
data. In particular it need not be spanned by exact singular vectors. -/
def UniformGeometry (A : Map n) (J : ℕ) (δ θ : ℝ) : Prop :=
  ∀ U, Thin A J U → GeometryAt A J δ θ U

theorem UniformGeometry.exact_space (h : UniformGeometry A J δ θ) : Geometry A J δ θ := by
  refine h _ fun u hu => (weak_gain (by positivity) u hu).trans ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
    (norm_nonneg u)

/-! ### Fixed test planes for the random channel

An operator cutoff much smaller than `√J` lets us test *fixed* planes
before drawing the channel, instead of conditioning on the singular space.
The two-sign planes also cover all differences needed in the repair tree. -/

def pairPlane (x y : Word n) :=
  Submodule.span ℝ (↑({signal x, signal y} : Finset (Vec n)) : Set (Vec n))

def coordPlane (S : Finset (Fin n)) :=
  Submodule.span ℝ (↑(S.image fun i => EuclideanSpace.single i (1 : ℝ)) : Set (Vec n))

def planes (n : ℕ) : Finset (Submodule ℝ (Vec n)) :=
  (univ.image fun p : Word n × Word n => pairPlane p.1 p.2) ∪
    ((univ.filter fun S : Finset (Fin n) => 4 * S.card ≤ n).image coordPlane)

theorem planes_card (hn : 0 < n) : (planes n).card ≤ 8 ^ n := by
  unfold planes
  refine card_union_le _ _ |>.trans ((Nat.add_le_add card_image_le
    (card_image_le.trans (card_filter_le _ _))).trans ?_)
  simp only [card_univ, Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_finset, ← mul_pow]
  calc
    _ ≤ 4 ^ n + 4 ^ n := by gcongr <;> norm_num
    _ = 2 * 4 ^ n := (two_mul _).symm
    _ ≤ 2 ^ n * 4 ^ n := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = 8 ^ n := by rw [← mul_pow]; norm_num

theorem planes_rank (hn : 8 ≤ n) (U : Submodule ℝ (Vec n)) (hU : U ∈ planes n) :
    4 * Module.finrank ℝ U ≤ n := by
  rcases mem_union.mp hU with h | h
  · obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp h
    have hr : Module.finrank ℝ (pairPlane x y) ≤ 2 :=
      (finrank_span_finset_le_card _).trans ((card_insert_le _ _).trans (by simp))
    change 4 * Module.finrank ℝ (pairPlane x y) ≤ n
    omega
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    have hr : Module.finrank ℝ (coordPlane S) ≤ S.card :=
      (finrank_span_finset_le_card _).trans card_image_le
    exact (Nat.mul_le_mul_left 4 hr).trans (mem_filter.mp hS).2

theorem pair_mem (x y : Word n) (a : ℝ) :
    pairPlane x y ∈ planes n ∧ signal x - a • signal y ∈ pairPlane x y := by
  refine ⟨mem_union_left _ (mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩), ?_⟩
  exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem coord_mem (v : Vec n) (S : Finset (Fin n)) (hs : 4 * S.card ≤ n) :
    ∃ w ∈ coordPlane S, coordPlane S ∈ planes n ∧
      ‖v - w‖ ^ 2 = ∑ i, if i ∈ S then 0 else v i ^ 2 := by
  let w := ∑ i ∈ S, v i • EuclideanSpace.single i (1 : ℝ)
  refine ⟨w, Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_image.mpr ⟨i, hi, rfl⟩))),
    mem_union_right _ (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩), ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [w, Pi.single_apply, hi]

theorem distance_of_gain {R : ℝ} (hR : 1 ≤ R) (hop : ‖A‖ ≤ R)
    (hδ : 0 < δ) (hd : 6 * δ ≤ 1) (hk : κ ≤ δ)
    (u v : Vec n) (hu : ‖A u‖ ≤ κ * ‖u‖) (hv : 8 * R * δ * ‖v‖ ≤ ‖A v‖) :
    3 * δ * ‖u‖ ≤ ‖u - v‖ := by
  by_contra! h
  have hR0 : 0 < R := by linarith
  have ht : ‖u‖ < 2 * ‖v‖ := by
    linarith only [norm_sub_norm_le u v, h, mul_le_mul_of_nonneg_right hd (norm_nonneg u)]
  have hv' : ‖A v‖ ≤ ‖A u‖ + R * ‖u - v‖ := by
    have h₁ := (A.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    rw [map_sub, norm_sub_rev] at h₁
    linarith only [norm_sub_norm_le (A v) (A u), h₁]
  have hu' : ‖A u‖ ≤ R * δ * ‖u‖ :=
    hu.trans (mul_le_mul_of_nonneg_right
      (hk.trans (le_mul_of_one_le_left hδ.le hR)) (norm_nonneg _))
  linarith only [hv, hv', hu', mul_lt_mul_of_pos_left ht (mul_pos hR0 hδ),
    mul_lt_mul_of_pos_left h hR0]

theorem geometry_of_plane_gain {R : ℝ} (hR : 1 ≤ R) (hRJ : R ≤ √J) (hop : ‖A‖ ≤ R)
    (hδ : 0 < δ) (hd : 6 * δ ≤ 1) (hk : 2 * (J : ℝ)⁻¹ ≤ δ)
    (hg : ∀ U ∈ planes n, ∀ v ∈ U, 8 * R * δ * ‖v‖ ≤ ‖A v‖)
    (hs : ∀ U, Thin A J U → SparseFrames U θ J) : UniformGeometry A J δ θ := by
  intro U hU
  have hdist := distance_of_gain hR hop hδ hd hk
  refine ⟨hop.trans hRJ, ?_, ?_, ?_, hs U hU⟩
  · intro x y
    obtain ⟨hu, hv⟩ := pair_mem x y 1
    rw [one_smul] at hv
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hδ.le (by linarith : 1 ≤ 8 * R)) (norm_nonneg _)) (hg _ hu _ hv)
  · intro u hu x y a
    obtain ⟨hw, hv⟩ := pair_mem x y a
    exact hdist _ _ (hU u hu) (hg _ hw _ hv)
  · intro u hu S hS
    obtain ⟨w, hw, hV, he⟩ := coord_mem u S hS
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (hdist _ _ (hU u hu) (hg _ hV _ hw)) 2

/-- These are dimension-only inequalities, not probability or decoding hypotheses.
The convenient alignment `3√n/J` gives a decrease of `5n/J²` per level. -/
structure Sizes (n J : ℕ) (δ θ : ℝ) (d : ℕ) : Prop where
  jpos : 0 < J
  dpos : 0 < δ
  threshold : (J : ℝ)⁻¹ < δ ^ 2
  threshold_floor : (J : ℝ)⁻¹ ≤ θ
  coarse : CoarseScale n J δ θ (δ * √n / 100) (3 * J ^ 2) (3 * (√n * (J : ℝ)⁻¹)) (√n * (J : ℝ)⁻¹)
  refine : RefineScale n δ (δ * √n / 100) (3 * J ^ 2) (J ^ 3) (J : ℝ)⁻¹
  initial : 3 * (J : ℝ) ^ 2 ≤ √n
  near : δ * √n / 100 ≤ √n
  rounds : (1 - ((J : ℝ)⁻¹) ^ 2) ^ d * √n ≤ (J : ℝ) ^ 3
  depth : 2 * J + √J * (2 * (J : ℝ) ^ 3) ≤ δ * (2 * √((J : ℝ) ^ 8))
  width : (√J * (J + √J * (2 * √((J : ℝ) ^ 8)))) ^ 2 ≤ (J : ℝ) ^ 14 * (δ ^ 2) ^ 2

def rounds (n J : ℕ) := ⌈(J : ℝ) ^ 2 * Real.log n⌉₊

theorem rounds_sufficient (hn : 0 < n) (hj : 0 < J) :
    (1 - ((J : ℝ)⁻¹) ^ 2) ^ rounds n J * √n ≤ (J : ℝ) ^ 3 := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hj1 : 1 ≤ (J : ℝ) := by exact_mod_cast hj
  have he : 0 ≤ 1 - ((J : ℝ)⁻¹) ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hj1))
  have h : 1 - ((J : ℝ)⁻¹) ^ 2 ≤ Real.exp (-((J : ℝ)⁻¹ ^ 2)) := by
    linarith only [Real.add_one_le_exp (-((J : ℝ)⁻¹ ^ 2))]
  have hb : (rounds n J : ℝ) * (-((J : ℝ)⁻¹ ^ 2)) ≤ -Real.log n := by
    have hd : (J : ℝ) ^ 2 * Real.log n ≤ rounds n J := Nat.le_ceil _
    rw [mul_neg, neg_le_neg_iff, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rwa [mul_comm]
  have hp := (pow_le_pow_left₀ he h (rounds n J))
  rw [← Real.exp_nat_mul] at hp
  have hq := hp.trans (Real.exp_le_exp.mpr hb)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hq
  refine (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)).trans
    (le_trans ?_ (one_le_pow₀ hj1))
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hn1 (by decide)⟩

/-- Uniform finite slack for all three list stages. Only the final gap
depends on the relative exponents of the two spectral cutoffs. -/
theorem sizes_of_slack (hn : 0 < n) (hj : 0 < J) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hhigh : 3 * (J : ℝ) ^ 3 ≤ √n) (hsmall : 1000 * √J ≤ J * δ ^ 2)
    (hθ : (J : ℝ)⁻¹ ≤ θ) (hgap : 1000000 * θ < δ ^ 4) :
    Sizes n J δ θ (rounds n J) := by
  let X := √n
  let j := (J : ℝ)
  let η := j⁻¹
  have hX : 0 < X := by unfold X; positivity
  have hj0 : 0 < j := by unfold j; positivity
  have hj1 : 1 ≤ j := by unfold j; exact_mod_cast hj
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ hj1
  have ht : 0 < θ := hη.trans_le hθ
  have hsj := Real.one_le_sqrt.mpr hj1
  have hd2 : δ ^ 2 ≤ δ := by nlinarith
  have hjd : 1000 ≤ j * δ ^ 2 := le_trans (by linarith only [hsj] : (1000 : ℝ) ≤ 1000 * √j)
    hsmall
  have hjd' := hjd.trans (mul_le_mul_of_nonneg_left hd2 hj0.le)
  have heta : 1000 * η ≤ δ ^ 2 := by
    unfold η
    rw [mul_inv_le_iff₀ hj0, mul_comm (δ ^ 2)]
    exact hjd
  have hE : 3 * j ^ 2 ≤ X * η := by
    unfold η
    rw [← div_eq_mul_inv, le_div_iff₀ hj0, mul_assoc, ← pow_succ]
    exact hhigh
  have hE' := hE.trans (mul_le_of_le_one_right hX.le hη1)
  have hsqrt : √(j ^ 8) = j ^ 4 := by
    rw [show j ^ 8 = (j ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨hj, hd, by linarith only [heta, hη], hθ, ?_, ?_, hE', ?_,
    rounds_sufficient hn hj, ?_, ?_⟩
  · refine ⟨hd.le, ht.le, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · change (1 + 3 * δ) * (3 * j ^ 2) ≤ 2 * δ * (δ * X / 100)
      refine (mul_le_mul (show 1 + 3 * δ ≤ 4 by linarith) hE (by positivity) (by norm_num)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right heta hX.le, mul_pos hX hη]
    · change 4 * X * (3 * j ^ 2) + 2 * (3 * j ^ 2) ^ 2 +
        2 * (2 * (X + 2 * X) * (3 * (X * η))) +
        (2 * θ * (2 * X) ^ 2 + j * (2 * (3 * (X * η)) ^ 2)) < (δ * (δ * X / 100)) ^ 2
      have h1 := mul_le_mul_of_nonneg_left hE hX.le
      have h2 := mul_le_mul hE' hE (by positivity) hX.le
      have h3 : j * η ^ 2 = η := by unfold η; field_simp
      have h4 := mul_le_mul_of_nonneg_left hθ (sq_nonneg X)
      have h5 := mul_lt_mul_of_pos_left hgap (sq_pos_of_pos hX)
      linarith only [h1, h2, congrArg (X ^ 2 * ·) h3, h4, h5, mul_pos ht (sq_pos_of_pos hX)]
    · change 0 < 2 * (X * η) * (3 * (X * η)) - (X * η) ^ 2
      nlinarith only [sq_pos_of_pos (mul_pos hX hη)]
  · refine ⟨hn, hd.le, by positivity, hη.le, by linarith only [heta, hd2, hd'],
      by linarith only [heta, hd2, hη], ?_, ?_, ?_, ?_⟩
    · linarith only [mul_pos hd hX]
    · have h : 12 * (δ + 2) ≤ δ * j := by linarith only [hd', hjd']
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ X * j ^ 2 by positivity)]
    · linarith only [mul_le_mul_of_nonneg_right (by linarith only [heta, hd2, hη] :
        100 * η ≤ δ) hX.le]
    · linarith only [mul_le_mul_of_nonneg_right heta hX.le, mul_pos hη hX]
  · linarith only [mul_le_mul_of_nonneg_right hd' hX.le, hX]
  · change 2 * j + √j * (2 * j ^ 3) ≤ δ * (2 * √(j ^ 8))
    rw [hsqrt]
    have h1 : j ≤ √j * j ^ 3 :=
      (le_self_pow₀ hj1 (by decide)).trans (le_mul_of_one_le_left (by positivity) hsj)
    have h2 : 2 * √j ≤ j * δ :=
      le_trans (by linarith only [hsmall, hsj]) (mul_le_mul_of_nonneg_left hd2 hj0.le)
    linarith only [h1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ j ^ 3 by positivity)]
  · change (√j * (j + √j * (2 * √(j ^ 8)))) ^ 2 ≤ j ^ 14 * (δ ^ 2) ^ 2
    rw [hsqrt, show j ^ 14 * (δ ^ 2) ^ 2 = (j ^ 7 * δ ^ 2) ^ 2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    have h1 : j ≤ √j * j ^ 4 :=
      (le_self_pow₀ hj1 (by decide)).trans (le_mul_of_one_le_left (by positivity) hsj)
    have h2 : √j * (j + √j * (2 * j ^ 4)) ≤ 3 * j ^ 5 := by
      refine (mul_le_mul_of_nonneg_left (show j + √j * (2 * j ^ 4) ≤ 3 * √j * j ^ 4 by
        linarith only [h1]) (Real.sqrt_nonneg _)).trans_eq ?_
      linear_combination 3 * j ^ 4 * Real.sq_sqrt hj0.le
    have h3 : 3 ≤ j ^ 2 * δ ^ 2 :=
      (le_trans (by norm_num : (3 : ℝ) ≤ 1000) hjd).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hj1 (by decide)) (sq_nonneg δ))
    linarith only [h2, mul_le_mul_of_nonneg_right h3 (show 0 ≤ j ^ 5 by positivity)]

theorem decodeFrom_optimal {z : Vec n} {d : ℕ} {B : Masks W} (sz : Sizes n J δ θ d)
    (hb : MaskAccuracy W B θ)
    (hop : ‖A‖ ≤ √J) (hg : DiscreteGain A δ) (hsep : Separated W δ)
    (hw : Incompressible W δ) (hs : SparseFrames W θ J)
    (hinit : ‖signal x - z - W.starProjection (signal x - z)‖ ≤ 3 * (J : ℝ) ^ 2 ∧
      ‖signal x - z‖ ≤ √n + 3 * (J : ℝ) ^ 2)
    (hbest : ∀ q, ‖residual A v x‖ ≤ ‖residual A v q‖)
    (hres : ‖residual A v x‖ ≤ J) (p₀ : Word n) :
    ∀ q, ‖residual A v (decodeFrom W z A v p₀ J θ d B)‖ ≤ ‖residual A v q‖ := by
  have hj : (0 : ℝ) < J := by exact_mod_cast sz.jpos
  let η := (J : ℝ)⁻¹
  let S := candidates W J θ (√n * η) η (J ^ 2) d z B
  let p := best A v p₀ S
  have hdist : ‖signal x - z‖ ≤ 2 * √n := by linarith only [hinit.2, sz.initial]
  have hm : x ∈ tree (repairStep A v η (J ^ 14)) (J ^ 8) p := by
    refine spectral_list_exact _ hb hsep hs hw hg sz.coarse
      sz.refine sz.dpos (by positivity) sz.threshold sz.near hbest z (J ^ 2) d hdist hinit.1 ?_
      sz.rounds (best_le A v p₀ S) ?_ ?_
    · have hstep : (J : ℝ) ^ 2 * (2 * (√n * η) * (3 * (√n * η)) - (√n * η) ^ 2) =
          5 * (√n) ^ 2 := by unfold η; field_simp; ring
      rw [Nat.cast_pow, hstep]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hdist 2, sq_nonneg (δ * √n / 100),
        sq_nonneg (√n)]
    · rw [Nat.cast_pow]
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hres (by norm_num))
        (mul_le_mul_of_nonneg_right hop (by positivity))) sz.depth
    · rw [Nat.cast_pow, Nat.cast_pow]
      refine le_trans ?_ sz.width
      gcongr
  exact fun q => (best_le _ _ p _ x hm).trans (hbest q)

theorem decode_optimal {d : ℕ} (sz : Sizes n J δ θ d) (geo : Geometry A J δ θ)
    (hbest : ∀ q, ‖residual A v x‖ ≤ ‖residual A v q‖)
    (hres : ‖residual A v x‖ ≤ J) (p₀ : Word n) :
    ∀ q, ‖residual A v (decode A v p₀ J θ d)‖ ≤ ‖residual A v q‖ := by
  have hj : (0 : ℝ) < J := by exact_mod_cast sz.jpos
  refine decodeFrom_optimal _ sz (exact_masks _ _) geo.op geo.gain geo.separated geo.incompressible
    geo.sparse (center_estimates (inv_pos.mpr hj) (hres.trans ?_)) hbest hres p₀
  field_simp
  linarith

/-! ### Approximate diagonalizations

The span is selected by the *computed* Rayleigh quotients. The uniform
geometry event avoids transporting bases through a gap between adjacent
singular values. Only the Gram off-diagonal error enters the center bound. -/

abbrev Basis (n : ℕ) := OrthonormalBasis (Fin n) ℝ (Vec n)

def screened (A : Map n) (b : Basis n) (κ : ℝ) :=
  Submodule.span ℝ {u | ∃ i, ‖A (b i)‖ ≤ κ ∧ b i = u}

theorem screened_estimates (b : Basis n) {ζ : ℝ} (hκ : 0 < κ) (hζ : 0 ≤ ζ)
    (hsmall : ζ ≤ κ ^ 2 / 4) (hgram : offDiagSq b (gramOp A).toLinearMap ≤ ζ ^ 2) :
    (∀ u ∈ screened A b κ, ‖A u‖ ≤ 2 * κ * ‖u‖) ∧
    (∀ w ∈ (screened A b κ)ᗮ, κ / 2 * ‖w‖ ≤ ‖A w‖) ∧
    (∀ u ∈ screened A b κ, ∀ w ∈ (screened A b κ)ᗮ,
      |⟪A u, A w⟫| ≤ ζ * ‖u‖ * ‖w‖) := by
  let U := screened A b κ
  have he (u w : Vec n) :
      |⟪A u, A w⟫ - ∑ i, ‖A (b i)‖ ^ 2 * (⟪b i, u⟫ * ⟪b i, w⟫)| ≤ ζ * (‖u‖ * ‖w‖) := by
    simpa only [gramOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] using
        form_error b _ hζ hgram u w
  have hq (u : Vec n) :
      |‖A u‖ ^ 2 - ∑ i, ‖A (b i)‖ ^ 2 * ⟪b i, u⟫ ^ 2| ≤ ζ * ‖u‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, ← sq] using he u u
  have hlow (u : Vec n) (hu : u ∈ U) (i) (hi : κ < ‖A (b i)‖) : ⟪b i, u⟫ = 0 := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact b.orthonormal.2 (show i ≠ j by rintro rfl; exact hi.not_ge hj)
    | zero => exact inner_zero_right _
    | add _ _ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [real_inner_smul_right, h, mul_zero]
  have hhigh (w : Vec n) (hw : w ∈ Uᗮ) (i) (hi : ‖A (b i)‖ ≤ κ) : ⟪b i, w⟫ = 0 :=
    (U.mem_orthogonal w).mp hw _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  refine ⟨fun u hu => ?_, fun w hw => ?_, fun u hu w hw => ?_⟩
  · have h : ∑ i, ‖A (b i)‖ ^ 2 * ⟪b i, u⟫ ^ 2 ≤ κ ^ 2 * ‖u‖ ^ 2 := by
      rw [← b.sum_sq_inner_right, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases le_or_gt ‖A (b i)‖ κ with hi | hi
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (sq_nonneg _)
      · simp [hlow u hu i hi]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h, (abs_le.mp (hq u)).2, mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖),
      sq_nonneg (κ * ‖u‖)]
  · have h : κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ i, ‖A (b i)‖ ^ 2 * ⟪b i, w⟫ ^ 2 := by
      rw [← b.sum_sq_inner_right, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases le_or_gt ‖A (b i)‖ κ with hi | hi
      · simp [hhigh w hw i hi]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le hi.le _) (sq_nonneg _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [h, (abs_le.mp (hq w)).1, mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖w‖),
      sq_nonneg (κ * ‖w‖)]
  · have h : ∑ i, ‖A (b i)‖ ^ 2 * (⟪b i, u⟫ * ⟪b i, w⟫) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases le_or_gt ‖A (b i)‖ κ with hi | hi
      · simp [hhigh w hw i hi]
      · simp [hlow u hu i hi]
    simpa only [h, sub_zero, mul_assoc] using he u w

def precision (n : ℕ) := ((n : ℝ) ^ 6)⁻¹

section QR

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Entrywise Gram accuracy controls every triangular QR, independently
of the signs chosen for its diagonal. The argument also rules out a zero
pivot, so there are no arbitrary completion vectors in the corrected frame. -/
theorem qr_stability (q : OrthonormalBasis (Fin d) ℝ F) (f : Fin d → F)
    (ht : ∀ i j, i < j → ⟪q j, f i⟫ = 0) (hd : d ≤ n) (hn : 1 ≤ (n : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 16 * n * ε ≤ 1)
    (hg : ∀ i j, |⟪f i, f j⟫ - (if i = j then 1 else 0)| ≤ ε) :
    ∀ i, 1 / 2 ≤ |⟪q i, f i⟫| ∧ ‖f i - ⟪q i, f i⟫ • q i‖ ≤ n * (4 * ε) := by
  let r := fun i j => ⟪q i, f j⟫
  have he : ε ≤ 1 / 4 := by linarith only [hs, hε, mul_le_mul_of_nonneg_right hn hε]
  have hc (i : Fin d) : ((univ.erase i).card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (univ.erase i)).trans (by simpa using hd)
  have hb (i : Fin d) : 1 / 2 ≤ |r i i| ∧ ∀ j, i < j → |r i j| ≤ 4 * ε := by
    apply wellFounded_lt.induction i
    intro i ih
    have herr (j) (hij : i ≤ j) : |⟪f i, f j⟫ - r i i * r i j| ≤ ε := by
      have hsum : ⟪f i, f j⟫ = ∑ k, r k i * r k j := by
        rw [← q.sum_inner_mul_inner]
        exact sum_congr rfl fun k _ => congrArg (· * r k j) (real_inner_comm _ _)
      rw [hsum, ← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right]
      have hk (k) (hk : k ∈ univ.erase i) : |r k i * r k j| ≤ (4 * ε) ^ 2 := by
        rcases (mem_erase.mp hk).1.lt_or_gt with h | h
        · rw [abs_mul, sq]
          exact mul_le_mul ((ih k h).2 _ h) ((ih k h).2 _ (h.trans_le hij))
            (abs_nonneg _) (by positivity)
        · rw [show r k i = 0 from ht _ _ h, zero_mul, abs_zero]
          exact sq_nonneg _
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hs hε]
    have hp : 1 / 2 ≤ |r i i| := by
      have h := hg i i
      rw [ite_eq_left rfl] at h
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs]
      linarith only [he, (abs_le.mp h).1, (abs_le.mp (herr i le_rfl)).2]
    refine ⟨hp, fun j hij => ?_⟩
    have h := hg i j
    rw [ite_eq_right hij.ne, sub_zero] at h
    have hprod : |r i i * r i j| ≤ 2 * ε := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (herr j hij.le)
      obtain ⟨h₃, h₄⟩ := abs_le.mp h
      exact abs_le.mpr ⟨by linarith only [h₂, h₃], by linarith only [h₁, h₄]⟩
    rw [abs_mul] at hprod
    linarith only [hprod, mul_le_mul_of_nonneg_right hp (abs_nonneg (r i j))]
  intro i
  refine ⟨(hb i).1, ?_⟩
  have hsum : (∑ k, r k i • q k) = f i := q.sum_repr' _
  rw [← sum_erase_add _ _ (mem_univ i)] at hsum
  rw [show f i - ⟪q i, f i⟫ • q i = ∑ k ∈ univ.erase i, r k i • q k from
    sub_eq_iff_eq_add.mpr hsum.symm]
  have hk (k) (hk : k ∈ univ.erase i) : ‖r k i • q k‖ ≤ 4 * ε := by
    rw [norm_smul, Real.norm_eq_abs, q.norm_eq_one, mul_one]
    rcases (mem_erase.mp hk).1.lt_or_gt with h | h
    · exact (hb k).2 _ h
    · rw [show r k i = 0 from ht _ _ h, abs_zero]; positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum hk).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (by positivity)

/-- A raw eigensolver output at scale `n²`, with no orthogonality assumed.
The columns need not be sorted and the proposed eigenvalues may coincide. -/
structure RawEigen (n : ℕ) (T : F →ₗ[ℝ] F) (f : Fin d → F) : Prop where
  gram : ∀ i j, |⟪f i, f j⟫ - (if i = j then 1 else 0)| ≤ ((n : ℝ) ^ 20)⁻¹
  residual : ∀ i, ∃ t : ℝ, ‖T (f i) - t • f i‖ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 20)⁻¹

private theorem qr_column {T : F →ₗ[ℝ] F} {x y : F} {a t ε N : ℝ}
    (hy : ‖y‖ = 1) (ha : 1 / 2 ≤ |a|) (hx : 1 / 2 ≤ ‖x‖)
    (hN : 1 ≤ N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 2)
    (hxy : ‖x - a • y‖ ≤ N * (4 * ε)) (hT : ∀ v, ‖T v‖ ≤ N ^ 2 * ‖v‖)
    (ht : ‖T x - t • x‖ ≤ N ^ 2 * ε) :
    ‖T y - ⟪T y, y⟫ • y‖ ^ 2 ≤ (32 * N ^ 3 * ε) ^ 2 := by
  have hn : 0 < N := by linarith
  have ht' : |t| ≤ 2 * N ^ 2 := by
    have h := norm_sub_norm_le (t • x) (T x)
    rw [norm_sub_rev, norm_smul, Real.norm_eq_abs] at h
    apply le_of_mul_le_mul_right _ (show 0 < ‖x‖ by linarith)
    linarith only [h, ht, hT x, mul_le_mul_of_nonneg_left (he'.trans hx) (sq_nonneg N)]
  have hr : ‖T y - t • y‖ ≤ 32 * N ^ 3 * ε := by
    have heq : a • (T y - t • y) =
        (T x - t • x) - (T (x - a • y) - t • (x - a • y)) := by
      rw [map_sub, map_smul, smul_sub, smul_sub, smul_comm a t]
      abel
    have h := norm_sub_le (T x - t • x) (T (x - a • y) - t • (x - a • y))
    rw [← heq, norm_smul, Real.norm_eq_abs] at h
    have hu := norm_sub_le (T (x - a • y)) (t • (x - a • y))
    rw [norm_smul, Real.norm_eq_abs] at hu
    linarith only [h, hu, ht, mul_le_mul_of_nonneg_right ha (norm_nonneg (T y - t • y)),
      (hT _).trans (mul_le_mul_of_nonneg_left hxy (sq_nonneg N)),
      mul_le_mul ht' hxy (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hN (show 0 ≤ N ^ 2 * ε by positivity),
      show 0 ≤ N ^ 3 * ε by positivity]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hr 2)
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hy,
    mul_one, sq_abs]
  linarith only [sq_nonneg (⟪T y, y⟫ - t)]

/-- The `n⁻²⁰` precision of `cubic` §7 suffices after triangular QR for
the `n⁻⁶` off-diagonal Frobenius test. This is an error bound, not a
running-time claim about the solver supplying the raw columns. -/
theorem RawEigen.corrected {T : F →ₗ[ℝ] F} {f : Fin d → F} (h : RawEigen n T f)
    (hn : 2 ≤ n) (hd : d ≤ n) (hT : ∀ v, ‖T v‖ ≤ (n : ℝ) ^ 2 * ‖v‖)
    (q : OrthonormalBasis (Fin d) ℝ F) (ht : ∀ i j, i < j → ⟪q j, f i⟫ = 0) :
    offDiagSq q T ≤ precision n ^ 2 := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hn₀ : (0 : ℝ) < n := by linarith
  let ε := ((n : ℝ) ^ 20)⁻¹
  have he : 0 ≤ ε := by unfold ε; positivity
  have hs : 16 * n * ε ≤ 1 := by
    rw [show 16 * n * ε = 16 / (n : ℝ) ^ 19 by unfold ε; field_simp, div_le_one (by positivity)]
    exact (by norm_num : (16 : ℝ) ≤ 2 ^ 19).trans (pow_le_pow_left₀ (by norm_num) hn₂ _)
  have he' : ε ≤ 1 / 2 := by linarith only [hs, he, mul_le_mul_of_nonneg_right hn₁ he]
  have hq := qr_stability q f ht hd hn₁ he hs h.gram
  have hu (i) : ‖T (q i) - ⟪T (q i), q i⟫ • q i‖ ^ 2 ≤ (32 * (n : ℝ) ^ 3 * ε) ^ 2 := by
    obtain ⟨t, hr⟩ := h.residual i
    have hx := (hq i).1.trans (abs_real_inner_le_norm _ _)
    rw [q.norm_eq_one, one_mul] at hx
    exact qr_column (q.norm_eq_one i) (hq i).1 hx hn₁ he he' (hq i).2 hT hr
  refine (sum_le_sum (s := univ) fun i _ => hu i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (sq_nonneg _)).trans ?_
  unfold ε precision
  field_simp
  exact (by norm_num : (32 : ℝ) ^ 2 ≤ 2 ^ 21).trans (pow_le_pow_left₀ (by norm_num) hn₂ _)

variable [FiniteDimensional ℝ F]

def qrFrame (h : Module.finrank ℝ F = d) (f : Fin d → F) : OrthonormalBasis (Fin d) ℝ F :=
  InnerProductSpace.gramSchmidtOrthonormalBasis (h.trans (Fintype.card_fin d).symm) f

theorem RawEigen.qr {T : F →ₗ[ℝ] F} {f : Fin d → F} (h : RawEigen n T f)
    (hn : 2 ≤ n) (hd : d ≤ n) (hT : ∀ v, ‖T v‖ ≤ (n : ℝ) ^ 2 * ‖v‖)
    (hr : Module.finrank ℝ F = d) : offDiagSq (qrFrame hr f) T ≤ precision n ^ 2 :=
  h.corrected hn hd hT _ fun _ _ hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ _ hij

end QR

theorem Sizes.precision_bounds {d : ℕ} (sz : Sizes n J δ θ d) :
    precision n * √n ≤ 1 / 4 ∧ precision n ≤ ((J : ℝ)⁻¹) ^ 2 / 4 ∧ precision n ≤ θ := by
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast sz.jpos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr sz.refine.dim
  have hs : 3 ≤ √n := by linarith only [sz.initial, one_le_pow₀ hj (n := 2)]
  have hn4 : (4 : ℝ) ≤ n := by nlinarith only [hs, Real.sq_sqrt hn.le]
  have h₁ : precision n * √n ≤ 1 / 4 := by
    rw [precision, inv_mul_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ (show (1 : ℝ) ≤ n by linarith) (show 2 ≤ 6 by decide),
      mul_le_mul_of_nonneg_right hn4 hn.le,
      Real.sqrt_le_iff.mpr (show 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ (n : ℝ) ^ 2 from
        ⟨hn.le, le_self_pow₀ (by linarith) (by decide)⟩)]
  have h₂ : precision n ≤ ((J : ℝ)⁻¹) ^ 2 / 4 := by
    have hj' : 0 < (J : ℝ) := by linarith
    have hJ : (J : ℝ) ^ 2 ≤ √n := by linarith only [sz.initial, sq_nonneg (J : ℝ)]
    have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ precision n by unfold precision; positivity)
    rw [inv_pow, le_div_iff₀ (by norm_num), ← one_div, le_div_iff₀ (by positivity)]
    linarith only [h₁, h]
  exact ⟨h₁, h₂, h₂.trans ((show ((J : ℝ)⁻¹) ^ 2 / 4 ≤ (J : ℝ)⁻¹ by
    nlinarith [inv_le_one_of_one_le₀ hj, show 0 ≤ (J : ℝ)⁻¹ by positivity]).trans
      sz.threshold_floor)⟩

/-- An observable search result. The basis, center, mask diagonalizations
and incumbent are unrestricted except for the stated algebraic tests. -/
def Approximate (A : Map n) (v : Vec n) (J : ℕ) (θ : ℝ) (d : ℕ) (q : Word n) : Prop :=
  ∃ b : Basis n, offDiagSq b (gramOp A).toLinearMap ≤ precision n ^ 2 ∧
    let U := screened A b (J : ℝ)⁻¹
    ∃ z ∈ Uᗮ, (∀ w ∈ Uᗮ, ⟪v - A z, A w⟫ = 0) ∧
      ∃ (B : Masks U) (p₀ : Word n), MaskAccuracy U B (precision n) ∧
        q = decodeFrom U z A v p₀ J θ d B

theorem approximate_of_qr (hn : 2 ≤ n) (hA : ‖A‖ ≤ n) {f : Fin n → Vec n}
    (hf : RawEigen n (gramOp A).toLinearMap f) (p₀ : Word n) (J : ℕ) (θ : ℝ) (d : ℕ) :
    let b := qrFrame finrank_euclideanSpace_fin f
    let U := screened A b (J : ℝ)⁻¹
    ∀ z ∈ Uᗮ, (∀ w ∈ Uᗮ, ⟪v - A z, A w⟫ = 0) →
      ∀ g : Word n → Index U → U, (∀ s, RawEigen n (compression U s) (g s)) →
        Approximate A v J θ d (decodeFrom U z A v p₀ J θ d (fun s => qrFrame rfl (g s))) := by
  intro b U z hz hls g hg
  refine ⟨b, hf.qr hn le_rfl ?_ _, z, hz, hls, _, p₀, ?_, rfl⟩
  · intro x
    refine ((gramOp A).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [gramOp, ContinuousLinearMap.norm_adjoint_comp_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hA _
  · intro s
    refine (hg s).qr hn (U.finrank_le.trans_eq finrank_euclideanSpace_fin) ?_ rfl
    intro x
    refine ((U.norm_orthogonalProjectionOnto_apply_le (diag s x)).trans
      (diag_norm s x)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem screened_singBasis (A : Map n) (κ : ℝ) :
    screened A (singBasis A) κ = weak A κ := by
  have he (i : Fin n) : singBasis A i = singVec A i := by
    simp only [singBasis, OrthonormalBasis.coe_mk]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [he] at hi ⊢
    exact (singVec_split κ A i).1 hi
  · intro u hu
    rw [← (singBasis A).sum_repr' u]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases le_or_gt ‖A (singBasis A i)‖ κ with hi | hi
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [he] at hi ⊢
    rw [real_inner_comm u, ((weak A κ).mem_orthogonal _).mp ((singVec_split κ A i).2 hi) u hu,
      zero_smul]
    exact Submodule.zero_mem _

theorem decode_approximate (A : Map n) (v : Vec n) (p₀ : Word n) (J : ℕ) (θ : ℝ) (d : ℕ) :
    Approximate A v J θ d (decode A v p₀ J θ d) := by
  refine ⟨singBasis A, ?_, ?_⟩
  · have he (i : Fin n) : (gramOp A).toLinearMap (singBasis A i) -
        ⟪(gramOp A).toLinearMap (singBasis A i), singBasis A i⟫ • singBasis A i = 0 := by
      apply sub_eq_zero.mpr
      simp only [singBasis, OrthonormalBasis.coe_mk]
      exact (singVec_spec A).2.2 i
    simp only [offDiagSq, he, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
    exact sq_nonneg _
  · rw [screened_singBasis]
    refine ⟨center A (J : ℝ)⁻¹ v, (center_spec A _ v).1, ?_, frame _, p₀, exact_masks _ _, rfl⟩
    intro w hw
    rw [(center_spec A _ v).2]
    exact (strongImage A _).starProjection_inner_eq_zero _ _ (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)

theorem Approximate.optimal {d : ℕ} (h : Approximate A v J θ d p) (sz : Sizes n J δ θ d)
    (geo : UniformGeometry A J δ θ)
    (hbest : ∀ q, ‖residual A v x‖ ≤ ‖residual A v q‖) (hres : ‖residual A v x‖ ≤ J) :
    ∀ q, ‖residual A v p‖ ≤ ‖residual A v q‖ := by
  obtain ⟨b, hg, z, hz, hls, B, p₀, hB, rfl⟩ := h
  have hj : (0 : ℝ) < J := by exact_mod_cast sz.jpos
  have hζ : 0 ≤ precision n := by unfold precision; positivity
  obtain ⟨h₁, h₂, h₃⟩ := sz.precision_bounds
  obtain ⟨hthin, hstrong, hcross⟩ := screened_estimates b (inv_pos.mpr hj) hζ h₂ hg
  have hw := geo _ hthin
  refine decodeFrom_optimal _ sz (fun s => (hB s).trans (pow_le_pow_left₀ hζ h₃ _))
    hw.op hw.gain hw.separated hw.incompressible hw.sparse
    (center_estimates_of_cross _ (by positivity) hζ hstrong hcross hz hls ?_) hbest hres p₀
  refine (add_le_add (mul_le_mul_of_nonneg_left hres (by positivity)) h₁).trans_eq ?_
  field_simp
  ring

end MimoAllSNR.Spectral

/-! ### Exceptional frames of the Gaussian channel -/

namespace MimoAllSNR.Spectral

open GaussianTails hiding Vec
open MeasureTheory ProbabilityTheory
open Real (exp log)
open scoped InnerProductSpace

variable {n J : ℕ} {θ : ℝ}

theorem diag_lipschitz (s : Word n) {x y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪diag s x, x⟫| ≤ |⟪diag s y, y⟫| + 4 * ‖x - y‖ := by
  have h := diag_form_bound s (x - y) x
  have h' := diag_form_bound s y (x - y)
  rw [hx, map_sub, inner_sub_left] at h
  rw [hy, inner_sub_right] at h'
  rw [show ⟪diag s x, x⟫ = ⟪diag s y, y⟫ +
    ((⟪diag s x, x⟫ - ⟪diag s y, x⟫) + (⟪diag s y, x⟫ - ⟪diag s y, y⟫)) by ring]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (by linarith only [h, h'])))

theorem normalized_close {x y : Vec n} {d : ℝ} (hx : 0 < ‖x‖) (hd : d < 1)
    (h : ‖x - y‖ ≤ d * ‖x‖) :
    y ≠ 0 ∧ ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 * d := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [sub_zero] at h
    exact (mul_lt_of_lt_one_left hx hd).not_ge h
  have he : ‖y - ‖x‖ • NormedSpace.normalize y‖ ≤ ‖x - y‖ := by
    rw [show y - ‖x‖ • NormedSpace.normalize y = (‖y‖ - ‖x‖) • NormedSpace.normalize y by
      rw [sub_smul, NormedSpace.norm_smul_normalize], norm_smul, NormedSpace.norm_normalize hy,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  refine ⟨hy, (mul_le_mul_iff_right₀ hx).mp ?_⟩
  rw [← Real.norm_of_nonneg hx.le, ← norm_smul, smul_sub, NormedSpace.norm_smul_normalize,
    Real.norm_of_nonneg hx.le]
  have ht := dist_triangle x y (‖x‖ • NormedSpace.normalize y)
  simp only [dist_eq_norm] at ht
  linarith only [ht, he, h]

def maskTest (s : Word n) (θ : ℝ) : Set (Vec n) :=
  {u | θ / 2 ≤ |⟪diag s u, u⟫|}

theorem maskTest_measurable (s : Word n) (θ : ℝ) : MeasurableSet (maskTest s θ) := by
  simp only [maskTest, diag_quad]
  exact measurableSet_le measurable_const (by fun_prop)

theorem sphereTest_exceptions (s : Word n) (V : Submodule ℝ (Vec n)) (Q : Rotation n)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    sphereTest (maskTest s θ) V Q ⊆
      {x | ‖x‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2} ∪
      {x | n * θ ^ 2 / 16384 ≤ ‖V.starProjection x‖ ^ 2} ∪
      {x | θ * n / 64 ≤ |quad (centered s) (rot Q x)|} := by
  intro x hx
  by_cases h : ‖x‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2
  · exact Or.inl (Or.inl h)
  by_cases h' : n * θ ^ 2 / 16384 ≤ ‖V.starProjection x‖ ^ 2
  · exact Or.inl (Or.inr h')
  have hx0 : 0 < ‖x‖ := by
    by_contra! he
    exact h (by rw [le_antisymm he (norm_nonneg _), zero_pow (by decide : 2 ≠ 0)]; positivity)
  let y := Vᗮ.starProjection x
  have hy : ‖x - y‖ ≤ θ / 32 * ‖x‖ := by
    rw [show y = x - V.starProjection x from V.starProjection_orthogonal_val x, sub_sub_cancel]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [not_le.mp h', mul_le_mul_of_nonneg_left (not_le.mp h).le (sq_nonneg θ)]
  obtain ⟨hy0, hclose⟩ := normalized_close hx0 (by linarith : θ / 32 < 1) hy
  have hq : θ / 2 ≤ |⟪diag s (rot Q (NormedSpace.normalize y)), rot Q (NormedSpace.normalize y)⟫| :=
    Or.resolve_left hx hy0
  have hd := diag_lipschitz s ((rot Q).norm_map _ |>.trans (NormedSpace.norm_normalize hy0))
    ((rot Q).norm_map _ |>.trans (NormedSpace.norm_normalize (norm_pos_iff.mp hx0)))
  rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev] at hd
  have hu : θ / 4 ≤ |⟪diag s (rot Q (NormedSpace.normalize x)), rot Q (NormedSpace.normalize x)⟫| :=
    by linarith only [hq, hd, hclose]
  right
  calc
    _ ≤ ‖x‖ ^ 2 * (θ / 4) := by
      linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le hθ.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖x‖)
    _ = |quad (centered s) (rot Q x)| := by
      rw [← abs_of_nonneg (sq_nonneg ‖x‖), ← abs_mul, sq, mul_assoc, ← real_inner_smul_right,
        ← real_inner_smul_left, ← map_smul, ← map_smul, NormedSpace.norm_smul_normalize, diag_quad]
      rfl

theorem mask_sphere_tail (s : Word n) (V : Submodule ℝ (Vec n)) (Q : Rotation n)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hV : (Module.finrank ℝ V : ℝ) ≤ n * θ ^ 2 / 1000000) :
    (stdGaussian (Vec n)).real (sphereTest (maskTest s θ) V Q) ≤
      4 * exp (-(n : ℝ) * θ ^ 2 / 1000000) := by
  let b := exp (-(n : ℝ) * θ ^ 2 / 1000000)
  have hl : exp (n / 2) * (1 / 4 : ℝ) ^ n ≤ b := by
    unfold b
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one,
      Real.log_exp, Real.log_exp]
    have he : 1 ≤ log 4 := Real.le_log_iff_exp_le (by norm_num) |>.mpr (by
      linarith [Real.exp_one_lt_d9])
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ' (n := 2)) (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) n]
  have hp : exp (-(n * θ ^ 2 / 16384) / 4) * √2 ^ Module.finrank ℝ V ≤ b := by
    unfold b
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by norm_num),
      Real.log_exp, Real.log_exp]
    linarith only [hV, Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ V),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
        (Nat.cast_nonneg (Module.finrank ℝ V))]
  have hq : (stdGaussian (Vec n)).real {x | θ * n / 64 ≤ |quad (centered s) (rot Q x)|} ≤
      2 * b := by
    have hpres : MeasurePreserving (rot Q) (stdGaussian (Vec n)) (stdGaussian (Vec n)) :=
      ⟨(rot Q).continuous.measurable, stdGaussian_map _⟩
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hpres.measure_preimage_le _)).trans
      (quad_tail _ (centered_abs s) (centered_sum s) hθ hθ')
  refine (measureReal_mono (sphereTest_exceptions s V Q hθ hθ')).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((norm_sq_lower n (by norm_num : (0 : ℝ) < 1 / 4)).trans hl)
        ((projected_upper V _).trans hp))) hq).trans_eq ?_))
  unfold b
  ring

/-- Choose a genuine frame in every occupied cell of the columnwise net. -/
theorem frame_net (F : Set (Fin J → Vec n)) (S : Finset (Vec n)) {d : ℝ}
    (h : ∀ f ∈ F, ∀ i, ∃ y ∈ S, ‖f i - y‖ ≤ d) :
    ∃ G : Finset (Fin J → Vec n), G.card ≤ S.card ^ J ∧ (∀ f ∈ G, f ∈ F) ∧
      ∀ f ∈ F, ∃ g ∈ G, ∀ i, ‖f i - g i‖ ≤ 2 * d := by
  let cell (c : Fin J → S) (f : Fin J → Vec n) := f ∈ F ∧ ∀ i, ‖f i - (c i : Vec n)‖ ≤ d
  let C := univ.filter fun c => ∃ f, cell c f
  have hc (c : C) : ∃ f, cell c f := (mem_filter.mp c.property).2
  choose g hg using hc
  refine ⟨univ.image g, card_image_le.trans ?_, ?_, ?_⟩
  · rw [card_univ, Fintype.card_coe]
    exact (card_filter_le _ _).trans_eq (by simp)
  · intro _ hf
    obtain ⟨c, _, rfl⟩ := mem_image.mp hf
    exact (hg c).1
  intro f hf
  choose y hy hu using h f hf
  let c : C := ⟨fun i => ⟨y i, hy i⟩, mem_filter.mpr ⟨mem_univ _, f, hf, hu⟩⟩
  refine ⟨g c, mem_image_of_mem g (mem_univ _), fun i => ?_⟩
  have h' : ‖g c i - y i‖ ≤ d := (hg c).2 i
  have ht := dist_triangle (f i) (y i) (g c i)
  rw [dist_comm (y i), dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  linarith only [ht, hu i, h']

def thinFrames (A : Map n) (J : ℕ) (a : ℝ) : Set (Fin J → Vec n) :=
  {f | Orthonormal ℝ f ∧ ∀ i, ‖A (f i)‖ < a}

theorem thin_net (A : Map n) (J : ℕ) {κ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ G : Finset (Fin J → Vec n),
      (G.card : ℝ) ≤ ((1 + 2 / (θ / 64)) ^ Module.finrank ℝ (weak A κ)) ^ J ∧
      (∀ g ∈ G, Orthonormal ℝ g) ∧
      ∀ f ∈ thinFrames A J (κ * (θ / 64)), ∃ g ∈ G, ∀ i, ‖f i - g i‖ ≤ θ / 8 := by
  let W := weak A κ
  obtain ⟨S, hc, _, hs⟩ := subspace_net W (show 0 < θ / 64 by positivity)
  have hu (f) (hf : f ∈ thinFrames A J (κ * (θ / 64))) (i) :
      ∃ y ∈ S, ‖f i - y‖ ≤ θ / 16 := by
    let x := f i
    have hx : ‖x‖ = 1 := hf.1.1 i
    have hp := (strongImage A κ).norm_starProjection_apply_le (A x)
    rw [strongImage_projection] at hp
    have hd : ‖x - W.starProjection x‖ ≤ θ / 64 * ‖x‖ := by
      rw [hx, mul_one, ← Submodule.starProjection_orthogonal_val]
      exact (mul_le_mul_iff_right₀ hκ).mp ((strong_gain hκ.le _
        (Wᗮ.starProjection_apply_mem _)).trans (hp.trans (hf.2 i).le))
    obtain ⟨hw, hclose⟩ := normalized_close (by rw [hx]; norm_num : 0 < ‖x‖)
      (by linarith : θ / 64 < 1) hd
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hx] at hclose
    let u := NormedSpace.normalize (W.starProjection x)
    obtain ⟨y, hy, hy'⟩ := hs u (W.smul_mem _ (W.starProjection_apply_mem _))
      (NormedSpace.norm_normalize hw)
    refine ⟨y, hy, ?_⟩
    have ht := dist_triangle x u y
    simp only [dist_eq_norm] at ht
    linarith only [ht, hclose, hy', hθ]
  obtain ⟨G, hg, hG, hcover⟩ := frame_net _ _ hu
  refine ⟨G, (Nat.cast_le.mpr hg).trans ?_, fun g h => (hG g h).1, ?_⟩
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hc _
  · simpa only [show 2 * (θ / 16) = θ / 8 by ring] using hcover

/-- An open cover of the bad singular-frame event. It tests the gain of
each column separately, so no measurability of a chosen eigenbasis is used. -/
def frameObstruction (n J : ℕ) (a θ : ℝ) : Set (Fin n → Vec n) :=
  {H | ∃ (s : Word n) (f : Fin J → Vec n), f ∈ thinFrames (channel H) J a ∧
    ∀ i, θ < |⟪diag s (f i), f i⟫|}

theorem frameObstruction_open (n J : ℕ) (a θ : ℝ) : IsOpen (frameObstruction n J a θ) := by
  simp only [frameObstruction, Set.ofPred_exists]
  refine isOpen_iUnion fun s => isOpen_iUnion fun f => ?_
  by_cases h : Orthonormal ℝ f ∧ ∀ i, θ < |⟪diag s (f i), f i⟫|
  · have he : {H : Fin n → Vec n | f ∈ thinFrames (channel H) J a ∧
        ∀ i, θ < |⟪diag s (f i), f i⟫|} = {H | ∀ i, ‖channel H (f i)‖ < a} :=
      Set.ext fun _ => ⟨fun hf => hf.1.2, fun hf => ⟨⟨h.1, hf⟩, h.2⟩⟩
    rw [he, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    change Continuous (fun H : Fin n → Vec n => ‖WithLp.toLp 2 (fun j => ⟪f i, H j⟫)‖)
    fun_prop
  · have he : {H : Fin n → Vec n | f ∈ thinFrames (channel H) J a ∧
        ∀ i, θ < |⟪diag s (f i), f i⟫|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hf => h ⟨hf.1.1, hf.2⟩
    rw [he]
    exact isOpen_empty

theorem sparse_of_no_obstruction (H : Fin n → Vec n) (hn : 0 < n) {a : ℝ}
    (ha : √n * (2 * (J : ℝ)⁻¹) < a) (h : H ∉ frameObstruction n J a θ) :
    ∀ W, Thin ((√n)⁻¹ • channel H) J W → SparseFrames W θ J := by
  intro W hW s b
  by_contra! hc
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq hc.le
  let e := t.orderEmbOfFin he
  let f := fun i => (b (e i) : Vec n)
  apply h
  refine ⟨s, f, ⟨(b.orthonormal.comp e e.injective).comp_linearIsometry W.subtypeₗᵢ, ?_⟩,
    fun i => (mem_filter.mp (ht (t.orderEmbOfFin_mem he i))).2⟩
  intro i
  have hw := hW (f i) (b (e i)).property
  change ‖(√n)⁻¹ • channel H (f i)‖ ≤ _ at hw
  rw [show ‖f i‖ = 1 from b.norm_eq_one _, mul_one, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at hw
  exact hw.trans_lt ha

theorem thin_rotation (H : Fin n → Vec n) (Q : Rotation n) {f : Fin J → Vec n} {a : ℝ}
    (h : f ∈ thinFrames (channel (rot Q ∘ H)) J a) :
    (rot Q).symm ∘ f ∈ thinFrames (channel H) J a := by
  refine ⟨h.1.comp_linearIsometryEquiv _, fun i => ?_⟩
  have he : channel H ((rot Q).symm (f i)) = channel (rot Q ∘ H) (f i) := by
    ext j
    change ⟪(rot Q).symm (f i), H j⟫ = ⟪f i, rot Q (H j)⟫
    rw [← (rot Q).inner_map_map ((rot Q).symm (f i)), LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg norm he).trans_lt (h.2 i)

theorem frame_rotation_bound (H : Fin n → Vec n) {κ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hj : (J : ℝ) ≤ n * θ ^ 2 / 1000000)
    {r : ℕ} (hr : Module.finrank ℝ (weak (channel H) κ) ≤ r) :
    (rotations n).real {Q | rot Q ∘ H ∈ frameObstruction n J (κ * (θ / 64)) θ} ≤
      (2 : ℝ) ^ n * (((1 + 2 / (θ / 64)) ^ r) ^ J *
        (4 * exp (-(n : ℝ) * θ ^ 2 / 1000000)) ^ J) := by
  obtain ⟨G, hc, hg, hcover⟩ := thin_net (channel H) J hκ hθ hθ'
  let E := fun (s : Word n) (g : Fin J → Vec n) =>
    {Q : Rotation n | ∀ i, rot Q (g i) ∈ maskTest s θ}
  have hu (s) (g) (h : g ∈ G) : (rotations n).real (E s g) ≤
      (4 * exp (-(n : ℝ) * θ ^ 2 / 1000000)) ^ J :=
    rotation_frame g (hg g h) (maskTest_measurable s θ) (by positivity)
      fun V hv Q => mask_sphere_tail s V Q hθ hθ' ((Nat.cast_le.mpr hv).trans hj)
  refine le_trans (measureReal_mono (s₂ := ⋃ s, ⋃ g ∈ G, E s g) ?_)
    ((measureReal_iUnion_fintype_le _).trans ?_)
  · rintro Q ⟨s, f, hf, hs⟩
    obtain ⟨g, hG, hd⟩ := hcover _ (thin_rotation H Q hf)
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion₂.mpr ⟨g, hG, fun i => ?_⟩⟩
    have hl := diag_lipschitz s (hf.1.1 i) (((rot Q).norm_map _).trans ((hg g hG).1 i))
    have hd' := hd i
    rw [← (rot Q).norm_map, map_sub, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply] at hd'
    change θ / 2 ≤ |⟪diag s (rot Q (g i)), rot Q (g i)⟫|
    linarith only [hl, hd', hs i]
  · have hcard : (G.card : ℝ) ≤ ((1 + 2 / (θ / 64)) ^ r) ^ J :=
      hc.trans (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hr) _)
    refine le_trans (Finset.sum_le_sum (s := univ) (fun s _ =>
      (measureReal_biUnion_finset_le G (E s)).trans (Finset.sum_le_sum (hu s)))) ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ]
    simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
      (by positivity)

/-- Finite Gaussian exceptional-frame bound. The enlarged spectral cutoff
`κ` is in unnormalised units. The first summand pays for dimension and the
second for the mask and the occupied cells, uniformly over the frame. -/
theorem sparse_failure {m : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 < κ)
    (ha : √n * (2 * (J : ℝ)⁻¹) < κ * (θ / 64)) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hj : (J : ℝ) ≤ n * θ ^ 2 / 1000000)
    (hm : 0 < m) (hmn : m ≤ n) (hsmall : √n * κ < m * (1 / 16)) :
    (rows n n).real {H | ¬∀ W, Thin ((√n)⁻¹ • channel H) J W → SparseFrames W θ J} ≤
      ((n : ℝ) * (exp (1 / 2) * (1 / 16)) ^ m) ^ m +
        (2 : ℝ) ^ n * (((1 + 2 / (θ / 64)) ^ (3 * m)) ^ J *
          (4 * exp (-(n : ℝ) * θ ^ 2 / 1000000)) ^ J) := by
  have hd : exp (1 / 2) * (1 / 16) ≤ 1 := by
    linarith [Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1), Real.exp_one_lt_d9]
  have hw := weak_dimension (r := 3 * m) (k := m) hm hmn (by omega) (by norm_num) hd hsmall
  refine le_trans (measureReal_mono (s₂ := frameObstruction n J (κ * (θ / 64)) θ)
    (fun H h => Classical.byContradiction fun ho => h (sparse_of_no_obstruction H hn ha ho))) ?_
  refine le_trans (rotation_average (D := manySmall n n (3 * m) κ)
    (frameObstruction_open _ _ _ _).measurableSet (by positivity : 0 ≤ (2 : ℝ) ^ n *
      (((1 + 2 / (θ / 64)) ^ (3 * m)) ^ J *
        (4 * exp (-(n : ℝ) * θ ^ 2 / 1000000)) ^ J)) ?_) (add_le_add hw le_rfl)
  intro H hH
  exact frame_rotation_bound H hκ hθ hθ' hj
    (le_of_not_ge fun he => hH ⟨_, he, weak_gain hκ.le⟩)

end MimoAllSNR.Spectral

namespace MimoAllSNR.GaussianTails

open Filter MeasureTheory ProbabilityTheory Real

variable {n p : ℕ}

/-- Removing rows from a tall matrix can only enlarge a low-gain space.
The tube argument then charges `m²` powers of the radius, not just `m`. -/
theorem tall_cluster {j m : ℕ} {C u : ℝ} (hp : p ≤ n) (hj : j ≤ p) (hr : 3 * m ≤ j)
    (hm : 4 ≤ m) (hs : n ≤ m ^ 2) (hC : √p * C < m / 524288)
    (hu : 0 < u) (hu' : u ≤ 1) :
    (rows n p).real {H | (channel H).toLinearMap.singularValues (p - j) ≤ C * u} ≤
      (u / 65536) ^ (m ^ 2) := by
  let f := Fin.castLE hp
  have hf : Function.Injective f := Fin.castLE_injective _
  let d := u / 524288
  have hd : 0 < d := by unfold d; positivity
  have hd' : exp (1 / 2) * d ≤ u / 131072 := by
    have he : exp (1 / 2) ≤ 4 :=
      (exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (by linarith [exp_one_lt_d9])
    exact (mul_le_mul_of_nonneg_right he hd.le).trans_eq (by unfold d; ring)
  have ha : √p * (C * u) < m * d := by
    unfold d
    linarith only [mul_lt_mul_of_pos_right hC hu]
  have hb := weak_dimension (n := p) (r := j) (k := m) (by omega : 0 < m)
    (by omega) (by omega) hd (by linarith only [hd', hu']) ha
  have hp2 : (p : ℝ) ≤ 2 ^ m := by
    have he (l : ℕ) (hl : 4 ≤ l) : l ^ 2 ≤ 2 ^ l := by
      induction l, hl using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ 2]; nlinarith
    exact_mod_cast (hp.trans hs).trans (he m hm)
  refine le_trans (measureReal_mono (s₂ := (fun H => H ∘ f) ⁻¹' manySmall p p j (C * u)) ?_)
    ((ENNReal.toReal_mono (measure_ne_top _ _) ((restrict_rows hf).measure_preimage_le _)).trans
      (hb.trans ?_))
  · intro H h
    have h' := manySmall_of_singular (show p - j < p by omega) h
    rw [Nat.sub_sub_self hj] at h'
    exact manySmall_restrict h' hf
  · refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hp2 (pow_le_pow_left₀ (by positivity) hd' m) (by positivity) (by positivity))
      m).trans_eq ?_
    rw [← mul_pow, ← pow_mul, sq m, show 2 * (u / 131072) = u / 65536 by ring]

def clusterIndex (n : ℕ) := ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊

/-- The large-trace exceptional cluster of `paper/paper.tex` §6. The threshold is
in raw units, i.e. `C u / √n` after normalizing the matrix. -/
theorem rare_cluster {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 3 + p = n → ∀ u : ℝ, 0 < u → u ≤ 1 →
      (rows n p).real {H |
        (channel H).toLinearMap.singularValues (p - clusterIndex n) ≤ C * u} ≤
        (u / 65536) ^ n := by
  filter_upwards [eventually_ge_atTop 8,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (max 16 (2097152 * C + 1)))]
    with n hn h
  intro p he u hu hu'
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let v := (n : ℝ) ^ (11 / 20 : ℝ)
  let m := ⌈v / 4⌉₊
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (show max 16 (2097152 * C + 1) ≤
    (n : ℝ) ^ (1 / 20 : ℝ) from h)
  have hv : v = √n * (n : ℝ) ^ (1 / 20 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hn0]; norm_num [v]
  have hv' : (16 : ℝ) * v ≤ n := by
    have h₃ := h₁.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num :
      (1 : ℝ) / 20 ≤ 9 / 20))
    refine (mul_le_mul_of_nonneg_right h₃ (by unfold v; positivity)).trans_eq ?_
    unfold v
    rw [← rpow_add hn0]; norm_num
  have hs : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith)
  have hl : √n * 16 ≤ v := hv ▸ mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
  have hm : v / 4 ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < v / 4 + 1 := Nat.ceil_lt_add_one (by unfold v; positivity)
  have hm4 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith only [hl, hs, hm])
  have hm2 : n ≤ m ^ 2 := by
    exact_mod_cast (Real.sqrt_le_iff.mp (show √n ≤ (m : ℝ) by linarith only [hl, hs, hm])).2
  have hj : clusterIndex n ≤ p := Nat.ceil_le.mpr (by
    change v ≤ (p : ℝ)
    linarith only [hv', hn8, show 3 + (p : ℝ) = n by exact_mod_cast he])
  have hr : 3 * m ≤ clusterIndex n := by
    have hceil : v ≤ clusterIndex n := Nat.le_ceil _
    exact_mod_cast (show 3 * (m : ℝ) ≤ clusterIndex n by linarith only [hs, hl, hm', hceil])
  refine (tall_cluster (by omega) hj hr hm4 hm2 ?_ hu hu').trans
    (pow_le_pow_of_le_one (by positivity) (by linarith only [hu']) hm2)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (show p ≤ n by omega))) hC.le) ?_
  linarith only [hv, hs, hm, mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg n)]

private theorem laplace_smallBall {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {w L : ℝ}
    (hw : 0 < w) (hL : 0 < L)
    (h : ∀ i : ℕ, μ.real {x | |f x| ≤ (i + 1 : ℝ) * w} ≤ (i + 1 : ℝ) * L) :
    (∫ x, exp (-w⁻¹ * |f x|) ∂μ) ≤ 5 * L := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hL (show (1 / 2 : ℝ) < 1 by norm_num)
  let U := fun i : ℕ => {x | |f x| ≤ (i + 1 : ℝ) * w}
  let g := fun i : ℕ => (U i).indicator (fun _ => (1 / 2 : ℝ) ^ i)
  have hU (i) : MeasurableSet (U i) := measurableSet_le hf.abs measurable_const
  have hg (i) : Integrable (g i) μ := (integrable_const _).indicator (hU i)
  have hg₀ (i x) : 0 ≤ g i x := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hi : Integrable (fun x => exp (-w⁻¹ * |f x|)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp [hw.le]) (abs_nonneg _)
  have hh (x) : exp (-w⁻¹ * |f x|) ≤ (1 / 2 : ℝ) ^ N + ∑ i ∈ Finset.range N, g i x := by
    let k := ⌊|f x| / w⌋₊
    have hk : (k : ℝ) ≤ |f x| / w := Nat.floor_le (by positivity)
    have hb : exp (-w⁻¹ * |f x|) ≤ (1 / 2 : ℝ) ^ k := by
      rw [neg_mul, inv_mul_eq_div]
      refine (exp_le_exp.mpr (neg_le_neg hk)).trans ?_
      rw [Real.exp_neg, ← mul_one (k : ℝ), Real.exp_nat_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith only [Real.exp_one_gt_d9])) _
    rcases lt_or_ge k N with hk' | hk'
    · refine hb.trans (le_add_of_nonneg_of_le (by positivity) ?_)
      have hx : x ∈ U k := ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le
      exact le_trans (by unfold g; rw [Set.indicator_of_mem hx])
        (Finset.single_le_sum (f := fun i => g i x) (fun i _ => hg₀ _ _)
          (Finset.mem_range.mpr hk'))
    · exact hb.trans (le_add_of_le_of_nonneg
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk')
        (Finset.sum_nonneg fun i _ => hg₀ _ _))
  have he (k : ℕ) : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i * (i + 1 : ℝ) =
      4 - (2 * k + 4) * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  have hint := integrable_finsetSum (Finset.range N) fun i _ => hg i
  refine (integral_mono hi ((integrable_const _).add hint) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => hg i]
  have hbound (i : ℕ) : (∫ x, g i x ∂μ) ≤ (1 / 2 : ℝ) ^ i * (i + 1 : ℝ) * L := by
    unfold g
    rw [integral_indicator_const _ (hU i), smul_eq_mul, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  refine (add_le_add hN.le (Finset.sum_le_sum fun i _ => hbound i)).trans ?_
  rw [← Finset.sum_mul, he]
  linarith only [show 0 ≤ (2 * N + 4 : ℝ) * (1 / 2 : ℝ) ^ N * L by positivity]

/-- Convert one-row interval bounds into the empirical absolute-error test
of `paper/paper.tex` §4. The polynomial is fixed before sampling these rows. -/
theorem empirical_smallBall (p : ℕ) {f : Vec n → ℝ} (hf : Measurable f) {w L : ℝ}
    (hw : 0 < w) (hL : 0 < L)
    (h : ∀ i : ℕ, (stdGaussian (Vec n)).real {x | |f x| ≤ (i + 1 : ℝ) * w} ≤ (i + 1 : ℝ) * L) :
    (rows p n).real {H | ∑ i, |f (H i)| ≤ p * w} ≤ (exp 1 * (5 * L)) ^ p := by
  have hi : Integrable (fun H : Fin p → Vec n => exp (-w⁻¹ * ∑ i, |f (H i)|)) (rows p n) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun H => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp [hw.le]) (by positivity)
  refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr (inv_nonneg.mpr hw.le)) hi).trans ?_
  rw [show - -w⁻¹ * (p * w) = p * (1 : ℝ) by field_simp, exp_nat_mul, mgf, mul_pow]
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [rows, integral_fintype_prod_eq_pow (fun x => exp (-w⁻¹ * |f x|)), Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le)
    (laplace_smallBall hf hw hL h) _) (by positivity)

end MimoAllSNR.GaussianTails
