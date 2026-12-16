import MimoAllSNR.GaussianTails.Penalty
import MimoAllSNR.SpectralList
import MimoAllSNR.LinearLift

/-! From the Haar test at a fixed channel to the regular-radius bound of
`paper/paper.tex` §7, for the signed witness of `cubic` §4. -/

noncomputable section

open Filter Matrix MeasureTheory Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.Regular

open Penalty
open Tail (Mat normalizedChannel)

variable {n p k : ℕ}

private theorem closed_psd {Ω : Type} [TopologicalSpace Ω]
    {A : Ω → Mat p p} (ha : Continuous A) :
    IsClosed {z | (A z).PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ha.matrix_conjTranspose ha).inter (isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.dotProduct (ha.matrix_mulVec continuous_const)))

private abbrev Domain (n p : ℕ) :=
  (Fin n → Vec p) × (Fin p → ℝ) × Mat p p × Mat p p

private def certificates (n : ℕ) (x : Tail.Word p) (k : ℕ) (u : ℝ) : Set (Domain n p) :=
  {z | let B := normalizedChannel z.1
       let d := z.2.1
       let P := z.2.2.1
       let N := z.2.2.2
       P.PosSemidef ∧ N.PosSemidef ∧ (∀ i, (P - N) i i = Tail.sign (x i) * d i) ∧
       (k : ℝ) / 8 ≤ ‖Tail.euclid d‖ ^ 2 ∧ ‖Tail.euclid d‖ ^ 2 ≤ 392 * k ∧
       ‖B.toEuclideanLin (Tail.euclid d)‖ ^ 2 ≤ 245 * u ^ 2 ∧
       (P + N).trace ≤ 28 * k ∧ Tail.energy B (P + N) ≤ 35 * u ^ 2 / 2 ∧
       ∀ v : Fin p → ℝ, v ⬝ᵥ N *ᵥ v ≤ 4 * k / (p + 1) * ScaledNewton.normSq v}

private theorem closed_certificates (n : ℕ) (x : Tail.Word p) (k : ℕ) (u : ℝ) :
    IsClosed (certificates n x k u) := by
  have hB : Continuous fun z : Domain n p => normalizedChannel z.1 := by
    unfold normalizedChannel
    fun_prop
  have hd : Continuous fun z : Domain n p => Tail.euclid z.2.1 := by unfold Tail.euclid; fun_prop
  have hP : Continuous fun z : Domain n p => z.2.2.1 := continuous_snd.snd.fst
  have hN : Continuous fun z : Domain n p => z.2.2.2 := continuous_snd.snd.snd
  have hv := Tail.continuous_matrix_apply.comp (hB.prodMk hd)
  simp only [certificates, Set.ofPred_and, Set.ofPred_forall]
  refine (closed_psd hP).inter ((closed_psd hN).inter (IsClosed.inter ?_
    ((isClosed_le continuous_const (hd.norm.pow 2)).inter
      ((isClosed_le (hd.norm.pow 2) continuous_const).inter
        ((isClosed_le (hv.norm.pow 2) continuous_const).inter
          ((isClosed_le (hP.add hN).matrix_trace continuous_const).inter
            (IsClosed.inter ?_ ?_)))))))
  · exact isClosed_iInter fun i => isClosed_eq ((hP.sub hN).matrix_elem i i)
      (continuous_const.mul ((continuous_apply i).comp continuous_snd.fst))
  · exact isClosed_le ((hB.matrix_mul (hP.add hN)).matrix_mul hB.matrix_transpose).matrix_trace
      continuous_const
  · exact isClosed_iInter fun _ => isClosed_le
      (continuous_const.dotProduct (hN.matrix_mulVec continuous_const)) continuous_const

/-- Project a closed set in a finite-dimensional space. This avoids both
measurable witness selection and conditioning on a chosen singular basis. -/
theorem measurable_witness (n : ℕ) (x : Tail.Word p) (k : ℕ) (u : ℝ) :
    MeasurableSet {H : Fin n → Vec p | Tail.Shifted.Witness (normalizedChannel H) x k u} := by
  let _ : SigmaCompactSpace (Mat p p) :=
    inferInstanceAs (SigmaCompactSpace (Fin p → Fin p → ℝ))
  have he : {H : Fin n → Vec p | Tail.Shifted.Witness (normalizedChannel H) x k u} =
      Prod.fst '' certificates n x k u := by
    ext H
    constructor
    · rintro ⟨d, P, N, h⟩
      exact ⟨(H, d, P, N), h, rfl⟩
    · rintro ⟨⟨H, d, P, N⟩, h, rfl⟩
      exact ⟨d, P, N, h⟩
  rw [he]
  exact Tail.measurable_closed_projection (closed_certificates n x k u)

theorem gain_eq (hn : 0 < n) (H : Fin n → Vec p) (i : ℕ) :
    gain H i = n * (normalizedChannel H).toEuclideanLin.singularValues (p - 1 - i) :=
  gain_normalized H hn _ (Tail.normalizedChannel_apply H) _

theorem discard_spec (hn : 0 < n) {H : Fin n → Vec p} (hg : 0 < gain H 0) :
    1 ≤ discard H * (normalizedChannel H).toEuclideanLin.singularValues (p - 1 - p / 100) := by
  have h := discard_gap hg
  rw [gain_eq hn, mul_left_comm] at h
  exact (le_mul_iff_one_le_right (by positivity : 0 < (n : ℝ))).mp h

def price := (131072 * overhead)⁻¹

theorem price_pos : 0 < price := by have := overhead_pos; unfold price; positivity

private theorem absorption :
    ∀ᶠ n : ℕ in atTop, ∀ p, p + 3 = n → ∀ u : ℝ, 0 < u → u ≤ 1 →
      (price * u * overhead) ^ p * (2 * (n * (4 * u) / gamma) ^ (17 / 5 : ℝ)) ≤
        (u / 65536) ^ n := by
  let D := max 1 (4 / gamma)
  let K := 2 * D ^ 4 * 131072 ^ 3
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ := one_pos.trans_le hD
  have hK : 0 < K := by unfold K; positivity
  have hγ := gamma_pos
  filter_upwards [eventually_ge_atTop 1,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4
      (by norm_num : (1 : ℝ) < 2)).bound (inv_pos.mpr hK)] with n hn h
  intro p hd u hu hu'
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : K * (n : ℝ) ^ 4 ≤ 2 ^ n := by
    rw [← le_inv_mul_iff₀ hK]
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)] using h
  have h₁ : n * (4 * u) / gamma ≤ D * n * u := by
    rw [show n * (4 * u) / gamma = 4 / gamma * n * u by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg n)) hu.le
  have h₂ : (n * (4 * u) / gamma) ^ (17 / 5 : ℝ) ≤ (D * n) ^ 4 * u ^ 3 := by
    refine (Real.rpow_le_rpow (by positivity) h₁ (by norm_num : (0 : ℝ) ≤ 17 / 5)).trans ?_
    rw [Real.mul_rpow (by positivity) hu.le]
    have ha := Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hD hn₁)
      (by norm_num : (17 / 5 : ℝ) ≤ ((4 : ℕ) : ℝ))
    have hb := Real.rpow_le_rpow_of_exponent_ge hu hu'
      (by norm_num : ((3 : ℕ) : ℝ) ≤ 17 / 5)
    rw [Real.rpow_natCast] at ha hb
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have he : price * u * overhead = u / 131072 := by
    have := overhead_pos
    unfold price
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans ?_
  calc
    _ = K * (n : ℝ) ^ 4 * (u / 131072) ^ n := by
      rw [← hd, pow_add]
      unfold K
      ring
    _ ≤ 2 ^ n * (u / 131072) ^ n := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_pow, show 2 * (u / 131072) = u / 65536 by ring]

/-- The threshold is in the *raw* channel. Only the random orientation
remains, for each fixed full-rank matrix passing the two spectral tests. -/
def Fibers (n : ℕ) (x : Tail.Word p) (k : ℕ) (C u : ℝ) : Prop :=
  ∀ H : Fin n → Vec p, 0 < gain H 0 → gain H 1 ≤ n * (4 * u) →
    C * u < (channel H).toLinearMap.singularValues (p - clusterIndex n) →
    price * u * discard H < 1 →
    (rotations p).real {Q | Tail.Shifted.Witness (normalizedChannel (rot Q ∘ H)) x k u} ≤
      (price * u * discard H) ^ p * weight beta H

theorem integrate :
    ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ x : Tail.Word p, ∀ k C u, 0 < u → u ≤ 1 →
      Fibers n x k C u →
      (rows n p).real ({H | let B := normalizedChannel H
        B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧ Tail.Shifted.Witness B x k u} ∩
        {H | C * u < (channel H).toLinearMap.singularValues (p - clusterIndex n)}) ≤
          (u / 65536) ^ n := by
  filter_upwards [eventually_ge_atTop 300000, absorption] with n hn ha
  intro p hd x k C u hu hu' hf
  have hd' : p + 3 = n := by omega
  have hn₀ : 0 < n := by omega
  have hp := price_pos
  let S := {H : Fin n → Vec p | Tail.Shifted.Witness (normalizedChannel H) x k u} ∩
    {H | C * u < (channel H).toLinearMap.singularValues (p - clusterIndex n)}
  have hs : MeasurableSet S := (measurable_witness n x k u).inter
    (measurableSet_lt measurable_const ((singular_lipschitz _).continuous.comp
      continuous_channel).measurable)
  refine le_trans (measureReal_mono ?_) ((integrate_rotations hd' hn hs
    (by positivity : 0 < n * (4 * u)) (mul_pos hp hu).le ?_).trans (ha p hd' u hu hu'))
  · rintro H ⟨⟨hsig, hw⟩, hcl⟩
    refine ⟨?_, hw, hcl⟩
    change gain H 1 ≤ n * (4 * u)
    rw [gain_eq hn₀, show p - 1 - 1 = p - 2 by omega]
    exact mul_le_mul_of_nonneg_left hsig (by positivity)
  intro H hg h₂
  have hD := discard_ge_one H
  have hw := weight_one_le H (fun i hi => (beta_admissible p i hi).1)
  rcases le_or_gt 1 (price * u * discard H) with h | h
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) hw)
  by_cases hr : C * u < (channel H).toLinearMap.singularValues (p - clusterIndex n)
  · exact (measureReal_mono (fun _ hq => hq.1)).trans (hf H hg h₂ hr h)
  · simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, singular_rot, hr, and_false,
      Set.ofPred_false, measureReal_empty]
    exact mul_nonneg (pow_nonneg (mul_nonneg (mul_pos hp hu).le (zero_le_one.trans hD)) _)
      (weight_nonneg _ _)

end MimoAllSNR.GaussianTails.Regular
