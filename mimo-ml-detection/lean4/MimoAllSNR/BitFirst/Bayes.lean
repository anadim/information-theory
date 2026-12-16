import MimoAllSNR.BitFirst.Potential
import MimoAllSNR.BitFirst.SideInformation

/-! Reduction of the Bayes lower bound to information increments. The
input has no posterior MSE, no optimizer and no derivative of a limit.
Only a lower bound at arbitrarily small *fixed* side SNR is needed. -/

noncomputable section

open Filter Real
open scoped Topology

namespace MimoAllSNR.BitFirst.Information

open Scalar Potential

def IncrementLower : Prop :=
  ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ →
    ∃ d r : ℝ, c ≤ d ∧ c⁻¹ - d⁻¹ ≤ δ ∧ 0 < r ∧ r ≤ δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        optimum d r - optimum d 0 - ε ≤ increment n d r

theorem lower_of_formula
    (h : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      Tendsto (fun n => increment n c r) atTop (𝓝 (optimum c r - optimum c 0))) :
    IncrementLower := by
  intro c hc δ hδ
  refine ⟨c, min δ (1 / 2), le_rfl, by simpa using hδ.le, by positivity, min_le_left _ _, ?_⟩
  intro ε hε
  exact (h c hc _ (by positivity) (min_le_right _ _)).eventually
    (eventually_ge_nhds (sub_lt_self _ hε))

theorem bayes_lower (h : IncrementLower) : BayesLower := by
  intro c hc v hv hv' ε hε
  let δ := min (1 / 2) (ε / 8)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨d, r, hd, hdiff, hr, hr', hinc⟩ := h c hc δ hδ
  have hd₀ := hc.trans_le hd
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := fixedPoint hd₀
  have hnear : mmse v⁻¹ - mmse w⁻¹ ≤ 3 * δ := by
    have hdist := fixed_distance hv hw hv' hw'
    rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hd₀ hc).mpr hd))] at hdist
    linarith only [hdist, hdiff, hδ, contraction hv hw, le_abs_self (mmse v⁻¹ - mmse w⁻¹)]
  filter_upwards [hinc (r * δ / 2) (by positivity)] with n hn
  refine le_trans ?_ (posteriorMSE_antitoneOn n hc.le hd₀.le hd)
  refine le_trans ?_ (posterior_secant n d hr (hr'.trans (min_le_left _ _)))
  rw [le_div_iff₀ hr]
  have hgap : mmse v⁻¹ - ε ≤ mmse w⁻¹ - 4 * r - δ := by
    linarith only [hnear, hr', show δ ≤ ε / 8 from min_le_right _ _]
  linarith only [mul_le_mul_of_nonneg_right hgap hr.le, secant hd₀ hr hw', hn]

end MimoAllSNR.BitFirst.Information
