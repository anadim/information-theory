import MimoAllSNR.BitFirst.BinaryArea
import MimoAllSNR.BitFirst.OutputArea
import MimoAllSNR.BitFirst.Potential

/-! The scalar potential as a function of SNR. At the right endpoint of
a secant, use its minimizing error at *both* SNRs. The tangent bound for
binary information cancels the rational term of the potential exactly. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace MimoAllSNR.BitFirst.Area

open Scalar

variable {c d e u v : ℝ}

def error (c : ℝ) :=
  if hc : 0 < c then (Potential.stationary hc (le_refl 0)).choose else 1

theorem error_spec (hc : 0 < c) :
    error c ∈ Icc (0 : ℝ) 1 ∧ error c = mmse (c⁻¹ + error c)⁻¹ := by
  rw [error, dite_eq_left hc]
  simpa only [Potential.update, zero_add] using
    (Potential.stationary hc (le_refl 0)).choose_spec.1

theorem error_eq (hc : 0 < c) (hv : 0 < v) (he : v = c⁻¹ + mmse v⁻¹) :
    error c = mmse v⁻¹ := by
  obtain ⟨⟨h, _⟩, h'⟩ := error_spec hc
  have heq := (fixedPoint hc).unique
    (y₁ := c⁻¹ + error c) ⟨by positivity, congrArg (c⁻¹ + ·) h'⟩ ⟨hv, he⟩
  rwa [heq] at h'

theorem error_continuous (hc : 0 < c) : ContinuousAt error c := by
  have step (x : ℝ) (hx : 0 < x) :
      0 < x⁻¹ + error x ∧ x⁻¹ + error x = x⁻¹ + mmse (x⁻¹ + error x)⁻¹ :=
    ⟨add_pos_of_pos_of_nonneg (inv_pos.mpr hx) (error_spec hx).1.1,
      congrArg (x⁻¹ + ·) (error_spec hx).2⟩
  have ht : Tendsto (fun x : ℝ => |x⁻¹ - c⁻¹|) (𝓝 c) (𝓝 0) := by
    simpa using ((tendsto_id.inv₀ hc.ne').sub_const c⁻¹).abs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_nhds hc, ht.eventually (eventually_lt_nhds
    (by positivity : 0 < ε / 4))] with d hd hd'
  rw [Real.dist_eq]
  have h := contraction (step d hd).1 (step c hc).1
  rw [← (error_spec hd).2, ← (error_spec hc).2] at h
  linarith only [h, hd', hε, fixed_distance (step d hd).1 (step c hc).1
    (step d hd).2 (step c hc).2]

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have ht : Tendsto (fun c : ℝ => 4 * exp (-c / 2)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 4
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ hc => (error_spec hc).1.1) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with c hc
  obtain ⟨⟨he, _⟩, heq⟩ := error_spec hc
  have h := contraction (add_pos_of_pos_of_nonneg (inv_pos.mpr hc) he) (inv_pos.mpr hc)
  rw [← heq, inv_inv, add_sub_cancel_left, abs_of_nonneg he] at h
  have hb : mmse c ≤ exp (-c / 2) := by
    rw [mmse, show 2 = 1 + 1 from rfl, moment_centered hc.le]
    refine mul_le_of_le_one_right (exp_pos _).le ((Real.le_norm_self _).trans ?_)
    simpa only [probReal_univ, mul_one, pow_one] using
      norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
        (f := fun z => sech (√c * z)) (C := 1) (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sech_pos _).le]; exact sech_le_one _)
  linarith only [le_abs_self (error c - mmse c), h, hb, exp_pos (-c / 2)]

def curve (c : ℝ) := Potential.optimum c 0 + binary 1

private theorem normalized (hu : 0 < u) : Potential.binary u = binary u - binary 1 := by
  have h : uIcc 1 u ⊆ Ioi 0 := by
    intro x hx
    rcases mem_uIcc.mp hx with h | h
    · exact zero_lt_one.trans_le h.1
    exact hu.trans_le h.1
  have hcont : ContinuousOn (fun t => mmse t / 2) (uIcc 1 u) :=
    fun _ hx => ((hasDerivAt_mmse (h hx)).div_const 2).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => binary_derivative (h hx)) hcont.intervalIntegrable

private def trial (c e : ℝ) :=
  (log (1 + c * e) - e * (c⁻¹ + e)⁻¹) / 2 + binary (c⁻¹ + e)⁻¹

private theorem trial_eq (hc : 0 < c) (he : 0 ≤ e) :
    trial c e = Potential.value c 0 e + binary 1 := by
  have h : 0 < c⁻¹ + e := by positivity
  rw [trial, Potential.value, zero_add, normalized (inv_pos.mpr h), ← log_div h.ne'
    (inv_pos.mpr hc).ne', show (c⁻¹ + e) / c⁻¹ = 1 + c * e by field_simp]
  ring

private theorem curve_eq (hc : 0 < c) : curve c = trial c (error c) := by
  obtain ⟨he, h⟩ := error_spec hc
  rw [curve, trial_eq hc he.1, Potential.optimum_eq hc le_rfl he (by
    simpa only [Potential.update, zero_add] using h)]

private theorem curve_le (hc : 0 < c) (he : 0 ≤ e) : curve c ≤ trial c e := by
  rcases eq_or_ne e (error c) with rfl | h
  · exact (curve_eq hc).le
  obtain ⟨hx, hx'⟩ := error_spec hc
  rw [curve_eq hc, trial_eq hc hx.1, trial_eq hc he]
  exact add_le_add_left (Potential.strict_minimum hc le_rfl hx.1
    (by simpa only [Potential.update, zero_add] using hx') he h).le _

private theorem log_tangent (hu : 0 < u) (hv : 0 < v) :
    (v - u) / v ≤ log v - log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  rw [sub_div, div_self hv.ne']
  linarith only [h]

theorem curve_bounds (hc : 0 < c) : 0 ≤ curve c ∧ curve c ≤ log 2 := by
  refine ⟨?_, (curve_le hc le_rfl).trans ?_⟩
  · rw [curve_eq hc, trial]
    have he := (error_spec hc).1.1
    refine add_nonneg (div_nonneg (sub_nonneg.mpr ?_) (by norm_num)) (binary_nonneg (by positivity))
    have h := log_tangent zero_lt_one (by positivity : 0 < 1 + c * error c)
    rw [log_one, sub_zero] at h
    exact le_trans (by apply le_of_eq; field_simp; ring) h
  simpa [trial] using binary_upper hc.le

private theorem binary_tangent (hu : 0 < u) (huv : u < v) :
    mmse v / 2 * (v - u) ≤ binary v - binary u := by
  have hm : AntitoneOn mmse (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun _ hx =>
      (hasDerivAt_mmse hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hasDerivAt_mmse (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_mmse (interior_subset hx)).deriv]
    exact neg_nonpos.mpr (moment_nonneg _ _)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope binary (fun t => mmse t / 2)
    huv binary_continuous.continuousOn (fun _ ht => binary_derivative (hu.trans ht.1))
  rw [← le_div_iff₀ (sub_pos.mpr huv), ← he]
  exact div_le_div_of_nonneg_right (hm (hu.trans ht.1) (hu.trans huv) ht.2.le) (by norm_num)

theorem curve_secant (hc : 0 < c) (hd : c < d) :
    (d - c) * slope d (error d) ≤ curve d - curve c := by
  have hd₀ := hc.trans hd
  obtain ⟨⟨he, _⟩, heq⟩ := error_spec hd₀
  have hb := binary_tangent (by positivity : 0 < (c⁻¹ + error d)⁻¹)
    (inv_lt_inv₀ (by positivity) (by positivity : 0 < d⁻¹ + error d) |>.mpr
      (add_lt_add_left ((inv_lt_inv₀ hd₀ hc).mpr hd) _))
  rw [← heq] at hb
  have hl := log_tangent (by positivity : 0 < 1 + c * error d)
    (by positivity : 0 < 1 + d * error d)
  rw [show (1 + d * error d - (1 + c * error d)) / (1 + d * error d) =
    2 * ((d - c) * slope d (error d)) by unfold slope; field_simp; ring] at hl
  refine le_trans ?_ (sub_le_sub_left (curve_le hc he) (curve d))
  rw [curve_eq hd₀, trial, trial]
  linarith only [hl, hb]

end MimoAllSNR.BitFirst.Area
