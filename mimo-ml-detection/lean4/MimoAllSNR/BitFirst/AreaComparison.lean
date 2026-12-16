import MimoAllSNR.BitFirst.ScalarEnvelope
import MimoAllSNR.BitFirst.StateEvolution

/-! Fixed-parameter optimality, by the area under the output error curve.
The finite-dimensional entropy secant uses the left endpoint and the
scalar potential uses the right endpoint. On a fixed uniform partition
the discrepancy telescopes to one mesh term. No uniformity in AMP depth
or interchange of a derivative with the dimension limit is needed. -/

noncomputable section

open Filter Real
open scoped Topology

namespace MimoAllSNR.BitFirst.Area

open AllSNR Scalar

variable {c d ε x y : ℝ}

def bayes (n : ℕ) (c : ℝ) := MSE c (posteriorMean (n := n) c)

theorem bayes_nonneg (n : ℕ) (c : ℝ) : 0 ≤ bayes n c :=
  mse_nonneg (measurable_posteriorMean n c) (abs_posteriorMean_le_one c) c

theorem bayes_upper (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bayes n c < error c + ε := by
  have hv := add_pos_of_pos_of_nonneg (inv_pos.mpr hc) (error_spec hc).1.1
  have ht := mmse_limit hc hv (congrArg (c⁻¹ + ·) (error_spec hc).2)
  rw [← (error_spec hc).2] at ht
  obtain ⟨t, ht'⟩ := (ht.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))).exists
  have hs : Tendsto (fun n : ℕ => (n, c)) atTop (atTop ×ˢ 𝓝 c) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [((AMP.training_state_evolution c hc t).comp hs).eventually
    (eventually_lt_nhds ht'), eventually_gt_atTop 0] with n hn hn'
  have h := bit_excess_sq_le_MSE hn' c (Training.measurable_soft (trainingRows_le n) c t)
    (Training.soft_bound _ _ _)
  exact lt_of_le_of_lt (sub_nonneg.mp ((sq_nonneg _).trans h)) hn

private theorem slope_lt (hc : 0 < c) (hx : 0 ≤ x) (h : x < y) :
    slope c x < slope c y := by
  have hy := hx.trans_lt h
  rw [slope, slope, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private theorem slope_bounds (hc : 0 < c) :
    0 ≤ slope c (error c) ∧ slope c (error c) ≤ 1 / 2 := by
  obtain ⟨h, h'⟩ := (error_spec hc).1
  rw [slope]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h', mul_nonneg hc.le h]

private theorem local_cost (hc : 0 < c) (hd : c < d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, remaining n c - remaining n d ≤
      (d - c) * slope c (error c) + ε := by
  have he := (error_spec hc).1.1
  have ht : ContinuousAt (fun x => (d - c) * slope c x) (error c) := by
    unfold slope
    fun_prop (disch := positivity)
  obtain ⟨y, hy, hy'⟩ := (ht.eventually
    (eventually_lt_nhds (lt_add_of_pos_right _ hε))).exists_gt
  filter_upwards [bayes_upper hc (sub_pos.mpr hy)] with n hn
  rw [add_sub_cancel] at hn
  exact (output_secant (measurable_posteriorMean n c) (abs_posteriorMean_le_one c) hc.le hd).trans
    ((mul_le_mul_of_nonneg_left (slope_lt hc (bayes_nonneg n c) hn).le
      (sub_nonneg.mpr hd.le)).trans hy'.le)

private theorem mesh_cost (hc : 0 < c) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      remaining n c - remaining n (c + k * h) ≤ curve (c + k * h) - curve c +
        h * (slope c (error c) - slope (c + k * h) (error (c + k * h))) + ε := by
  induction k with
  | zero =>
    intro ε hε
    simp [hε.le]
  | succ k ih =>
    intro ε hε
    let a := c + k * h
    have ha : 0 < a := by unfold a; positivity
    have hh' : a < a + h := lt_add_of_pos_right _ hh
    have hstep := curve_secant ha hh'
    filter_upwards [ih _ (half_pos hε), local_cost ha hh' (half_pos hε)] with n hn hs
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    dsimp only [a] at hs hstep
    linarith only [hn, hs, hstep]

theorem area_cost (hc : 0 < c) (hd : c < d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, remaining n c - remaining n d ≤ curve d - curve c + ε := by
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (d - c)).eventually
      (eventually_lt_nhds hε))).exists
  have hk₀ : 0 < (k : ℝ) := by positivity
  let h := (d - c) / k
  have hh : 0 < h := div_pos (sub_pos.mpr hd) hk₀
  have he : c + k * h = d := by unfold h; rw [mul_div_cancel₀ _ hk₀.ne', add_sub_cancel]
  filter_upwards [mesh_cost hc hh k _ (half_pos hε)] with n hn
  rw [he] at hn
  have hb := mul_le_mul_of_nonneg_left (sub_le_self (slope c (error c))
    (slope_bounds (hc.trans hd)).1 |>.trans (slope_bounds hc).2) hh.le
  change h < ε at hk'
  linarith only [hn, hb, hk']

private theorem near_zero (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, log 2 - curve c - ε ≤ remaining n c := by
  let a := min (c / 2) (ε / 2)
  have ha : 0 < a := by unfold a; positivity
  have hac : a < c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have ht : Tendsto (fun n => remaining n 0) atTop (𝓝 (log 2)) := by
    simp_rw [remaining_zero]
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (log 2)
  filter_upwards [area_cost ha hac (by positivity : 0 < ε / 4), eventually_gt_atTop 0,
    ht.eventually (eventually_gt_nhds (sub_lt_self _ (half_pos hε)))] with n h hn hzero
  linarith only [h, initial_cost hn ha, hzero, (curve_bounds ha).1,
    show a ≤ ε / 2 from min_le_right _ _]

private theorem near_infinity (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, remaining n c ≤ log 2 - curve c + ε := by
  obtain ⟨L, hL, hL'⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (eventually_lt_nhds (by positivity : 0 < ε / 4)))).exists
  have ht : Tendsto (fun d => L * error d) atTop (𝓝 0) := by
    simpa using error_limit.const_mul L
  obtain ⟨d, hd, hd'⟩ := ((eventually_gt_atTop c).and
    (ht.eventually (eventually_lt_nhds (by positivity : 0 < ε / 4)))).exists
  have hd₀ := hc.trans hd
  filter_upwards [area_cost hc hd (by positivity : 0 < ε / 4), eventually_gt_atTop 0,
    bayes_upper hd₀ (by positivity : 0 < ε / 4 / L)] with n h hn hb
  have hr := terminal_cost hn (measurable_posteriorMean n d) (abs_posteriorMean_le_one d)
    hd₀.le hL.le
  change remaining n d ≤ exp (-L) + L * bayes n d at hr
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hL] at hb
  linarith only [h, hb, hr, hd', hL', (curve_bounds hd₀).2]

theorem remaining_limit (hc : 0 < c) :
    Tendsto (fun n => remaining n c) atTop (𝓝 (log 2 - curve c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [near_zero hc (half_pos hε), near_infinity hc (half_pos hε)] with n hl hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hl, hu, hε]

/-- A persistent input MSE improvement would violate the entropy drop
on a single short interval immediately to the right of the target SNR. -/
theorem bayes_lower : BayesLower := by
  intro c hc v hv he ε hε
  rw [← error_eq hc hv he]
  rcases le_or_gt (error c - ε) 0 with h | h
  · exact Eventually.of_forall fun n => h.trans (bayes_nonneg n c)
  have he₀ := (error_spec hc).1.1
  have hs : ContinuousAt (fun d => slope d (error d)) c := by
    have := error_continuous hc
    unfold slope
    fun_prop (disch := positivity)
  have hgap := slope_lt hc h.le (sub_lt_self _ hε)
  obtain ⟨d, hd, hd'⟩ := (hs.eventually (eventually_gt_nhds hgap)).exists_gt
  have hlt : (d - c) * slope c (error c - ε) <
      (log 2 - curve c) - (log 2 - curve d) := by
    rw [sub_sub_sub_cancel_left]
    exact (mul_lt_mul_of_pos_left hd' (sub_pos.mpr hd)).trans_le (curve_secant hc hd)
  filter_upwards [((remaining_limit hc).sub (remaining_limit (hc.trans hd))).eventually
    (eventually_gt_nhds hlt)] with n hn
  by_contra! hbad
  have hs' := slope_lt hc (bayes_nonneg n c) hbad
  have hout := output_secant (measurable_posteriorMean n c) (abs_posteriorMean_le_one c) hc.le hd
  exact (not_lt_of_ge (hout.trans (mul_le_mul_of_nonneg_left hs'.le (sub_nonneg.mpr hd.le)))) hn

end MimoAllSNR.BitFirst.Area

namespace MimoAllSNR.AllSNR

theorem fixedAMP : FixedAMP :=
  FixedAMP.of_scalar AMP.training_state_evolution BitFirst.Area.bayes_lower

theorem bitEstimates : BitEstimates := fixedAMP.bits

theorem all_snr_of_radius (hr : RegularRadiusEstimate) : UniformRelativeRisk bounded :=
  all_snr_of_regular fixedAMP hr

end MimoAllSNR.AllSNR
