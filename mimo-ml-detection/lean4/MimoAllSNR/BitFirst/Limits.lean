import MimoAllSNR.Reduction

/-! Growing-SNR bit risks in the physical experiment.  Comparing joint ML
directly with the genie avoids any AMP or pinned-list hypothesis. -/

noncomputable section

open Filter MeasureTheory
open Real (exp log)
open scoped Topology Real

namespace MimoAllSNR.BitFirst

open AllSNR

private theorem small_geometry_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      (n : ℝ)⁻¹ + exp (-(n : ℝ) / 40) ≤ ε * g n ρ := by
  have hp : 0 < ε * ((√(2 * π))⁻¹ * exp (-1)) := by positivity
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
    tendsto_natCast_atTop_atTop).const_mul 41
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (2 ^ 20), ht.eventually (gt_mem_nhds hp)] with n hn he
  intro ρ hρ hu
  have hn' : (0 : ℝ) < n := by positivity
  have hd : exp (-(n : ℝ) / 40) ≤ 40 / n := by
    rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hn']
    linarith only [Real.add_one_le_exp ((n : ℝ) / 40)]
  apply (mul_le_mul_iff_left₀ (show 0 < (n : ℝ) ^ (1 / 5 : ℝ) by positivity)).mp
  rw [mul_assoc ε]
  refine le_trans ?_ (he.le.trans (mul_le_mul_of_nonneg_left
    (Validation.genie_floor hn hρ.le hu) hε.le))
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply, show -(4 / 5 : ℝ) = 1 / 5 - 1 by norm_num,
    Real.rpow_sub hn', Real.rpow_one]
  ring

/-- Below the row-validation switch, use the *square* channel event also
for ML. Its entry depth may be fixed before choosing the SNR or dimension. -/
private theorem low_geometry {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, c ≤ ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      ∀ b : ℕ, 128 ≤ b → 3 * (b : ℝ) ≤ 2 * ρ → ∀ x : Word n,
        (law n).real {s | ¬CorrectionGeometry ρ x s.1 s.2 b} ≤ ε * g n ρ := by
  obtain ⟨T, a, ha, hg⟩ := Correction.training_geometry
  obtain ⟨c, hc⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (eventually_ge_atTop (max 1 (max (16 / a) (T : ℝ)))))
  refine ⟨max 1 c, lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hg, small_geometry_cost hε,
    (depth_tendsto.comp depth_tendsto).eventually (eventually_ge_atTop T)] with n hn hg he ht
  intro ρ hr hu b hb hs x
  obtain ⟨h₁, h₂, h₃⟩ := (show 1 ≤ ρ ^ (1 / 4 : ℝ) ∧ 16 / a ≤ ρ ^ (1 / 4 : ℝ) ∧
    (T : ℝ) ≤ ρ ^ (1 / 4 : ℝ) by simpa only [max_le_iff] using hc ρ (max_le_iff.mp hr).2)
  have hρ := zero_lt_one.trans_le (max_le_iff.mp hr).1
  have hinit : T ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊ :=
    le_min (ht.trans (Nat.le_add_left _ _)) (Nat.cast_le.mp (h₃.trans (Nat.le_ceil _)))
  have hl : b ≤ Nat.clog 2 n / 8 := by
    have hh : 8 * b ≤ Nat.clog 2 n := by
      exact_mod_cast (by linarith only [hs, hu, Nat.cast_nonneg (α := ℝ) b] :
        8 * (b : ℝ) ≤ Nat.clog 2 n)
    omega
  let U := {H : Channel n | ¬TrainingGeometry H x T a}
  let W := {w : Vec n | 3 * (n : ℝ) / 2 ≤ sqNorm w}
  calc
    _ ≤ (law n).real ((U ×ˢ Set.univ) ∪ (Set.univ ×ˢ W)) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [costs_distinct hρ x] with s hi
      intro h
      by_contra hh
      have hG : TrainingGeometry s.1 x T a := not_not.mp fun e => hh (.inl ⟨e, Set.mem_univ _⟩)
      have hw : sqNorm s.2 ≤ 3 * (n : ℝ) / 2 :=
        le_of_not_ge fun e => hh (.inr ⟨Set.mem_univ _, e⟩)
      have hf : Complexity.FirstBall s.1 x T a := ⟨hG.gain, hG.dual_gain, hG.bias,
        hG.separation, hG.restricted 128 le_rfl (hb.trans hl)⟩
      apply h
      refine ⟨(entry_iff_starts ?_).mpr (hf.entry hn hρ ha hw h₁
        ((div_le_iff₀' ha).mp h₂) hinit (min_le_right _ _)),
        fun j hj hj' => hG.restricted j hj (hj'.trans hl)⟩
      intro u v huv
      apply hi
      simp only [data, cost_normalized hρ, scaled_observe hρ, huv]
    _ ≤ _ := by
      refine (measureReal_union_le _ _).trans ?_
      rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
        mul_one, one_mul]
      exact (add_le_add (hg x) (Complexity.noise_norm_tail n)).trans (he ρ hρ hu)

/-- Simultaneous in the measurable warm start. The two schedules and ML
are controlled even for SNRs growing more slowly than `log log n`. -/
theorem transition_genie {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, c ≤ ρ → ρ ≤ 6 * (Nat.clog 2 n : ℝ) →
      ρ < start n → B_ML n ρ - g n ρ ≤ ε * g n ρ ∧
        ∀ warm : Detector n, Measurable warm → ∀ mode,
          B ρ (parallelDetector ρ warm mode) - g n ρ ≤ ε * g n ρ := by
  obtain ⟨c, hc, hm⟩ := full_margins_above (half_pos hε)
  obtain ⟨d, _, hd⟩ := low_geometry (half_pos hε)
  refine ⟨max c d, lt_max_of_lt_left hc, ?_⟩
  filter_upwards [hm, hd, Correction.geometry_relative (half_pos hε)] with n hm hd hg
  intro ρ hr hu hs
  obtain ⟨hc', hd'⟩ := max_le_iff.mp hr
  obtain ⟨b, hb, hb', ht, h⟩ := hm ρ hc' hu
  have hG : ∀ x : Word n, (law n).real {s | ¬CorrectionGeometry ρ x s.1 s.2 b} ≤
      ε / 2 * g n ρ := by
    rcases le_total ρ ((Nat.clog 2 n : ℝ) / 8) with hl | hl
    · exact hd ρ hd' hl b hb ht
    · exact hg ρ hl hu hs b hb'
  simpa only [← add_mul, add_halves] using h _ hG

private theorem rare_ML {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → 6 * (Nat.clog 2 n : ℝ) ≤ ρ → ρ < start n →
      B_ML n ρ ≤ g n ρ + ε * g n ρ := by
  filter_upwards [eventually_gt_atTop 0, Correction.agreement hε] with n hn he
  intro ρ hρ hl hs
  have hi (i : Fin n) : risk ρ (bitLoss (jointML n ρ) i) ≤ g n ρ + ε * g n ρ := by
    conv_rhs => lhs; rw [← genie_risk_eq_g hρ.le i]
    refine risk_le_off (isLoss_bit (measurable_jointML n ρ) i) (isLoss_genie _ _)
      (fun _ _ => by unfold genieLoss miss; split <;> norm_num) hρ
      (he ρ (by linarith only [hl, hρ]) hs) ?_
    intro x z _ hx
    have heq : jointML n ρ z = fun j => genie ρ j x z :=
      not_not.mp fun h => hx (.inr ⟨hl, h⟩)
    simp only [bitLoss, heq, genieLoss, le_refl]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

/-- One dimension onset and one SNR onset, with no upper bound on SNR.
At extreme SNR only a competitor differing in at least two bits is charged. -/
theorem growing_optima {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, c ≤ ρ →
      0 < g n ρ ∧ g n ρ ≤ B_bit n ρ ∧ B_bit n ρ ≤ B_ML n ρ ∧
        B_ML n ρ ≤ (1 + ε) * g n ρ := by
  obtain ⟨c, hc, ht⟩ := transition_genie hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht, rare_ML hε, small_relative hε,
    cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000)] with n hn ht hr he hsize
  intro ρ hl
  have hρ := hc.trans_le hl
  refine ⟨g_pos _ _, g_le_B_bit hn hρ.le, B_bit_le_B_ML _ _, ?_⟩
  rw [add_mul, one_mul]
  rcases lt_or_ge ρ (start n) with hs | hs
  · rcases le_total ρ (6 * (Nat.clog 2 n : ℝ)) with hu | hu
    · linarith only [(ht ρ hl hu hs).1]
    · exact hr ρ hρ hu hs
  have hm (x : Word n) : prob ρ (multi ρ) x ≤ ε * g n ρ :=
    (two_tests hn hρ hs hsize x).1.trans (he ρ hρ)
  exact (risk_comparison hn hρ (measurable_jointML n ρ) hm fun x z h =>
    ⟨no_multi h (jointML_spec ρ z x), jointML_spec ρ z x⟩).1

private theorem ratio_limit {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 ≤ f n - 1 ∧ f n - 1 ≤ ε) :
    Tendsto f atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h 1 zero_lt_one] with n hn using ha.trans_le (sub_nonneg.mp hn.1)
  · filter_upwards [h _ (half_pos (sub_pos.mpr hb))] with n hn
    linarith only [hb, hn.2]

theorem optima_div_genie {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => B_ML n (s n) / g n (s n)) atTop (𝓝 1) ∧
    Tendsto (fun n => B_bit n (s n) / g n (s n)) atTop (𝓝 1) := by
  constructor <;> apply ratio_limit <;> intro ε hε <;>
    obtain ⟨c, _, hu⟩ := growing_optima hε <;>
    filter_upwards [hu, hs.eventually (eventually_ge_atTop c)] with n hu hn
  · obtain ⟨hg, hb, hm, ht⟩ := hu _ hn
    exact ratio_bounds hg (hb.trans hm) ht
  · obtain ⟨hg, hb, hm, ht⟩ := hu _ hn
    exact ratio_bounds hg hb (hm.trans ht)

/-- The actual bounded detector, including validation, capped correction,
early returns and the spectral path. No condition on fixed-SNR AMP. -/
theorem bounded_div_genie {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hu : ∀ᶠ n in atTop, s n / n < tailStart n) :
    Tendsto (fun n => B (s n) (bounded n (s n)) / g n (s n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => B (s n) (bounded n (s n)) / B_bit n (s n)) atTop (𝓝 1) := by
    apply ratio_limit
    intro ε hε
    obtain ⟨c, _, hb⟩ := bounded_growing hε
    filter_upwards [hb, hs.eventually (eventually_ge_atTop c), hu] with n h hr ht
    exact (h _ hr ht).1.2
  have ht := h.mul (optima_div_genie hs).2
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_ge_atTop 0)] with n hn hr
  have hb := (g_pos _ _).trans_le (g_le_B_bit hn hr)
  rw [← mul_div_assoc, div_mul_cancel₀ _ hb.ne']

theorem bounded_div_genie_sublinear {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hu : Tendsto (fun n => s n / n) atTop (𝓝 0)) :
    Tendsto (fun n => B (s n) (bounded n (s n)) / g n (s n)) atTop (𝓝 1) := by
  apply bounded_div_genie hs
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) 1] with n he ht using he.trans_le ht

private theorem log_snr_scale :
    Tendsto (fun n : ℕ => n * g n (log n) / √(n / (2 * π * log n))) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => log n / √n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  have h := (g_div_Q_sqrt hs ht).mul (Q_sqrt_asymptotic hs)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  have hQ := Q_pos (√(log n))
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (by positivity),
    Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- At `ρ = log n` the expected *number* of errors grows, although the
error fraction vanishes. The block converse applies to every measurable rule. -/
theorem log_snr :
    let scale := fun n : ℕ => √(n / (2 * π * log n))
    Tendsto (fun n : ℕ => n * B (log n) (bounded n (log n)) / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => n * B_ML n (log n) / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => n * B_bit n (log n) / scale n) atTop (𝓝 1) ∧
    ∀ D : ∀ n, Detector n, (∀ᶠ n in atTop, Measurable (D n)) →
      Tendsto (fun n : ℕ => P (log n) (D n)) atTop (𝓝 1) := by
  intro scale
  have hs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hcount (f : ℕ → ℝ) (hf : Tendsto (fun n => f n / g n (log n)) atTop (𝓝 1)) :
      Tendsto (fun n : ℕ => n * f n / scale n) atTop (𝓝 1) := by
    have h := hf.mul log_snr_scale
    rw [one_mul] at h
    refine h.congr fun n => ?_
    have hg := g_pos n (log n)
    unfold scale
    field_simp
  obtain ⟨hm, hb⟩ := optima_div_genie hs
  refine ⟨hcount _ (bounded_div_genie_sublinear hs hu), hcount _ hm, hcount _ hb, ?_⟩
  intro D hd
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · filter_upwards [eventually_gt_atTop 1, hd, block_converse (half_pos (sub_pos.mpr ha))]
      with n hn hd hc
    have h₁ : (1 : ℝ) < n := by exact_mod_cast hn
    have hl : log n ≤ 4 * (Nat.clog 2 n : ℝ) / 3 := by
      have h := Real.log_le_log (by positivity) (show (n : ℝ) ≤ 2 ^ Nat.clog 2 n by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
      rw [Real.log_pow] at h
      linarith only [h, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (Nat.cast_nonneg (Nat.clog 2 n)), Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
    exact lt_of_lt_of_le (by linarith only [ha])
      ((hc _ (Real.log_pos h₁).le hl).trans (P_ML_le _ hd))
  · filter_upwards [hd] with n h using (P_le_one _ h).trans_lt hb'

/-! ### Quantitative matching on the critical band

Retain the factor exponential in `L` in the one-column window probability
*before* raising it to the `L + 1` power. All other exceptional events
decay faster, even for the last restricted Gram level. -/

namespace Matching

open Real

private abbrev L (n : ℕ) : ℝ := Nat.clog 2 n
private def level (n : ℕ) := 7 * Nat.clog 2 n / 8
private def unit (n : ℕ) := exp (-0.05 * L n ^ 2)

private structure Scale (n : ℕ) : Prop where
  pos : 0 < n
  large : 10000 ≤ L n
  lower : 0.68 * L n ≤ log n
  upper : log n ≤ 0.70 * L n
  slack : 100000000 * L n ^ 2 ≤ exp (0.01 * L n)

private theorem depth : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.comp depth_tendsto

private theorem scales : ∀ᶠ n in atTop, Scale n := by
  have ht : Tendsto (fun n => L n ^ 2 * exp (-0.01 * L n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_two] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 0.01 (by norm_num)).comp depth
  filter_upwards [eventually_gt_atTop 1, depth.eventually (eventually_ge_atTop 10000),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000000))] with n hn hl hs
  refine ⟨by omega, hl, ?_, ?_, ?_⟩
  · have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ (Nat.clog 2 n - 1) < n by
      exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn)
    rw [log_pow, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one] at h
    change (L n - 1) * log 2 < log n at h
    linarith only [h, hl, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ L n - 1 by linarith only [hl])]
  · have h := Real.log_le_log (by positivity) (show (n : ℝ) ≤ 2 ^ Nat.clog 2 n by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
    rw [log_pow] at h
    change log n ≤ L n * log 2 at h
    linarith only [h, hl, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ L n by linarith only [hl])]
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hs
    linarith only [hs]

variable {n : ℕ} {ρ : ℝ}

private theorem Scale.linear (s : Scale n) : 100000000 * L n ≤ exp (0.01 * L n) :=
  le_trans (by nlinarith only [s.large]) s.slack

private theorem Scale.start (s : Scale n) : 6 * L n ≤ AllSNR.start n := by
  have hn := s.pos
  refine le_trans ?_ (le_max_left _ _)
  rw [rpow_def_of_pos (by positivity)]
  exact le_trans (by linarith only [s.large, s.linear])
    (exp_le_exp.mpr (by linarith only [s.large, s.lower] :
      0.01 * L n ≤ log n * (9 / 10)))

private theorem Scale.level_bounds (s : Scale n) :
    128 ≤ level n ∧ level n ≤ Nat.clog 2 n ∧
      (level n : ℝ) ≤ 7 * L n / 8 ∧ 7 * L n ≤ 8 * level n + 7 := by
  have hl : 10000 ≤ Nat.clog 2 n := by exact_mod_cast s.large
  unfold level L
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (show 7 * Nat.clog 2 n / 8 * 8 ≤ 7 * Nat.clog 2 n by omega)
  · exact_mod_cast (show 7 * Nat.clog 2 n ≤ 8 * (7 * Nat.clog 2 n / 8) + 7 by omega)

private theorem Scale.mass (s : Scale n) :
    100000000 * L n ^ 2 ≤ n * fraction (level n) := by
  have hn := s.pos
  refine s.slack.trans ((le_log_iff_exp_le (mul_pos (by positivity) (fraction_pos _))).mp ?_)
  rw [log_mul (by positivity) (fraction_pos _).ne', fraction, one_div, log_inv, log_pow]
  linarith only [s.lower, s.large, s.level_bounds.2.2.1,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (level n)),
    Nat.cast_nonneg (α := ℝ) (level n)]

private theorem Scale.radius (s : Scale n) :
    localRadius n ≤ 0.005 ∧ 100000000 * L n ^ 2 ≤ localRadius n ^ 2 * n ∧
      16 * tolerance (level n) ^ 2 * budget n (level n) ≤ localRadius n ^ 2 := by
  have hn := s.pos
  have hf := fraction_pos (level n)
  obtain ⟨_, _, hb, hb'⟩ := s.level_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [localRadius, rpow_neg (by positivity), inv_le_iff_one_le_mul₀ (by positivity),
      rpow_def_of_pos (by positivity)]
    linarith only [s.large, s.lower, Real.add_one_le_exp (log n * (1 / 4))]
  · refine s.slack.trans ((le_log_iff_exp_le (by unfold localRadius; positivity)).mp ?_)
    rw [localRadius, log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity)]
    push_cast
    linarith only [s.lower, s.large]
  · have hd : 16 * tolerance (level n) ^ 2 ≤ exp (0.01 * L n) * fraction (level n) := by
      rw [tolerance, mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (show 16384 * (level n : ℝ) ≤
        exp (0.01 * L n) by linarith only [hb, s.large, s.linear]) hf.le]
    refine (mul_le_mul hd (budget_le _ _) (by positivity) (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by unfold localRadius; positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, fraction, one_div, log_inv, log_pow,
      log_pow, localRadius, log_rpow (by positivity)]
    push_cast
    linarith only [s.upper, s.large, hb', mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (level n)), Nat.cast_nonneg (α := ℝ) (level n)]

private theorem Scale.window (s : Scale n) (hl : 4 * L n / 3 ≤ ρ) (hu : ρ ≤ 6 * L n) :
    (n * (16 * localRadius n * √ρ * exp (-0.47 * ρ))) ^ (Nat.clog 2 n + 1) ≤ unit n := by
  have hn := s.pos
  have hρ : 0 < ρ := by linarith only [hl, s.large]
  have hq : √ρ ≤ ρ := le_of_sq_le_sq (by
    rw [Real.sq_sqrt hρ.le]
    nlinarith only [show 1 ≤ ρ by linarith only [hl, s.large]]) hρ.le
  have hs : log (16 * √ρ) ≤ 0.01 * L n :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith only [hq, hu, s.linear, s.large])
  have h : n * (16 * localRadius n * √ρ * exp (-0.47 * ρ)) ≤ exp (-0.05 * L n) := by
    rw [mul_right_comm (16 : ℝ), ← log_le_log_iff (by unfold localRadius; positivity)
      (by positivity), log_mul (by positivity) (by unfold localRadius; positivity),
      log_mul (by unfold localRadius; positivity) (by positivity),
      log_mul (by positivity) (by unfold localRadius; positivity), localRadius,
      log_rpow (by positivity), log_exp, log_exp]
    linarith only [hl, s.large, s.upper, hs]
  refine (pow_le_pow_left₀ (by unfold localRadius; positivity) h _).trans ?_
  rw [← exp_nat_mul, unit, exp_le_exp, Nat.cast_add, Nat.cast_one]
  change (L n + 1) * _ ≤ _
  linarith only [s.large]

private theorem Scale.noise (s : Scale n) : exp (-(0.01 ^ 2 / 8) * n) ≤ unit n := by
  have hn := s.pos
  have he : exp (0.01 * L n) ≤ n :=
    (le_log_iff_exp_le (by positivity)).mp (by linarith only [s.large, s.lower])
  exact exp_le_exp.mpr (by linarith only [s.slack, he, sq_nonneg (L n)])

private theorem geometry :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 4 * L n / 3 ≤ ρ → ∀ x : Word n,
      (law n).real {z | ¬CorrectionGeometry ρ x z.1 z.2 (level n)} ≤ 5 * n * unit n := by
  obtain ⟨T, a, A, c, ha, _, hc, hfirst⟩ := Complexity.FirstBall.tail
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp depth
  filter_upwards [scales, hfirst, depth.eventually (eventually_ge_atTop (-2 * log c)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A),
    (depth_tendsto.comp depth_tendsto).eventually (eventually_ge_atTop T),
    hpow.eventually (eventually_ge_atTop (max 1 (max (16 / a) (T : ℝ))))]
    with n s hfirst hlog hA hT hp
  intro ρ hl x
  have hn := s.pos
  have hρ : 0 < ρ := by linarith only [s.large, hl]
  have hq := hp.trans (rpow_le_rpow (show 0 ≤ L n by linarith only [s.large])
    (by linarith only [s.large, hl] : L n ≤ ρ) (by norm_num : (0 : ℝ) ≤ 1 / 4))
  obtain ⟨h₁, h₂, h₃⟩ := (show 1 ≤ ρ ^ (1 / 4 : ℝ) ∧ 16 / a ≤ ρ ^ (1 / 4 : ℝ) ∧
    (T : ℝ) ≤ ρ ^ (1 / 4 : ℝ) by simpa only [max_le_iff] using hq)
  have hinit : T ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊ :=
    le_min (hT.trans (Nat.le_add_left _ _)) (Nat.cast_le.mp (h₃.trans (Nat.le_ceil _)))
  let F := {H : Channel n | Complexity.FirstBall H x T a ∧
    ‖Complexity.FirstBall.normalized (Complexity.FirstBall.asRows H)‖ ≤ 3}
  refine (correctionGeometry_tail hρ x (level n) F (fun _ hH _ hw =>
    hH.1.entry hn hρ ha hw h₁ ((div_le_iff₀' ha).mp h₂) hinit (min_le_right _ _))
    (fun _ hj _ => by
      refine le_trans ?_ (Complexity.FirstBall.restricted_tail hn hj)
      exact measureReal_mono fun _ h => ⟨h.1.2, h.2⟩)).trans ?_
  have htail : exp (-c * n) ≤ unit n := by
    have he : exp (0.01 * L n) ≤ c * n := by
      rw [← le_log_iff_exp_le (by positivity), log_mul hc.ne' (by positivity)]
      linarith only [hlog, s.lower, s.large]
    exact exp_le_exp.mpr (by linarith only [s.slack, he, sq_nonneg (L n)])
  have hf : (channelLaw n).real Fᶜ ≤ n * unit n + unit n := by
    let U := {H : Channel n | ¬Complexity.FirstBall H x T a}
    let V := {H : Complexity.FirstBall.Rows n | 3 < ‖Complexity.FirstBall.normalized H‖}
    refine (measureReal_mono (s₂ := U ∪ Complexity.FirstBall.asRows ⁻¹' V) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add ((hfirst x).trans
        (mul_le_mul hA htail (exp_pos _).le (by positivity)))
        ((event_bound (Complexity.FirstBall.asRows_law n)
          (U := Complexity.FirstBall.asRows ⁻¹' V) (V := V) (fun _ hz => hz)).trans
          ((Complexity.FirstBall.operator_tail hn).trans ?_))))
    · intro H hH
      exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' => hH ⟨not_not.mp h, h'⟩
    · exact (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])).trans s.noise
  have hcard : ((Finset.Icc 128 (level n)).card : ℝ) ≤ n := by
    have hl' : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
    have hb := s.level_bounds.2.1
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : level n + 1 - 128 ≤ n)
  have hmass : exp (-fraction (level n) * n) ≤ unit n :=
    exp_le_exp.mpr (by linarith only [s.mass, sq_nonneg (L n)])
  have ht : exp (-(0.5 ^ 2 / 8) * n) ≤ unit n :=
    (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])).trans s.noise
  have hp' : 0 ≤ unit n := (exp_pos _).le
  linarith only [hf, ht, le_mul_of_one_le_left hp' (Nat.one_le_cast.mpr hn),
    mul_le_mul hcard (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (Nat.cast_nonneg n)]

private theorem relative :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 6 * L n →
      16 * n * unit n ≤ exp (-0.02 * (log n) ^ 2) * g n ρ := by
  let c := 0.1 * ((√(2 * π))⁻¹ * exp (-1))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [scales, depth.eventually (eventually_ge_atTop (log 16 - log c))] with n s h
  intro ρ hρ hu
  have hn := s.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g_exp_lower hn hρ.le) (exp_pos _).le)
  change 16 * n * unit n ≤ exp _ * (c * exp _)
  rw [unit, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_mul hc.ne' (by positivity), log_exp, log_exp, log_exp]
  have hs : (log n) ^ 2 ≤ (L n) ^ 2 := pow_le_pow_left₀
    (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (by linarith only [s.upper, s.large]) _
  nlinarith only [s.large, s.upper, h, hu, hs]

/-- A per-transmitted-word estimate for the actual truncated subcube.
The start can be selected using the very same observation. -/
theorem local_disagreement :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ → ρ ≤ 6 * (Nat.clog 2 n : ℝ) →
      ∀ (w : Detector n) (x : Word n),
        prob ρ (fun _ z => localDetector ρ w z ≠ jointML n ρ z) x ≤
          exp (-0.02 * (log n) ^ 2) * g n ρ := by
  filter_upwards [scales, geometry, relative] with n s hg hr
  intro ρ hl hu w x
  change 4 * L n / 3 ≤ ρ at hl
  change ρ ≤ 6 * L n at hu
  have hρ : 400 ≤ ρ := by linarith only [s.large, hl]
  obtain ⟨hb, hb', ht, _⟩ := s.level_bounds
  have hJ := hb'.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ 1)))
  have hk : 0 < budget n (level n) :=
    Nat.le_floor (by push_cast; nlinarith only [s.mass, s.large])
  refine (localDetector_disagreement s.pos hρ x w hb (by linarith only [ht, hl, s.large])
    hJ hk s.radius.1 s.radius.2.2).trans (le_trans ?_ (hr ρ (by linarith only [hρ]) hu))
  have hw : exp (-(n * fraction (level n) / 2)) ≤ unit n :=
    exp_le_exp.mpr (by linarith only [s.mass, sq_nonneg (L n)])
  have hd : exp (-(localRadius n ^ 2 / 8) * n) ≤ unit n :=
    exp_le_exp.mpr (by linarith only [s.radius.2.1, sq_nonneg (L n)])
  have hp : 0 ≤ unit n := (exp_pos _).le
  linarith only [hg ρ hl x, hw, s.noise, s.window hl hu, hp,
    le_mul_of_one_le_left hp (Nat.one_le_cast.mpr s.pos),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]

private theorem bit_comparison {D E : Detector n} (hD : Measurable D) (hE : Measurable E)
    (hn : 0 < n) (hρ : 0 < ρ) {b : ℝ} {U : Event n} (hu : ∀ x, prob ρ U x ≤ b)
    (he : ∀ x z, ¬U x z → D z = E z) : B ρ D ≤ B ρ E + b := by
  have hi (i : Fin n) : risk ρ (bitLoss D i) ≤ risk ρ (bitLoss E i) + b := by
    refine risk_le_off (isLoss_bit hD i) (isLoss_bit hE i)
      (fun _ _ => by unfold bitLoss miss; split <;> norm_num) hρ hu ?_
    intro x z _ hx
    simp only [bitLoss, he x z hx, le_refl]
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => hi i) (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (by positivity)] at h
  exact h

/-- The numerator in the bit comparison is joint ML, not Bayes bit MAP.
Only the block comparison has a predetermined sign. -/
theorem ratios_of_disagreement {D : Detector n} (hD : Measurable D) (hn : 0 < n)
    (hρ : 0 < ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ x, prob ρ (fun _ z => D z ≠ jointML n ρ z) x ≤ ε * g n ρ) :
    |B_ML n ρ / B ρ D - 1| ≤ ε ∧
    0 ≤ P ρ D / P_ML n ρ - 1 ∧ P ρ D / P_ML n ρ - 1 ≤ ε := by
  have hm := measurable_jointML n ρ
  have h₁ : B ρ D ≤ B_ML n ρ + ε * g n ρ :=
    bit_comparison hD hm hn hρ hu fun _ _ h => not_not.mp h
  have h₂ : B_ML n ρ ≤ B ρ D + ε * g n ρ :=
    bit_comparison hm hD hn hρ hu fun _ _ h => (not_not.mp h).symm
  have h₃ : P ρ D ≤ P_ML n ρ + ε * g n ρ := by
    refine risk_le_off (isLoss_block hD) (isLoss_block hm)
      (fun _ _ => by unfold blockLoss miss; split <;> norm_num) hρ hu ?_
    intro x z _ hx
    simp only [blockLoss, not_not.mp hx, le_refl]
  have hb := g_le_B hn hρ.le hD
  have hp := g_le_P_ML hn hρ.le
  have hb' := (g_pos n ρ).trans_le hb
  constructor
  · rw [abs_le, le_sub_iff_add_le, le_div_iff₀ hb', sub_le_iff_le_add, div_le_iff₀ hb']
    constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hb hε]
  · exact ratio_bounds ((g_pos _ _).trans_le hp) (P_ML_le _ hD)
      (by linarith only [h₃, mul_le_mul_of_nonneg_left hp hε])

/-- Fast matching for the operational rule, including the lower endpoint
of the local branch. This is an estimate on ratios of expected risks. -/
theorem bounded_fast_match :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ → ρ < 6 * (Nat.clog 2 n : ℝ) →
      let ε := exp (-0.02 * (log n) ^ 2)
      |B_ML n ρ / B ρ (bounded n ρ) - 1| ≤ ε ∧
      0 ≤ P ρ (bounded n ρ) / P_ML n ρ - 1 ∧ P ρ (bounded n ρ) / P_ML n ρ - 1 ≤ ε := by
  filter_upwards [scales, local_disagreement] with n s h
  intro ρ hl hu
  have hρ : 0 < ρ := by linarith only [hl, s.large]
  have hlow : ¬ρ ≤ (Nat.clog 2 n : ℝ) / 8 := by linarith only [hl, s.large]
  have he : bounded n ρ = localDetector ρ (warm n ρ) := by
    funext z
    simp only [bounded, detector, hu.trans_le s.start, boundedPlan, bitFirst,
      hlow, hl, hu, and_self, ↓reduceIte]
  rw [he]
  exact ratios_of_disagreement (measurable_localDetector _ (measurable_warm _ _))
    s.pos hρ (exp_pos _).le (h ρ hl hu.le _)

end Matching

/-! ### Additive guarantees without the shifted-witness estimate

At SNR at least `n` we can charge *every* failure of the quick path.
This does not give a relative estimate at arbitrarily high SNR. -/

private theorem quick_error {n T : ℕ} {ρ a p : ℝ} (hn : 1 < n) (hρ : (n : ℝ) ≤ ρ)
    (hk : 2 ≤ budget n 128) (ha : 0 < a) (hq : 1 ≤ ρ ^ (1 / 4 : ℝ))
    (haq : 16 ≤ a * ρ ^ (1 / 4 : ℝ))
    (ht : T ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊)
    (hg : ∀ x, (channelLaw n).real {H | ¬Complexity.FirstBall H x T a} ≤ p) :
    P ρ (bounded n ρ) ≤ p + (exp (-(n : ℝ) / 40) + n * (2 * exp (-ρ / 36))) := by
  classical
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < ρ := by linarith
  have hr := (Real.rpow_lt_self_of_one_lt hn' (by norm_num : (9 : ℝ) / 10 < 1)).trans_le hρ
  have hs : start n ≤ ρ := max_le hr.le
    ((div_le_self (Nat.cast_nonneg _) (by linarith only [cutoff_four n])).trans hρ)
  have hm : Measurable (bounded n ρ) := concrete_implementation.measurable n ρ hp
  refine risk_le_of_word_integrals ρ (isLoss_block hm) fun x => ?_
  let U := {s : Sample n | bounded n ρ (data ρ x s) ≠ x}
  let G := {H : Channel n | ¬Complexity.FirstBall H x T a}
  have hU : MeasurableSet U := (measurableSet_eq_fun
    (hm.comp (measurable_data ρ x)) measurable_const).compl
  calc
    _ = (law n).real U := by
      rw [← integral_indicator_one hU]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases h : bounded n ρ (data ρ x s) = x
      · rw [Set.indicator_of_notMem (show s ∉ U from not_not.mpr h)]
        exact ite_eq_left h
      · rw [Set.indicator_of_mem (show s ∈ U from h)]
        exact ite_eq_right h
    _ ≤ _ := by
      refine (measureReal_mono (s₂ := (G ×ˢ Set.univ) ∪ Complexity.noiseException n ρ) ?_).trans
        ((measureReal_union_le _ _).trans (add_le_add ?_ (Complexity.noiseException_bound _ hp)))
      · intro s hu
        by_cases hf : Complexity.FirstBall s.1 x T a
        · right
          by_contra hw
          obtain ⟨hd, hpass⟩ := hf.quick hw (by omega) hk ha hp hr hq haq ht (warm n ρ)
          have he : initial n ρ (data ρ x s) = x := hd
          have hrej : data ρ x s ∉ Complexity.quickReject warm n ρ := by
            rw [show Complexity.quickReject warm n ρ =
              {z | ¬Complexity.QuickPass ρ z (initial n ρ z)} from ite_eq_left hs]
            simp only [Set.mem_ofPred_eq, he, not_not]
            exact hpass
          apply hu
          simp only [bounded, bounded_detector, hs.not_gt, hrej, ↓reduceIte, he]
        · exact Or.inl ⟨hf, Set.mem_univ _⟩
      · rw [measureReal_prod_prod, probReal_univ, mul_one]
        exact hg x

/-- Exponential *absolute* block error, including the unresolved part of
the pinned range. The proof does not even require a correct list on rejection. -/
theorem bounded_high_absolute :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, (n : ℝ) ≤ ρ →
      P ρ (bounded n ρ) ≤ C * exp (-c * n) := by
  obtain ⟨T, a, A, b, ha, hA, hb, hg⟩ := Complexity.FirstBall.tail
  let c := min b (1 / 72)
  have hc : 0 < c := lt_min hb (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => n * exp (-(1 / 72) * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 72) (by norm_num)).comp hn
  refine ⟨A + 3, c, by positivity, hc, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hg, hd.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_ge_atTop (2 / fraction 128)),
    (depth_tendsto.comp depth_tendsto).eventually (eventually_ge_atTop T),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn).eventually
      (eventually_ge_atTop (max 1 (max (16 / a) (T : ℝ))))] with n hn hg hd hk hj hq
  intro ρ hρ
  have hq' := hq.trans (Real.rpow_le_rpow (Nat.cast_nonneg n) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 4))
  obtain ⟨h₁, h₂, h₃⟩ := (show 1 ≤ ρ ^ (1 / 4 : ℝ) ∧ 16 / a ≤ ρ ^ (1 / 4 : ℝ) ∧
    (T : ℝ) ≤ ρ ^ (1 / 4 : ℝ) by simpa only [max_le_iff] using hq')
  have hk' : 2 ≤ budget n 128 := Nat.le_floor (by simpa using (div_le_iff₀ (fraction_pos 128)).mp hk)
  refine (quick_error hn hρ hk' ha h₁ ((div_le_iff₀' ha).mp h₂)
    (le_min (hj.trans (Nat.le_add_left _ _)) (Nat.cast_le.mp (h₃.trans (Nat.le_ceil _)))) hg).trans ?_
  have hcn := mul_le_mul_of_nonneg_right (show c ≤ 1 / 72 from min_le_right _ _) (Nat.cast_nonneg n)
  have h₄ : exp (-b * n) ≤ exp (-c * n) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
  have h₅ : exp (-(n : ℝ) / 40) ≤ exp (-c * n) := Real.exp_le_exp.mpr
    (by linarith only [hcn, Nat.cast_nonneg (α := ℝ) n])
  have h₆ : exp (-ρ / 36) ≤ exp (-(1 / 72) * n) * exp (-c * n) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hρ, hcn]
  linarith only [mul_le_mul_of_nonneg_left h₄ hA.le, h₅,
    mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hd.le (Real.exp_pos (-c * n)).le]

private theorem high_vanish {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, tailStart n ≤ ρ / n → P ρ (bounded n ρ) ≤ ε := by
  obtain ⟨C, c, _, hc, h⟩ := bounded_high_absolute
  have ht : Tendsto (fun n : ℕ => C * exp (-c * n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
  filter_upwards [eventually_gt_atTop 0, h, ht.eventually (gt_mem_nhds hε),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) 1] with n hn h he hd
  intro ρ hr
  exact (h ρ ((one_le_div (by positivity : (0 : ℝ) < n)).mp (hd.trans hr))).trans he.le

/-- The block guarantee requires neither of the two statistical inputs:
relative through the spectral branch and additive uniformly everywhere. -/
theorem block_without_pins {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      (0 ≤ P ρ (bounded n ρ) - P_ML n ρ ∧ P ρ (bounded n ρ) - P_ML n ρ ≤ ε) ∧
      (ρ / n < tailStart n → 0 ≤ P ρ (bounded n ρ) / P_ML n ρ - 1 ∧
        P ρ (bounded n ρ) / P_ML n ρ - 1 ≤ ε) := by
  filter_upwards [eventually_gt_atTop 0, Correction.block_below hε, bounded_band_rate,
    highRate_uniform hε, high_vanish hε] with n hn hb hs hd ht
  intro ρ hρ
  have hp := (g_pos _ _).trans_le (g_le_P_ML hn hρ.le)
  have hl : P_ML n ρ ≤ P ρ (bounded n ρ) :=
    P_ML_le ρ (concrete_implementation.measurable n ρ hρ)
  rcases lt_or_ge (ρ / n) (tailStart n) with hu | hu
  · have he : P ρ (bounded n ρ) ≤ (1 + ε) * P_ML n ρ := by
      rcases lt_or_ge ρ (start n) with hr | hr
      · have h : bounded n ρ = bitFirst n ρ := by funext z; simp [bounded, detector, hr, boundedPlan]
        rw [h]
        exact hb ρ hρ hr
      · have h := (hs ρ hρ (above_start hn hr) hu).2.2.2.2.trans (hd ρ hr)
        rwa [sub_le_iff_le_add, div_le_iff₀ hp, add_comm ε] at h
    have h₁ : P_ML n ρ ≤ 1 := P_le_one _ (measurable_jointML n ρ)
    exact ⟨⟨sub_nonneg.mpr hl, by linarith only [he, mul_le_mul_of_nonneg_left h₁ hε.le]⟩,
      fun _ => ratio_bounds hp hl he⟩
  · exact ⟨⟨sub_nonneg.mpr hl, by linarith only [ht ρ hu, hp]⟩, fun h => (hu.not_gt h).elim⟩

/-- The fixed-SNR AMP hypothesis suffices for both bit guarantees in
`paper/paper.tex` (2), without the moderate-SNR shifted-channel estimate. -/
theorem bit_without_pins (ha : FixedAMP) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      (0 ≤ B ρ (bounded n ρ) - B_bit n ρ ∧ B ρ (bounded n ρ) - B_bit n ρ ≤ ε) ∧
      (ρ / n < tailStart n → 0 ≤ B ρ (bounded n ρ) / B_bit n ρ - 1 ∧
        B ρ (bounded n ρ) / B_bit n ρ - 1 ≤ ε) := by
  filter_upwards [eventually_gt_atTop 0, ha.bits.below ε hε, bounded_band_rate,
    highRate_uniform hε, high_vanish hε] with n hn hb hs hd ht
  intro ρ hρ
  have hp := (g_pos _ _).trans_le (g_le_B_bit hn hρ.le)
  have hm : Measurable (bounded n ρ) := concrete_implementation.measurable n ρ hρ
  have hl := B_bit_le ρ hm
  rcases lt_or_ge (ρ / n) (tailStart n) with hu | hu
  · have he : B ρ (bounded n ρ) ≤ (1 + ε) * B_bit n ρ := by
      rcases lt_or_ge ρ (start n) with hr | hr
      · have h : bounded n ρ = bitFirst n ρ := by funext z; simp [bounded, detector, hr, boundedPlan]
        rw [h]
        exact (hb ρ hρ hr).1
      · have h := (hs ρ hρ (above_start hn hr) hu).2.1.2.2.trans (hd ρ hr)
        rwa [sub_le_iff_le_add, div_le_iff₀ hp, add_comm ε] at h
    have h₁ := hl.trans ((B_le_P hn ρ hm).trans (P_le_one ρ hm))
    exact ⟨⟨sub_nonneg.mpr hl, by linarith only [he, mul_le_mul_of_nonneg_left h₁ hε.le]⟩,
      fun _ => ratio_bounds hp hl he⟩
  · exact ⟨⟨sub_nonneg.mpr hl, by linarith only [ht ρ hu, B_le_P hn ρ hm, hp]⟩,
      fun h => (hu.not_gt h).elim⟩

end MimoAllSNR.BitFirst
