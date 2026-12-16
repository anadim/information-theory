import BdcUpper.Adaptive
import BdcUpper.Exact

namespace BdcUpper
open BDCFormal Filter
open scoped Topology

theorem information_bound {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B)
    {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) (n : ℕ) (P : Law (BitWord n)) :
    deletionInformation n d (p.pos.le.trans hd) hd1.le P ≤
      potentialEnvelope (((1-d)/p.s)*θ) B n := by
  obtain ⟨Q,hQ,hx⟩ := transported h d hd hd1 n
  exact deletion_dual_bound n d _ _ P Q hQ _ hx

theorem code_bound {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B)
    {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) {n : ℕ} (hn : 0 < n) (code : BlockCode n) :
    (1-code.error d (p.pos.le.trans hd) hd1.le)*code.rate ≤
      potentialEnvelope (((1-d)/p.s)*θ) B n / n + 1 / n := by
  obtain ⟨Q,hQ,hx⟩ := transported h d hd hd1 n
  exact code.converse_of_divergence hn d _ _ Q hQ _ hx

theorem capacity_bound {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B)
    {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) :
    operationalCapacity d (p.pos.le.trans hd) hd1.le ≤ ((1-d)/p.s)*θ/Real.log 2 :=
  capacity_le_of_divergence_envelope _ _ _ _ _ (transported h d hd hd1)
    (potentialEnvelope_limit _ _)

theorem eventually_rate_bound {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B)
    {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) (n : ℕ → ℕ) (codes : (j : ℕ) → BlockCode (n j))
    (hn : Tendsto n atTop atTop)
    (he : Tendsto (fun j => (codes j).error d (p.pos.le.trans hd) hd1.le) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (codes j).rate < ((1-d)/p.s)*θ/Real.log 2 + ε := by
  let t := ((1-d)/p.s)*θ
  let F (j : ℕ) := potentialEnvelope t B (n j)/(n j) + 1/(n j : ℝ)
  let D (j : ℕ) := 1 - (codes j).error d (p.pos.le.trans hd) hd1.le
  have hf : Tendsto F atTop (nhds (t/Real.log 2)) := by
    simpa [F] using ((potentialEnvelope_limit t B).comp hn).add
      (tendsto_one_div_atTop_nhds_zero_nat.comp hn)
  have hdr : Tendsto D atTop (nhds 1) := by
    simpa [D] using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hquot : Tendsto (fun j => F j / D j) atTop (nhds (t/Real.log 2)) := by
    simpa [Pi.div_def] using hf.div hdr (by norm_num : (1:ℝ) ≠ 0)
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℕ)),
    hdr.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1)),
    hquot.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with j hj hpos hjq
  exact ((le_div_iff₀ hpos).mpr (by
    simpa [F,D,t,mul_comm] using code_bound h hd hd1 hj (codes j))).trans_lt hjq

theorem normalized_bound {p : Anchor} {θ B beta : ℝ} (h : AmbientEnvelope p θ B)
    (hθ : θ ≤ p.s*beta*Real.log 2) {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) :
    operationalCapacity d (p.pos.le.trans hd) hd1.le ≤ (1-d)*beta := by
  have hln := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply (capacity_bound h hd hd1).trans
  apply (div_le_iff₀ hln).mpr
  have hs := mul_le_mul_of_nonneg_left hθ (div_nonneg (by linarith : 0 ≤ 1-d) p.spos.le)
  calc
    _ ≤ _ := hs
    _ = _ := by field_simp [p.spos.ne']

/-- The only premises about the optimizer are decidable rational predicates.
The same `D` supplies the exact real anchor, all codes, transitions, bounds
and potentials. `beta` is bits/survivor; `theta` is nats/input. -/
theorem capacity_of_accept {I : Type*} [Fintype I] (D : Data I) (pass : D.accept)
    (beta : ℚ) (hb : 0 ≤ beta) (ht : D.theta ≤ D.s.prob*beta*logTwoLower)
    {d : ℝ} (hd : (D.d.prob:ℝ) ≤ d) (hd1 : d < 1) :
    operationalCapacity d ((D.anchor (D.checked pass.1)).pos.le.trans hd) hd1.le ≤
      (1-d)*(beta:ℝ) := by
  let h := D.checked pass.1
  let p := D.anchor h
  have hrow : Rows (D.tables h) p (D.theta:ℝ) :=
    fun a c z => (D.row_sound h a c z).trans (by exact_mod_cast pass.2 a c z)
  have hv (a z) : |(D.tables h).v a z| ≤ (D.radius:ℝ) := by
    change |(D.v a z:ℝ)| ≤ _
    exact_mod_cast h.v a z
  apply normalized_bound ((D.tables h).ambient p hrow hv) _ hd hd1
  rw [show p.s = _ from D.s_eq h]
  have hh : (D.theta:ℝ) ≤ (D.s.prob:ℝ)*(beta:ℝ)*(logTwoLower:ℝ) := by exact_mod_cast ht
  exact hh.trans (mul_le_mul_of_nonneg_left log_two_enclosure.1
    (mul_nonneg (by exact_mod_cast h.hs.1.le) (by exact_mod_cast hb)))

end BdcUpper
