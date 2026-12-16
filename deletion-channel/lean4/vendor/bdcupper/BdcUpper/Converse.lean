import BdcUpper.Kraft

namespace BdcUpper
open BDCFormal Finset

theorem divergence_of_dominates {Y : Type*} [Fintype Y] (P Q : Law Y) (r : ℝ)
    (hr : 0 < r) (h : ∀ y, r*P.mass y ≤ Q.mass y) :
    P.divergence Q ≤ -Real.log r := by
  have ht (y : Y) : P.mass y*(Real.log (P.mass y)-Real.log (Q.mass y)) ≤
      P.mass y*(-Real.log r) := by
    by_cases hz : P.mass y = 0
    · simp [hz]
    · have hp := lt_of_le_of_ne (P.nonneg y) (Ne.symm hz)
      have hl := Real.log_le_log (mul_pos hr hp) (h y)
      rw [Real.log_mul hr.ne' hz] at hl
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  exact (sum_le_sum (s := univ) (fun y _ => ht y)).trans_eq (expect_const _ _)

def AmbientEnvelope (p : Anchor) (θ B : ℝ) : Prop :=
  ∀ n, ∃ Q : Law (Output n), (∀ y, 0 < Q.mass y) ∧ ∀ x : Output n,
    (thinOutput n p.d p.pos.le p.lt_one.le x).divergence Q ≤
    (x.val.length:ℝ)*θ + 2*B + Real.log ((n:ℝ)+1)

/-- Convert a mixed *word cost* into one common output reference.
It would be wrong to replace the `alpha` input-code term by a per-word
mutual information. Instead push the input code through the actual channel. -/
theorem Tables.ambient {I : Type*} (T : Tables I) (p : Anchor) {θ B : ℝ}
    (rows : Rows T p θ) (hb : ∀ a z, |T.v a z| ≤ B) :
    AmbientEnvelope p θ (B + Real.log 2) := by
  intro n
  let F := thinOutput n p.d p.pos.le p.lt_one.le
  let K := wordLaw (inputCost T.k) n
  let Q := wordLaw (outputCost T.obs T.q) n
  let G := (K.mix F).blend Q (1/2) (by norm_num) (by norm_num)
  have hQ (y) : 0 < Q.mass y := wordLaw_pos _ _ y
  have hG (y) : 0 < G.mass y := by
    change 0 < (1/2)*(K.mix F).mass y + (1-1/2)*Q.mass y
    linarith [(K.mix F).nonneg y, hQ y]
  refine ⟨G.blend Q T.alpha T.alpha0 T.alpha1, fun y => ?_, fun x => ?_⟩
  · change 0 < T.alpha*G.mass y + (1-T.alpha)*Q.mass y
    by_cases ha : T.alpha = 0
    · simpa [ha] using hQ y
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne T.alpha0 (Ne.symm ha)) (hG y))
        (mul_nonneg (sub_nonneg.mpr T.alpha1) (hQ y).le)
  · have hkx := wordLaw_pos (inputCost T.k) n x
    have hD := divergence_of_dominates (F x) G (K.mass x/2) (by positivity)
      (fun y => by
        have h : K.mass x*(F x).mass y ≤ (K.mix F).mass y :=
          single_le_sum (s := univ) (fun z _ => mul_nonneg (K.nonneg z) ((F z).nonneg y))
            (mem_univ x)
        change _ ≤ (1/2)*(K.mix F).mass y + (1-1/2)*Q.mass y
        linarith [(hQ y).le])
    have hln : 0 < (n:ℝ)+1 := by positivity
    have hkZ := Real.log_le_log (part_pos (inputCost T.k) n) (input_partition T.k n)
    rw [Real.log_mul (by norm_num) hln.ne'] at hkZ
    have hdk : (F x).divergence G ≤
        inputCost T.k x.val + Real.log ((n:ℝ)+1) + 2*Real.log 2 := by
      rw [Real.log_div hkx.ne' (by norm_num), show Real.log (K.mass x) = _ from
        wordLaw_log (inputCost T.k) n x] at hD
      linarith
    have hrq : (F x).divergence Q ≤ scoreAt p T.obs T.q x.val + Real.log ((n:ℝ)+1) := by
      rw [show (F x).divergence Q = _ from wordLaw_div (outputCost T.obs T.q) n (F x)]
      simp only [F, thinOutput, expect, Law.map_expectation,
        Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
      exact add_le_add le_rfl (Real.log_le_log (part_pos _ _) (output_partition T.obs T.q n))
    have hmix := Law.divergence_blend_le (F x) (F x) G Q T.alpha T.alpha0 T.alpha1
      (fun y hz => ((hG y).ne' hz).elim) (fun y hz => ((hQ y).ne' hz).elim)
    have hs : (F x).blend (F x) T.alpha T.alpha0 T.alpha1 = F x := by
      ext y; change T.alpha*(F x).mass y+(1-T.alpha)*(F x).mass y = _; ring
    rw [hs] at hmix
    have hh := T.word_bound p rows hb x.val
    unfold Tables.mixed at hh
    have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
    change (F x).divergence _ ≤ _
    nlinarith only [hmix, hh, mul_le_mul_of_nonneg_left hdk T.alpha0,
      mul_le_mul_of_nonneg_left hrq (sub_nonneg.mpr T.alpha1),
      mul_le_mul_of_nonneg_right T.alpha1 hlog.le]

theorem transported {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B)
    (d : ℝ) (hd : p.d ≤ d) (hd1 : d < 1) :
    DivergenceEnvelope d (p.pos.le.trans hd) hd1.le
      (potentialEnvelope (((1-d)/p.s)*θ) B) := by
  let t := (d-p.d)/p.s
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) p.spos.le
  have ht1 : t ≤ 1 := (div_le_one p.spos).mpr (by dsimp [Anchor.s]; linarith)
  have htd : combinedDeletion t p.d = d := by
    dsimp [combinedDeletion,t,Anchor.s]; field_simp [p.spos.ne']; ring
  have hsurv : 1-t = (1-d)/p.s := by
    dsimp [t,Anchor.s]; field_simp [p.spos.ne']; ring
  intro n
  obtain ⟨Q,hQ,hx⟩ := h n
  refine ⟨Q,hQ,fun x => ?_⟩
  let P := deletionChannel n t ht ht1 x
  have hw : P.mix (thinOutput n p.d p.pos.le p.lt_one.le) =
      deletionChannel n d (p.pos.le.trans hd) hd1.le x := by
    simpa only [htd] using deletionChannel_thinning n x t p.d ht ht1 p.pos.le p.lt_one.le
  rw [← hw]
  have hm := Law.divergence_mix_const_le P (thinOutput n p.d p.pos.le p.lt_one.le) Q hQ
  have hu := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (hx y) (P.nonneg y)
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, P.total, one_mul] at hu
  have hlen : (∑ y : Output n, P.mass y * (y.val.length:ℝ)) = (1-t)*n :=
    deletionChannel_expected_length n x t ht ht1
  rw [hlen, hsurv] at hu
  rw [potentialEnvelope, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  nlinarith only [hm.trans hu]

end BdcUpper
