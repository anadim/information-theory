import BdcUpper.HalfWindow

namespace BdcUpper
open BDCFormal Finset

/-- Thinning with a first deletion probability of exactly one leaves expected
length zero. This supplies the closed endpoint without assuming continuity
of operational capacity. -/
theorem capacity_one_of_envelope {p : Anchor} {θ B : ℝ} (h : AmbientEnvelope p θ B) :
    operationalCapacity 1 (by norm_num) le_rfl ≤ 0 := by
  apply capacity_le_of_divergence_envelope _ _ _ (potentialEnvelope 0 B) _
  · intro n
    obtain ⟨Q,hQ,hx⟩ := h n
    refine ⟨Q,hQ,fun x => ?_⟩
    let F := thinOutput n p.d p.pos.le p.lt_one.le
    let P := deletionChannel n 1 (by norm_num) le_rfl x
    have he : P.mix F = deletionChannel n 1 (by norm_num) le_rfl x := by
      simpa only [combinedDeletion, sub_self, zero_mul, add_zero] using
        deletionChannel_thinning n x 1 p.d (by norm_num) le_rfl p.pos.le p.lt_one.le
    rw [← he]
    have hm := Law.divergence_mix_const_le P F Q hQ
    have hu := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (hx y) (P.nonneg y)
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, P.total, one_mul] at hu
    have hlen : (∑ y : Output n, P.mass y * (y.val.length:ℝ)) = 0 := by
      simpa only [sub_self, zero_mul] using deletionChannel_expected_length n x 1 (by norm_num) le_rfl
    rw [hlen] at hu
    rw [potentialEnvelope, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    simpa only [zero_mul, mul_zero, zero_add] using hm.trans hu
  · simpa only [zero_div] using potentialEnvelope_limit 0 B

theorem capacity_one_le_zero : operationalCapacity 1 (by norm_num) le_rfl ≤ 0 := by
  let D := HalfWindow.data
  exact capacity_one_of_envelope (D.model.ambient D.grid.anchor
    (D.rows_of_ticks HalfWindow.accepted) (B := 0)
    (fun _ _ => by simp [D, WindowData.model, HalfWindow.data]))

/-- Extend any endpoint-to-tail upper bound through `d=1`. -/
theorem including_one {p β : ℝ} (hp : 0 ≤ p)
    (bound : ∀ d (hd : p ≤ d) (hd1 : d < 1),
      operationalCapacity d (hp.trans hd) hd1.le ≤ (1-d)*β)
    (d : ℝ) (hd : p ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (hp.trans hd) hd1 ≤ (1-d)*β := by
  rcases lt_or_eq_of_le hd1 with hlt | rfl
  · exact bound d hd hlt
  · simpa only [sub_self, zero_mul] using capacity_one_le_zero

end BdcUpper
