import BDCFormal.DecoderConverse

namespace BDCFormal
open Finset Filter
open scoped Topology

/-- An explicitly quantified finite divergence bound for the concrete channel.
This is a definition of a premise, not an assertion that the premise holds. -/
def DivergenceEnvelope (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (B : ℕ → ℝ) : Prop :=
  ∀ n, ∃ Q : Law (Output n), (∀ y, 0 < Q.mass y) ∧
    ∀ x, (deletionChannel n d hd hd1 x).divergence Q ≤ B n * Real.log 2

theorem BlockCode.converse_of_divergence {n : ℕ} (hn : 0 < n) (code : BlockCode n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (Q : Law (Output n)) (hQ : ∀ y, 0 < Q.mass y) (B : ℝ)
    (hB : ∀ x, (deletionChannel n d hd hd1 x).divergence Q ≤ B * Real.log 2) :
    (1 - code.error d hd hd1) * code.rate ≤ B / n + 1 / n := by
  have hm : (0 : ℝ) < code.messages := Nat.cast_pos.mpr code.messages_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hf := decoder_converse code.messages_pos
    (fun m => deletionChannel n d hd hd1 (code.encode m)) code.decode Q hQ
  change (1 - code.error d hd hd1) * Real.log code.messages ≤ _ at hf
  have hs : (∑ m : Fin code.messages,
      (deletionChannel n d hd hd1 (code.encode m)).divergence Q) / code.messages ≤
      B * Real.log 2 := by
    apply (div_le_iff₀ hm).mpr
    have h := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin code.messages))) => hB (code.encode m)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using h
  have hf' : (1 - code.error d hd hd1) * Real.log code.messages ≤
      B * Real.log 2 + Real.log 2 := by linarith
  have hdiv := (div_le_div_iff_of_pos_right (mul_pos hl hn')).mpr hf'
  convert hdiv using 1
  · dsimp [BlockCode.rate]
    field_simp
  · field_simp

/-- A reliable sequence of actual block codes obeys the limiting finite envelope. -/
theorem achievable_le_of_divergence_envelope
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (B : ℕ → ℝ) (L R : ℝ)
    (hB : DivergenceEnvelope d hd hd1 B)
    (hlim : Tendsto (fun n => B n / n) atTop (nhds L))
    (hR : Achievable d hd hd1 R) : R ≤ L := by
  rcases hR with ⟨_, codes, herr, hrate⟩
  have hleft : Tendsto (fun n => (1 - (codes n).error d hd hd1) * (codes n).rate)
      atTop (nhds R) := by
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub herr).mul hrate
  have hright : Tendsto (fun n => B n / n + 1 / (n : ℝ)) atTop (nhds L) := by
    simpa using hlim.add (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨Q, hQ, hbound⟩ := hB n
  exact (codes n).converse_of_divergence hn d hd hd1 Q hQ (B n) hbound

/-- The operational capacity bridge. The remaining envelope premise must be
proved for the concrete channel before this yields a headline capacity theorem. -/
theorem capacity_le_of_divergence_envelope
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (B : ℕ → ℝ) (L : ℝ)
    (hB : DivergenceEnvelope d hd hd1 B)
    (hlim : Tendsto (fun n => B n / n) atTop (nhds L)) :
    operationalCapacity d hd hd1 ≤ L := by
  apply csSup_le ⟨0, zero_achievable d hd hd1⟩
  intro R hR
  exact achievable_le_of_divergence_envelope d hd hd1 B L R hB hlim hR

end BDCFormal
