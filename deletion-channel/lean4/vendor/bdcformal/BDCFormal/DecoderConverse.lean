import BDCFormal.Operational
import BDCFormal.FiniteEntropy

/-! A finite decoder converse for the concrete operational target. All entropies
in the generic inequality are in nats; no channel or certificate premise is hidden. -/
namespace BDCFormal
open Finset

noncomputable def uniformMessages (M : ℕ) (hM : 0 < M) : Law (Fin M) where
  mass _ := 1 / M
  nonneg _ := by positivity
  total := by simp [ne_of_gt (Nat.cast_pos.mpr hM : (0 : ℝ) < M)]

theorem uniformMessages_entropy (M : ℕ) (hM : 0 < M) :
    (uniformMessages M hM).entropy = Real.log M := by
  have hm : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM)
  simp [Law.entropy, uniformMessages, Real.log_inv, hm]

noncomputable def softDecoder {M : ℕ} (hM : 0 < M) (chosen : Fin M) : Law (Fin M) where
  mass m := (if chosen = m then (1 : ℝ) / 2 else 0) + 1 / (2 * M)
  nonneg m := by split <;> positivity
  total := by
    have hm : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM)
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem softDecoder_pos {M : ℕ} (hM : 0 < M) (chosen m : Fin M) :
    0 < (softDecoder hM chosen).mass m := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  dsimp [softDecoder]
  split <;> positivity

theorem softDecoder_cost {M : ℕ} (hM : 0 < M) (chosen m : Fin M) :
    -Real.log ((softDecoder hM chosen).mass m) ≤
      Real.log 2 + (if chosen = m then 0 else Real.log M) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases h : chosen = m
  · simp only [softDecoder, h, ite_true, add_zero]
    have hhalf : (0 : ℝ) < 1/2 := by norm_num
    have hle : (1 : ℝ)/2 ≤ 1/2 + 1/(2*M) := le_add_of_nonneg_right (by positivity)
    have hl := Real.log_le_log hhalf hle
    rw [Real.log_div (by norm_num) (by norm_num)] at hl
    simp only [Real.log_one, zero_sub] at hl
    linarith
  · simp only [softDecoder, h, ite_false, zero_add]
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hm)]
    ring_nf
    exact le_rfl

noncomputable def decoderComparison {M : ℕ} {Y : Type*} [Fintype Y]
    (hM : 0 < M) (Q : Law Y) (decode : Y → Fin M) : Law (Fin M × Y) where
  mass my := Q.mass my.2 * (softDecoder hM (decode my.2)).mass my.1
  nonneg my := mul_nonneg (Q.nonneg _) ((softDecoder hM _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum, Law.total, mul_one, Q.total]

noncomputable def decoderError {M : ℕ} {Y : Type*} [Fintype Y]
    (K : Fin M → Law Y) (decode : Y → Fin M) : ℝ :=
  (∑ m, ∑ y, if decode y = m then 0 else (K m).mass y) / M

theorem decoder_converse {M : ℕ} {Y : Type*} [Fintype Y]
    (hM : 0 < M) (K : Fin M → Law Y) (decode : Y → Fin M)
    (Q : Law Y) (hQ : ∀ y, 0 < Q.mass y) :
    (1 - decoderError K decode) * Real.log M ≤
      (∑ m, (K m).divergence Q) / M + Real.log 2 := by
  let P := (uniformMessages M hM).joint K
  let T := decoderComparison hM Q decode
  have ht : ∀ my, 0 < T.mass my := fun my =>
    mul_pos (hQ my.2) (softDecoder_pos hM _ _)
  have hg := Law.entropy_le_crossEntropy P T ht
  have he : P.entropy = Real.log M + (∑ m, (K m).entropy) / M := by
    dsimp [P]
    rw [Law.entropy_joint, uniformMessages_entropy]
    simp only [uniformMessages, one_div, ← mul_sum]
    ring
  have hc : P.crossEntropy T = (∑ m, (K m).crossEntropy Q) / M +
      ∑ m, ∑ y, (1 / (M : ℝ) * (K m).mass y) *
        (-Real.log ((softDecoder hM (decode y)).mass m)) := by
    simp only [Law.crossEntropy, P, T, Law.joint, uniformMessages, decoderComparison,
      Fintype.sum_prod_type, Real.log_mul (ne_of_gt (hQ _))
        (ne_of_gt (softDecoder_pos hM _ _)), mul_add, sum_add_distrib,
      neg_add_rev, mul_neg, sum_neg_distrib, mul_assoc, ← mul_sum]
    ring
  have hs : (∑ m, ∑ y, (1 / (M : ℝ) * (K m).mass y) *
        (-Real.log ((softDecoder hM (decode y)).mass m))) ≤
      Real.log 2 + decoderError K decode * Real.log M := by
    calc
      _ ≤ ∑ m, ∑ y, (1 / (M : ℝ) * (K m).mass y) *
          (Real.log 2 + (if decode y = m then 0 else Real.log M)) := by
        apply sum_le_sum; intro m _
        apply sum_le_sum; intro y _
        exact mul_le_mul_of_nonneg_left (softDecoder_cost hM _ _)
          (mul_nonneg (by positivity) ((K m).nonneg y))
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        have hmass : ∑ m, ∑ y, (1 / (M : ℝ) * (K m).mass y) = 1 := by
          simpa only [P, Law.joint, uniformMessages, Fintype.sum_prod_type] using P.total
        have herror : ∑ m, ∑ y, (1 / (M : ℝ) * (K m).mass y) *
            (if decode y = m then 0 else Real.log M) =
              decoderError K decode * Real.log M := by
          have hi (m : Fin M) (y : Y) :
              (1 / (M : ℝ) * (K m).mass y) * (if decode y = m then 0 else Real.log M) =
              (1 / (M : ℝ) * (if decode y = m then 0 else (K m).mass y)) * Real.log M := by
            split <;> simp_all
          simp_rw [hi, ← sum_mul, ← mul_sum]
          unfold decoderError
          ring
        rw [herror]
        simp_rw [← sum_mul]
        rw [hmass, one_mul]
  have hd : (∑ m, (K m).divergence Q) / M =
      (∑ m, (K m).crossEntropy Q) / M - (∑ m, (K m).entropy) / M := by
    simp only [Law.divergence_eq, sum_sub_distrib, sub_div]
  rw [he, hc] at hg
  rw [hd]
  nlinarith

end BDCFormal
