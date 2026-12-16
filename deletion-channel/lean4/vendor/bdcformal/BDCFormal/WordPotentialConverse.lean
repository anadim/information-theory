import BDCFormal.RewardRecursion
import BDCFormal.OperationalConverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BDCFormal
open Finset Filter
open scoped Topology

/-- A finite-word potential telescopes along the actual backward channel recursion. -/
theorem channelScore_le_of_word_potential
    (w : Fin 64 → Bool → ℝ) (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (H : (n : ℕ) → BitWord n → ℝ) (θ B : ℝ)
    (hB : ∀ n x, |H n x| ≤ B)
    (hcert : ∀ n (x : BitWord n) c,
      filterReward w (predictiveLaw n x d hd.le hd1.le) c d hd.le hd1.le +
        H (n+1) (Fin.cons c x) - H n x ≤ θ)
    (n : ℕ) (x : BitWord n) :
    channelScore w n x d hd.le hd1.le ≤ n*θ + 2*B := by
  have hstrong : ∀ n (x : BitWord n),
      channelScore w n x d hd.le hd1.le + H n x ≤ n*θ+B := by
    intro n
    induction n with
    | zero =>
      intro x
      have h0 := channelScore_zero w x d hd.le hd1.le
      have hb := (abs_le.mp (hB 0 x)).2
      simp only [Nat.cast_zero, zero_mul, zero_add]
      linarith
    | succ n ih =>
      intro x
      have hi := ih (Fin.tail x)
      have hs := channelScore_cons w (x 0) (Fin.tail x) d hd hd1
      have hc := hcert n (Fin.tail x) (x 0)
      rw [Fin.cons_self_tail] at hs hc
      push_cast
      linarith
  have hs := hstrong n x
  have hb := (abs_le.mp (hB n x)).1
  linarith

noncomputable def potentialEnvelope (θ B : ℝ) (n : ℕ) : ℝ :=
  (n*θ + 2*B + Real.log (n+1)) / Real.log 2

/-- The test law is explicitly constructed, rather than postulated. -/
theorem divergence_envelope_of_word_potential
    (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1)
    (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (H : (n : ℕ) → BitWord n → ℝ) (θ B : ℝ)
    (hB : ∀ n x, |H n x| ≤ B)
    (hcert : ∀ n (x : BitWord n) c,
      filterReward w (predictiveLaw n x d hd.le hd1.le) c d hd.le hd1.le +
        H (n+1) (Fin.cons c x) - H n x ≤ θ) :
    DivergenceEnvelope d hd.le hd1.le (potentialEnvelope θ B) := by
  intro n
  refine ⟨backwardLaw w n, backwardLaw_pos w n, ?_⟩
  intro x
  have hs := channelScore_le_of_word_potential w d hd hd1 H θ B hB hcert n x
  have hdv := backward_divergence_bound w hk n (deletionChannel n d hd.le hd1.le x)
  rw [potentialEnvelope, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  unfold channelScore at hs
  linarith

theorem potentialEnvelope_limit (θ B : ℝ) :
    Tendsto (fun n : ℕ => potentialEnvelope θ B n / n) atTop (nhds (θ / Real.log 2)) := by
  have hl : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1) / (n : ℝ)) atTop (nhds 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def] using ht
  have hi := (tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0)).const_mul (2*B)
  have ht : Tendsto (fun n : ℕ =>
      (θ + 2*B*(1/(n : ℝ)) + Real.log ((n : ℝ)+1)/(n : ℝ))/Real.log 2)
      atTop (nhds (θ/Real.log 2)) := by
    simpa using ((tendsto_const_nhds.add hi).add hl).div_const (Real.log 2)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  unfold potentialEnvelope
  field_simp

/-- Every rigorously established word-potential inequality bounds the defined
operational capacity. Closing the paper's result still requires the concrete
finite-window certificate, not merely invoking this conditional theorem. -/
theorem capacity_le_of_word_potential
    (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1)
    (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (H : (n : ℕ) → BitWord n → ℝ) (θ B : ℝ)
    (hB : ∀ n x, |H n x| ≤ B)
    (hcert : ∀ n (x : BitWord n) c,
      filterReward w (predictiveLaw n x d hd.le hd1.le) c d hd.le hd1.le +
        H (n+1) (Fin.cons c x) - H n x ≤ θ) :
    operationalCapacity d hd.le hd1.le ≤ θ / Real.log 2 :=
  capacity_le_of_divergence_envelope d hd.le hd1.le (potentialEnvelope θ B)
    (θ / Real.log 2)
    (divergence_envelope_of_word_potential w hk d hd hd1 H θ B hB hcert)
    (potentialEnvelope_limit θ B)

end BDCFormal
