import BDCFormal.ChannelThinning
import BDCFormal.WordPotentialConverse

namespace BDCFormal
open Finset

/-- Embedding a variable-length channel in a larger output alphabet preserves
its entropy and its unnormalized backward-code score. -/
theorem thinOutput_divergence_bound (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1)
    (n : ℕ) (y : Output n) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (thinOutput n d hd hd1 y).divergence (backwardLaw w n) ≤
      Real.log (n+1) + channelScore w y.val.length (listWord y.val) d hd hd1 := by
  have h := backward_divergence_bound w hk n (thinOutput n d hd hd1 y)
  unfold thinOutput at h
  rw [Law.entropy_map_injective _ _ (Output.weaken_injective y.property),
    Law.map_expectation] at h
  simpa only [thinOutput, channelScore, Output.weaken, add_sub_assoc] using h

/-- A linear bound for the endpoint's backward-code score extends through an
independent deletion stage with only the original logarithmic normalization. -/
theorem thinned_divergence_envelope
    (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1)
    (d₁ d₀ : ℝ) (h₁ : 0 ≤ d₁) (h₁' : d₁ ≤ 1) (h₀ : 0 ≤ d₀) (h₀' : d₀ ≤ 1)
    (θ B : ℝ)
    (hs : ∀ k (z : BitWord k), channelScore w k z d₀ h₀ h₀' ≤ k*θ+2*B) :
    DivergenceEnvelope (combinedDeletion d₁ d₀)
      (combinedDeletion_nonneg h₁ h₁' h₀) (combinedDeletion_le_one h₁' h₀')
      (potentialEnvelope ((1-d₁)*θ) B) := by
  intro n
  refine ⟨backwardLaw w n, backwardLaw_pos w n, ?_⟩
  intro x
  rw [← deletionChannel_thinning n x d₁ d₀ h₁ h₁' h₀ h₀']
  have hc := Law.divergence_mix_const_le (deletionChannel n d₁ h₁ h₁' x)
    (thinOutput n d₀ h₀ h₀') (backwardLaw w n) (backwardLaw_pos w n)
  have hb : (∑ y : Output n, (deletionChannel n d₁ h₁ h₁' x).mass y *
      (thinOutput n d₀ h₀ h₀' y).divergence (backwardLaw w n)) ≤
      Real.log (n+1) + ((1-d₁)*n)*θ + 2*B := by
    calc
      _ ≤ ∑ y : Output n, (deletionChannel n d₁ h₁ h₁' x).mass y *
          (Real.log (n+1) + (y.val.length : ℝ)*θ + 2*B) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ ((deletionChannel n d₁ h₁ h₁' x).nonneg y)
        exact (thinOutput_divergence_bound w hk n y d₀ h₀ h₀').trans
          (by linarith [hs y.val.length (listWord y.val)])
      _ = _ := by
        simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
        rw [(deletionChannel n d₁ h₁ h₁' x).total,
          deletionChannel_expected_length n x d₁ h₁ h₁']
        ring
  unfold potentialEnvelope
  rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  nlinarith [hc.trans hb]

theorem capacity_le_of_thinned_score
    (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1)
    (d₁ d₀ : ℝ) (h₁ : 0 ≤ d₁) (h₁' : d₁ ≤ 1) (h₀ : 0 ≤ d₀) (h₀' : d₀ ≤ 1)
    (θ B : ℝ)
    (hs : ∀ k (z : BitWord k), channelScore w k z d₀ h₀ h₀' ≤ k*θ+2*B) :
    operationalCapacity (combinedDeletion d₁ d₀)
      (combinedDeletion_nonneg h₁ h₁' h₀) (combinedDeletion_le_one h₁' h₀') ≤
      ((1-d₁)*θ)/Real.log 2 :=
  capacity_le_of_divergence_envelope _ _ _ _ _
    (thinned_divergence_envelope w hk d₁ d₀ h₁ h₁' h₀ h₀' θ B hs)
    (potentialEnvelope_limit _ _)

end BDCFormal
