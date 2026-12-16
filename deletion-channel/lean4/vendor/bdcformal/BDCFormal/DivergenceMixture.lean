import BDCFormal.EntropyDataProcessing

namespace BDCFormal.Law
open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

/-- The divergence chain rule when both joint laws have the same first marginal.
Only absolute continuity of the conditional laws is needed; zero masses are
handled explicitly. -/
theorem divergence_joint_same_prior (P : Law α) (K L : α → Law β)
    (hs : ∀ a b, (L a).mass b = 0 → (K a).mass b = 0) :
    (P.joint K).divergence (P.joint L) =
      ∑ a, P.mass a * (K a).divergence (L a) := by
  simp only [divergence, joint, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hp : P.mass a = 0
  · simp [hp]
  by_cases hk : (K a).mass b = 0
  · simp [hk]
  have hl : (L a).mass b ≠ 0 := fun h => hk (hs a b h)
  rw [Real.log_mul hp hk, Real.log_mul hp hl]
  ring

theorem map_joint_snd [DecidableEq β] (P : Law α) (K : α → Law β) :
    (P.joint K).map Prod.snd = P.mix K := by
  ext b
  simp [map, joint, mix, Fintype.sum_prod_type]

/-- Convexity of divergence follows by discarding the mixture label. -/
theorem divergence_mix_le [DecidableEq β] (P : Law α) (K L : α → Law β)
    (hs : ∀ a b, (L a).mass b = 0 → (K a).mass b = 0) :
    (P.mix K).divergence (P.mix L) ≤
      ∑ a, P.mass a * (K a).divergence (L a) := by
  have hj : ∀ ab, (P.joint L).mass ab = 0 → (P.joint K).mass ab = 0 := by
    intro ab h
    change P.mass ab.1 * (L ab.1).mass ab.2 = 0 at h
    change P.mass ab.1 * (K ab.1).mass ab.2 = 0
    rcases mul_eq_zero.mp h with h | h
    · simp [h]
    · simp [hs ab.1 ab.2 h]
  have h := divergence_map_le (P.joint K) (P.joint L) Prod.snd hj
  rw [map_joint_snd, map_joint_snd, divergence_joint_same_prior P K L hs] at h
  exact h

end BDCFormal.Law
