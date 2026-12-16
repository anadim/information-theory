import BDCFormal.LogSum

namespace BDCFormal.Law
open Finset
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem blend_divergence_identity (P Q : Law α)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    d * P.divergence (P.blend Q d hd hd1) +
      (1-d) * Q.divergence (P.blend Q d hd hd1) =
    (P.blend Q d hd hd1).entropy - d*P.entropy - (1-d)*Q.entropy := by
  let R := P.blend Q d hd hd1
  change d * P.divergence R + (1-d)*Q.divergence R =
    R.entropy - d*P.entropy - (1-d)*Q.entropy
  have hlog : ∑ a, R.mass a * Real.log (R.mass a) =
      d * (∑ a, P.mass a * Real.log (R.mass a)) +
      (1-d) * (∑ a, Q.mass a * Real.log (R.mass a)) := by
    calc
      _ = ∑ a, (d*P.mass a+(1-d)*Q.mass a)*Real.log (R.mass a) := rfl
      _ = _ := by simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp only [divergence, entropy, mul_sub, sum_sub_distrib, hlog]
  ring

theorem blend_support_left (P Q : Law α)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (a : α)
    (hz : (P.blend Q d hd.le hd1).mass a = 0) : P.mass a = 0 := by
  have hp := P.nonneg a
  have hq := Q.nonneg a
  change d*P.mass a+(1-d)*Q.mass a=0 at hz
  have hnonneg : 0 ≤ (1-d)*Q.mass a := mul_nonneg (by linarith) hq
  nlinarith

theorem blend_support_right (P Q : Law α)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) (a : α)
    (hz : (P.blend Q d hd hd1.le).mass a = 0) : Q.mass a = 0 := by
  have hp := P.nonneg a
  have hq := Q.nonneg a
  change d*P.mass a+(1-d)*Q.mass a=0 at hz
  have hnonneg : 0 ≤ d*P.mass a := mul_nonneg hd hp
  nlinarith

/-- Observation can only decrease the Jensen--Shannon entropy gap. -/
theorem entropy_gap_map_le [DecidableEq β]
    (P Q : Law α) (f : α → β) (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    ((P.map f).blend (Q.map f) d hd.le hd1.le).entropy -
      d*(P.map f).entropy - (1-d)*(Q.map f).entropy ≤
    (P.blend Q d hd.le hd1.le).entropy - d*P.entropy - (1-d)*Q.entropy := by
  have hp := divergence_map_le P (P.blend Q d hd.le hd1.le) f
    (blend_support_left P Q d hd hd1.le)
  have hq := divergence_map_le Q (P.blend Q d hd.le hd1.le) f
    (blend_support_right P Q d hd.le hd1)
  rw [map_blend] at hp hq
  rw [← blend_divergence_identity, ← blend_divergence_identity]
  exact add_le_add (mul_le_mul_of_nonneg_left hp hd.le)
    (mul_le_mul_of_nonneg_left hq (by linarith))

/-- Prepending a random branch increases entropy by at least the entropy gap
visible through an arbitrary finite observation. Both branches preserve the
suffix entropy because their maps are injective. -/
theorem entropy_injective_blend_lower [DecidableEq β] [DecidableEq γ]
    (P : Law α) (f₀ f₁ : α → β) (hf₀ : Function.Injective f₀)
    (hf₁ : Function.Injective f₁) (g : β → γ)
    (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    P.entropy +
      (((P.map (g ∘ f₀)).blend (P.map (g ∘ f₁)) d hd.le hd1.le).entropy -
        d*(P.map (g ∘ f₀)).entropy - (1-d)*(P.map (g ∘ f₁)).entropy) ≤
      ((P.map f₀).blend (P.map f₁) d hd.le hd1.le).entropy := by
  have h := entropy_gap_map_le (P.map f₀) (P.map f₁) g d hd hd1
  rw [map_comp, map_comp, entropy_map_injective P f₀ hf₀,
    entropy_map_injective P f₁ hf₁] at h
  nlinarith

end BDCFormal.Law
