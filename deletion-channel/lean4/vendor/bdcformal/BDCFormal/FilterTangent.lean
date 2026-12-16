import BDCFormal.DivergenceMixture
import BDCFormal.DeletionRecursion

namespace BDCFormal
open Finset

namespace Law
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem divergence_blend_le (P₀ P₁ Q₀ Q₁ : Law α)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h₀ : ∀ a, Q₀.mass a = 0 → P₀.mass a = 0)
    (h₁ : ∀ a, Q₁.mass a = 0 → P₁.mass a = 0) :
    (P₀.blend P₁ d hd hd1).divergence (Q₀.blend Q₁ d hd hd1) ≤
      d*P₀.divergence Q₀ + (1-d)*P₁.divergence Q₁ := by
  have hm (A B : Law α) :
      (survivalBitLaw d hd hd1).mix (fun b => if b then B else A) =
        A.blend B d hd hd1 := by
    ext a
    simp [mix, survivalBitLaw, blend, add_comm]
  have h := divergence_mix_le (survivalBitLaw d hd hd1)
    (fun b => if b then P₁ else P₀) (fun b => if b then Q₁ else Q₀)
    (fun b a => by cases b; exact h₀ a; exact h₁ a)
  rw [hm, hm] at h
  simpa [survivalBitLaw, add_comm] using h

theorem map_support_of_positive (P Q : Law α) (f : α → α)
    (hQ : ∀ a, 0 < Q.mass a) (b : α) :
    (Q.map f).mass b = 0 → (P.map f).mass b = 0 := by
  intro hz
  have hf : ∀ a, f a ≠ b := by
    intro a ha
    have h := Q.map_mass_ge f a
    rw [ha, hz] at h
    exact (not_le_of_gt (hQ a)) h
  simp [map, hf]

end Law

/-- Local reward in nats. Dividing by log 2 gives the paper's bit-valued reward. -/
noncomputable def filterReward (w : Fin 64 → Bool → ℝ) (μ : Law (Fin 64))
    (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  (1-d)*Real.log 2*(∑ i, μ.mass i*w i c) -
    ((contextFilter μ c d hd hd1).entropy -
      d*μ.entropy - (1-d)*(μ.map (shift c)).entropy)

/-- An affine majorant written using cross entropies, with no differentiation. -/
noncomputable def filterTangent (w : Fin 64 → Bool → ℝ) (q μ : Law (Fin 64))
    (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  (1-d)*Real.log 2*(∑ i, μ.mass i*w i c) -
    (contextFilter μ c d hd hd1).crossEntropy (contextFilter q c d hd hd1) +
    d*μ.crossEntropy q + (1-d)*(μ.map (shift c)).crossEntropy (q.map (shift c))

theorem filter_tangent_slack (w : Fin 64 → Bool → ℝ) (q μ : Law (Fin 64))
    (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    filterTangent w q μ c d hd hd1 - filterReward w μ c d hd hd1 =
      d*μ.divergence q + (1-d)*(μ.map (shift c)).divergence (q.map (shift c)) -
        (contextFilter μ c d hd hd1).divergence (contextFilter q c d hd hd1) := by
  simp only [filterTangent, filterReward, Law.divergence_eq]
  ring

/-- The global tangent inequality includes all boundary laws μ. -/
theorem filter_reward_le_tangent (w : Fin 64 → Bool → ℝ) (q μ : Law (Fin 64))
    (hq : ∀ i, 0 < q.mass i) (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    filterReward w μ c d hd hd1 ≤ filterTangent w q μ c d hd hd1 := by
  have h := Law.divergence_blend_le μ (μ.map (shift c)) q (q.map (shift c))
    d hd hd1 (fun i hz => (ne_of_gt (hq i) hz).elim)
    (Law.map_support_of_positive μ q (shift c) hq)
  change (contextFilter μ c d hd hd1).divergence (contextFilter q c d hd hd1) ≤ _ at h
  have hs := filter_tangent_slack w q μ c d hd hd1
  linarith

noncomputable def tangentCoefficient (w : Fin 64 → Bool → ℝ) (q : Law (Fin 64))
    (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (i : Fin 64) : ℝ :=
  (1-d)*Real.log 2*w i c +
    d*Real.log ((contextFilter q c d hd hd1).mass i) +
    (1-d)*Real.log ((contextFilter q c d hd hd1).mass (shift c i)) -
    d*Real.log (q.mass i) - (1-d)*Real.log ((q.map (shift c)).mass (shift c i))

/-- The majorant is exactly a linear functional of the predictive law. -/
theorem filter_tangent_linear (w : Fin 64 → Bool → ℝ) (q μ : Law (Fin 64))
    (c : Bool) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    filterTangent w q μ c d hd hd1 =
      ∑ i, μ.mass i * tangentCoefficient w q c d hd hd1 i := by
  unfold filterTangent Law.crossEntropy
  rw [filter_adjoint, Law.map_expectation]
  simp only [tangentCoefficient, mul_neg, sub_eq_add_neg, neg_neg, mul_sum,
    ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end BDCFormal
