import BDCFormal.BackwardCode
import BDCFormal.FilterTangent

namespace BDCFormal
open Finset

noncomputable def predictiveLaw (n : ℕ) (x : BitWord n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Law (Fin 64) :=
  (deletionChannel n d hd hd1 x).map (fun y => outputContext y.val)

theorem predictiveLaw_cons {n : ℕ} (c : Bool) (x : BitWord n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    predictiveLaw (n+1) (Fin.cons c x) d hd hd1 =
      contextFilter (predictiveLaw n x d hd hd1) c d hd hd1 := by
  simp only [predictiveLaw, deletionChannel_cons, Law.map_blend, Law.map_comp,
    contextFilter, Output.embed, Output.prepend, Function.comp_def, outputContext]

theorem Law.blend_expectation {α : Type*} [Fintype α] (P Q : Law α)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (f : α → ℝ) :
    ∑ a, (P.blend Q d hd hd1).mass a * f a =
      d*(∑ a, P.mass a*f a) + (1-d)*(∑ a, Q.mass a*f a) := by
  simp only [Law.blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem deletion_cost_cons (w : Fin 64 → Bool → ℝ) {n : ℕ}
    (c : Bool) (x : BitWord n) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∑ y, (deletionChannel (n+1) d hd hd1 (Fin.cons c x)).mass y * backwardCost w y.val) =
      (∑ y, (deletionChannel n d hd hd1 x).mass y * backwardCost w y.val) +
      (1-d)*(∑ i, (predictiveLaw n x d hd hd1).mass i * w i c) := by
  rw [deletionChannel_cons, Law.blend_expectation,
    Law.map_expectation, Law.map_expectation]
  simp only [Output.embed, Output.prepend, backwardCost, predictiveLaw]
  rw [Law.map_expectation]
  simp only [mul_add, sum_add_distrib]
  ring

theorem deletion_entropy_cons {n : ℕ} (c : Bool) (x : BitWord n)
    (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    (deletionChannel n d hd.le hd1.le x).entropy +
      (contextFilter (predictiveLaw n x d hd.le hd1.le) c d hd.le hd1.le).entropy -
      d*(predictiveLaw n x d hd.le hd1.le).entropy -
      (1-d)*((predictiveLaw n x d hd.le hd1.le).map (shift c)).entropy ≤
      (deletionChannel (n+1) d hd.le hd1.le (Fin.cons c x)).entropy := by
  rw [deletionChannel_cons]
  have h := Law.entropy_injective_blend_lower (deletionChannel n d hd.le hd1.le x)
    Output.embed (Output.prepend c) (Output.embed_injective n) (Output.prepend_injective n c)
    (fun y => outputContext y.val) d hd hd1
  simp only [Function.comp_def, Output.embed, Output.prepend, outputContext] at h
  simpa only [predictiveLaw, contextFilter, Law.map_comp, Function.comp_def,
    add_sub_assoc] using h

noncomputable def channelScore (w : Fin 64 → Bool → ℝ) (n : ℕ) (x : BitWord n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  Real.log 2 * (∑ y, (deletionChannel n d hd hd1 x).mass y * backwardCost w y.val) -
    (deletionChannel n d hd hd1 x).entropy

theorem channelScore_zero (w : Fin 64 → Bool → ℝ) (x : BitWord 0)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : channelScore w 0 x d hd hd1 ≤ 0 := by
  have hy (y : Output 0) : y.val = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.property)
  simp only [channelScore, hy, backwardCost, mul_zero, sum_const_zero, zero_sub]
  exact neg_nonpos.mpr (Law.entropy_nonneg _)

/-- Every concrete input extension incurs at most the corresponding filter reward. -/
theorem channelScore_cons (w : Fin 64 → Bool → ℝ) {n : ℕ}
    (c : Bool) (x : BitWord n) (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    channelScore w (n+1) (Fin.cons c x) d hd.le hd1.le ≤
      channelScore w n x d hd.le hd1.le +
        filterReward w (predictiveLaw n x d hd.le hd1.le) c d hd.le hd1.le := by
  have h := deletion_entropy_cons c x d hd hd1
  simp only [channelScore, deletion_cost_cons, filterReward]
  nlinarith

end BDCFormal
