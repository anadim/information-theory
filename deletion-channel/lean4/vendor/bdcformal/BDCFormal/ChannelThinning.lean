import BDCFormal.ThinOutput
import BDCFormal.RewardRecursion

namespace BDCFormal
open Finset

def combinedDeletion (d₁ d₀ : ℝ) : ℝ := d₁ + (1-d₁)*d₀

theorem combinedDeletion_nonneg {d₁ d₀ : ℝ}
    (h₁ : 0 ≤ d₁) (h₁' : d₁ ≤ 1) (h₀ : 0 ≤ d₀) :
    0 ≤ combinedDeletion d₁ d₀ := by
  unfold combinedDeletion
  positivity

theorem combinedDeletion_le_one {d₁ d₀ : ℝ}
    (h₁' : d₁ ≤ 1) (h₀' : d₀ ≤ 1) : combinedDeletion d₁ d₀ ≤ 1 := by
  unfold combinedDeletion
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₀')]

theorem Law.blend_nested {α : Type*} [Fintype α] (P Q : Law α)
    (d₁ d₀ : ℝ) (h₁ : 0 ≤ d₁) (h₁' : d₁ ≤ 1) (h₀ : 0 ≤ d₀) (h₀' : d₀ ≤ 1) :
    P.blend (P.blend Q d₀ h₀ h₀') d₁ h₁ h₁' =
      P.blend Q (combinedDeletion d₁ d₀)
        (combinedDeletion_nonneg h₁ h₁' h₀) (combinedDeletion_le_one h₁' h₀') := by
  ext a
  simp only [Law.blend, combinedDeletion]
  ring

/-- Composition identity for the original mask-defined deletion channel. -/
theorem deletionChannel_thinning (n : ℕ) (x : BitWord n)
    (d₁ d₀ : ℝ) (h₁ : 0 ≤ d₁) (h₁' : d₁ ≤ 1) (h₀ : 0 ≤ d₀) (h₀' : d₀ ≤ 1) :
    (deletionChannel n d₁ h₁ h₁' x).mix (thinOutput n d₀ h₀ h₀') =
      deletionChannel n (combinedDeletion d₁ d₀)
        (combinedDeletion_nonneg h₁ h₁' h₀) (combinedDeletion_le_one h₁' h₀') x := by
  induction n with
  | zero => rw [deletionChannel_zero, Law.mix_point, thinOutput_empty, deletionChannel_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail x, deletionChannel_cons, Law.mix_blend]
    simp only [Law.mix_map, thinOutput_embed, thinOutput_prepend, Law.blend_mix,
      ← Law.map_mix]
    rw [ih, Law.blend_nested, deletionChannel_cons]

/-- The first moment of output length, proved without assuming a binomial law. -/
theorem deletionChannel_expected_length (n : ℕ) (x : BitWord n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∑ y : Output n, (deletionChannel n d hd hd1 x).mass y * (y.val.length : ℝ)) =
      (1-d)*n := by
  induction n with
  | zero =>
    have hy (y : Output 0) : y.val.length = 0 := Nat.eq_zero_of_le_zero y.property
    simp [hy]
  | succ n ih =>
    rw [← Fin.cons_self_tail x, deletionChannel_cons, Law.blend_expectation,
      Law.map_expectation, Law.map_expectation]
    simp only [Output.embed, Output.prepend, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, sum_add_distrib]
    rw [ih, (deletionChannel n d hd hd1 (Fin.tail x)).total]
    ring

end BDCFormal
