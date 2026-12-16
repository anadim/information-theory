import BDCFormal.DivergenceMixture

namespace BDCFormal.Law
open Finset
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem map_const [DecidableEq β] (P : Law α) (b : β) : P.map (fun _ => b) = Law.point b := by
  ext c
  change (∑ a, if b=c then P.mass a else 0) = if c=b then 1 else 0
  by_cases h : b=c
  · subst c; simp [P.total]
  · simp [h, Ne.symm h]

theorem mix_point [DecidableEq α] (a : α) (K : α → Law β) : (Law.point a).mix K = K a := by
  ext b
  simp [mix, point]

theorem mix_expectation (P : Law α) (K : α → Law β) (f : β → ℝ) :
    (∑ b, (P.mix K).mass b*f b) = ∑ a, P.mass a*(∑ b, (K a).mass b*f b) := by
  simp only [mix, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem map_mix [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ) :
    (P.mix K).map f = P.mix (fun a => (K a).map f) := by
  ext c
  simp only [map, mix, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  split <;> simp

theorem mix_map [DecidableEq β] (P : Law α) (f : α → β) (K : β → Law γ) :
    (P.map f).mix K = P.mix (fun a => K (f a)) := by
  ext c
  exact map_expectation P f (fun b => (K b).mass c)

theorem mix_assoc (P : Law α) (K : α → Law β) (L : β → Law γ) :
    (P.mix K).mix L = P.mix (fun a => (K a).mix L) := by
  ext c
  exact mix_expectation P K (fun b => (L b).mass c)

theorem mix_const (P : Law α) (Q : Law β) : P.mix (fun _ => Q) = Q := by
  ext b
  simp [mix, ← sum_mul, P.total]

theorem mix_blend (P Q : Law α) (K : α → Law β)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (P.blend Q d hd hd1).mix K = (P.mix K).blend (Q.mix K) d hd hd1 := by
  ext b
  simp only [mix, blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem blend_mix (P : Law α) (K L : α → Law β)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    P.mix (fun a => (K a).blend (L a) d hd hd1) =
      (P.mix K).blend (P.mix L) d hd hd1 := by
  ext b
  simp only [mix, blend, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro a _ <;> ring

theorem divergence_mix_const_le [DecidableEq β] (P : Law α) (K : α → Law β)
    (Q : Law β) (hQ : ∀ b, 0 < Q.mass b) :
    (P.mix K).divergence Q ≤ ∑ a, P.mass a*(K a).divergence Q := by
  have h := divergence_mix_le P K (fun _ => Q) (fun _ b hb => (ne_of_gt (hQ b) hb).elim)
  rw [mix_const] at h
  exact h

end BDCFormal.Law
