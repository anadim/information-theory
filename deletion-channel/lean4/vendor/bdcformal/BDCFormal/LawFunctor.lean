import BDCFormal.Filter

namespace BDCFormal.Law
open Finset
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] theorem ext_mass (P Q : Law α) (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  have hf := funext h
  cases P
  cases Q
  simp only at hf
  cases hf
  rfl

theorem map_comp [DecidableEq β] [DecidableEq γ]
    (P : Law α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  ext c
  calc
    _ = ∑ b, (P.map f).mass b * (if g b = c then 1 else 0) := by
      simp [map, mul_ite]
    _ = ∑ a, P.mass a * (if g (f a) = c then 1 else 0) :=
      map_expectation P f _
    _ = _ := by simp [map, mul_ite]

theorem map_id [DecidableEq α] (P : Law α) : P.map id = P := by
  ext a
  simp [map]

theorem map_mass_injective [DecidableEq β]
    (P : Law α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (P.map f).mass (f a) = P.mass a := by
  classical
  simp [map, hf.eq_iff]

theorem entropy_map_injective [DecidableEq β]
    (P : Law α) (f : α → β) (hf : Function.Injective f) :
    (P.map f).entropy = P.entropy := by
  unfold entropy
  rw [map_expectation P f (fun b => Real.log ((P.map f).mass b))]
  simp only [map_mass_injective P f hf]

theorem map_blend [DecidableEq β]
    (P Q : Law α) (f : α → β) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (P.blend Q d hd hd1).map f = (P.map f).blend (Q.map f) d hd hd1 := by
  ext b
  change (∑ a, if f a = b then d*P.mass a + (1-d)*Q.mass a else 0) =
    d*(∑ a, if f a = b then P.mass a else 0) +
    (1-d)*(∑ a, if f a = b then Q.mass a else 0)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp [h]

end BDCFormal.Law
