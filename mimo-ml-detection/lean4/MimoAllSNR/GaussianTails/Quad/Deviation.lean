import MimoAllSNR.GaussianTails.Quad.Tilt

/-! Polynomial savings from the tilted law. Fourteen powers at scale
`√s` suffice even for the logarithmic loss on the signed pair. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m : ℕ} {a q v : X m} {w B t : ℝ}

def edge : ℝ := 1 / 10 ^ 20

theorem edge_pos : 0 < edge := by unfold edge; positivity

def boost (k : ℕ) := 2 * exp 1 * k.factorial * (4 / edge) ^ k

theorem boost_pos (k : ℕ) : 0 < boost k := by
  have := edge_pos
  have := Nat.factorial_pos k
  unfold boost
  positivity

def rare (a b : X m) (w : ℝ) (q v : X m) :=
  band a b 0 w ∩ {x | edge ≤ |score q v x|}

private theorem exponential (ht : 0 < t) (k : ℕ) :
    2 * exp (1 - edge / (4 * t)) ≤ boost k * t ^ k := by
  have he := edge_pos
  have hk := Nat.factorial_pos k
  let u := edge / (4 * t)
  have hu : 0 < u := by unfold u; positivity
  have hh : (exp u)⁻¹ ≤ (k.factorial : ℝ) / u ^ k := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp u hu.le k)
  rw [exp_sub, ← mul_div_assoc, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * exp 1)).trans_eq ?_
  unfold u boost
  rw [div_pow, div_pow, mul_pow]
  field_simp

private theorem score_scale (q v x : X m) (u : ℝ) :
    score (fun j => u * q j) (fun j => u * v j) x = u * score q v x := by
  simp only [score, mul_sum, mul_add, mul_assoc]

theorem Cap.deviation (hB : Cap a w B) (b : X m) (ht : 0 < t)
    (h : ∑ j, (q j ^ 2 + v j ^ 2) ≤ t ^ 2) (k : ℕ) :
    (normalVec m).real (rare a b w q v) ≤ boost k * t ^ k * B := by
  let u := (4 * t)⁻¹
  have hu : 0 < u := by unfold u; positivity
  let E := fun p : ℝ => band a b 0 w ∩ {x | edge / (4 * t) ≤
    score (fun j => p * q j) (fun j => p * v j) x}
  have hsub : rare a b w q v ⊆ E u ∪ E (-u) := by
    rintro x ⟨hx, hx'⟩
    have hm := mul_le_mul_of_nonneg_left (show edge ≤ |score q v x| from hx') hu.le
    rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, mul_comm _ edge] at hm
    rcases le_abs.mp hm with hh | hh
    · exact Or.inl ⟨hx, by rw [Set.mem_ofPred_eq, score_scale, div_eq_mul_inv]; exact hh⟩
    exact Or.inr ⟨hx, by rw [Set.mem_ofPred_eq, score_scale, neg_mul, div_eq_mul_inv]; exact hh⟩
  have hc (p : ℝ) (hp : p ^ 2 = u ^ 2) :
      (normalVec m).real (E p) ≤ exp (1 - edge / (4 * t)) * B := by
    apply hB.tilt
    simp only [mul_pow, ← mul_add, ← mul_sum, hp]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg u)).trans_eq ?_
    unfold u
    field_simp
    ring
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hc u rfl) (hc (-u) (neg_sq _))).trans ?_))
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exponential ht k) hB.nonneg

end MimoAllSNR.GaussianTails.RowCover.Quad
