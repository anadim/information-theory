import BDCFormal.ThinningConverse

namespace DeletionCapacity
open BDCFormal Finset

/-- The uniform backward code charges one bit per survivor, plus the
sublinear price of the output length. This also bounds the achievable set
before taking its real supremum. -/
theorem achievable_le_survival {d R : ℝ} {hd : 0 ≤ d} {hd1 : d ≤ 1}
    (h : Achievable d hd hd1 R) : R ≤ 1 - d := by
  let w : Fin 64 → Bool → ℝ := fun _ _ => 1
  have kraft (u) : Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1 := by
    norm_num [w, Real.exp_neg, Real.exp_log]
  have cost (y : List Bool) : backwardCost w y = y.length := by
    induction y with
    | nil => simp [backwardCost]
    | cons b y ih => simp [backwardCost, ih, w, add_comm]
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim := potentialEnvelope_limit ((1 - d) * Real.log 2) 0
  rw [mul_div_cancel_right₀ _ logpos.ne'] at lim
  refine achievable_le_of_divergence_envelope d hd hd1 _ _ _ ?_ lim h
  intro n
  refine ⟨backwardLaw w n, backwardLaw_pos w n, fun x => ?_⟩
  have bound := backward_divergence_bound w kraft n (deletionChannel n d hd hd1 x)
  simp only [cost, deletionChannel_expected_length] at bound
  rw [potentialEnvelope, div_mul_cancel₀ _ logpos.ne']
  linarith [(deletionChannel n d hd hd1 x).entropy_nonneg]

theorem achievable_le_capacity {d R : ℝ} {hd : 0 ≤ d} {hd1 : d ≤ 1}
    (h : Achievable d hd hd1 R) : R ≤ operationalCapacity d hd hd1 :=
  le_csSup (s := {r : ℝ | Achievable d hd hd1 r})
    ⟨1 - d, fun _ hr => achievable_le_survival hr⟩ h

theorem capacity_bounds (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ operationalCapacity d hd hd1 ∧ operationalCapacity d hd hd1 ≤ 1 - d :=
  ⟨achievable_le_capacity (zero_achievable d hd hd1),
    csSup_le ⟨0, zero_achievable d hd hd1⟩ fun _ hr => achievable_le_survival hr⟩

theorem capacity_one : operationalCapacity 1 (by norm_num) le_rfl = 0 := by
  obtain ⟨lo, hi⟩ := capacity_bounds 1 (by norm_num) le_rfl
  exact le_antisymm (by simpa using hi) lo

end DeletionCapacity
