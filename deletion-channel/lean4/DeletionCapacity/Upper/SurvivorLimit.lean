import BdcUpper.W3LimitBase
import DeletionCapacity.Structural.StationaryInformation
import DeletionCapacity.Structural.ThresholdCoding
import Mathlib.Topology.Order.Monotone

/-! Reveal a preliminary deletion mask only for the converse. Its law is
independent of the input, so conditioning on it costs no routing entropy. -/

namespace DeletionCapacity.Upper.Bounds
open BDCFormal BdcUpper Structural Structural.Information Finset Filter Topology

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

private theorem channel_mix [DecidableEq γ] (P : Law α) (R : Law β) (K : β → α → Law γ) :
    mutualInformation P (fun x => R.mix (fun i => K i x)) ≤
      ∑ i, R.mass i * mutualInformation P (K i) := by
  have mean (W : α → Law γ) :
      mutualInformation P W = ∑ x, P.mass x * (W x).divergence (P.mix W) := by
    rw [dual_identity, show (P.mix W).divergence (P.mix W) = 0 by simp [Law.divergence], add_zero]
  have swap : P.mix (fun x => R.mix (fun i => K i x)) = R.mix (fun i => P.mix (K i)) := by
    ext y
    simp only [Law.mix, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [mean]
  rw [swap]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : P.mass x = 0
  · simp [hx]
  simp_rw [mul_left_comm (R.mass _) (P.mass x), ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
  apply Law.divergence_mix_le
  intro i y hy
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
    (fun a _ => mul_nonneg (P.nonneg a) ((K i a).nonneg y))).mp hy x (mem_univ x))).resolve_left hx

private theorem mask_bound (p : DeletionRate) (P : Law (BitWord n)) (e : BitWord n) :
    mutualInformation P (fun x => thinOutput n p.d p.pos.le p.lt_one.le (delete x e)) /
        Real.log 2 ≤ (delete (fun _ => false) e).val.length * C p + fee n := by
  let y := delete (fun _ => false) e
  have fixed (x : BitWord n) (m : ℕ) (hm : m ≤ n) (h : (delete x e).val.length = m) :
      ∃ z : BitWord m, thinOutput n p.d p.pos.le p.lt_one.le (delete x e) =
        (deletionChannel m p.d p.pos.le p.lt_one.le z).map (Output.weaken hm) := by
    subst m
    exact ⟨listWord (delete x e).val, rfl⟩
  choose f hf using fun x => fixed x y.val.length y.property (by simp [y, delete])
  have recode : mutualInformation P (fun x => thinOutput n p.d p.pos.le p.lt_one.le (delete x e))
      / Real.log 2 = I p (P.map f) := by
    let W := deletionChannel y.val.length p.d p.pos.le p.lt_one.le
    simp only [hf, I, deletionInformation, mutualInformation, ← Law.map_mix,
      Law.entropy_map_injective _ _ (Output.weaken_injective y.property), Law.mix_map]
    rw [Law.map_expectation P f (fun z => (W z).entropy)]
  rw [recode]
  apply (I_cap p _).trans
  apply add_le_add le_rfl
  exact (div_le_div_iff_of_pos_right log_two).mpr (Real.log_le_log (by positivity)
    (add_le_add_right (Nat.cast_le.mpr y.property) _))

theorem thinning_block (p : DeletionRate) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    blockMax (combinedDeletion r p.d) (combinedDeletion_nonneg hr hr' p.pos.le)
      (combinedDeletion_le_one hr' p.lt_one.le) n ≤
        n * ((1-r) * C p) + fee n := by
  apply block_le
  intro P
  let R := maskLaw n r hr hr'
  let W (e x : BitWord n) := thinOutput n p.d p.pos.le p.lt_one.le (delete x e)
  have chan : deletionChannel n (combinedDeletion r p.d)
      (combinedDeletion_nonneg hr hr' p.pos.le) (combinedDeletion_le_one hr' p.lt_one.le) =
      fun x => R.mix (fun e => W e x) := by
    funext x
    rw [← deletionChannel_thinning, deletionChannel, Law.mix_map]
  rw [deletionInformation, chan]
  apply ((div_le_div_iff_of_pos_right log_two).mpr (channel_mix P R W)).trans
  rw [div_eq_mul_inv, sum_mul]
  let u : BitWord n := fun _ => false
  calc
    _ ≤ ∑ e, R.mass e * ((delete u e).val.length * C p + fee n) := by
      apply sum_le_sum
      intro e _
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (mask_bound p P e) (R.nonneg _)
    _ = _ := by
      have h := deletionChannel_expected_length n u r hr hr'
      rw [deletionChannel, Law.map_expectation] at h
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, R, h, Law.total]
      ring

theorem thinning_capacity (p : DeletionRate) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    operationalCapacity (combinedDeletion r p.d) (combinedDeletion_nonneg hr hr' p.pos.le)
      (combinedDeletion_le_one hr' p.lt_one.le) ≤ (1-r) * operationalCapacity p.d p.pos.le p.lt_one.le := by
  rw [operational_eq_infoRate, operational_eq_infoRate]
  have h := potentialEnvelope_limit ((1-r) * C p * Real.log 2) 0
  rw [mul_div_cancel_right₀ _ log_two.ne'] at h
  apply le_of_tendsto_of_tendsto (converges ..) h
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply (thinning_block p r hr hr' n).trans_eq
  rw [potentialEnvelope, fee, mul_zero, add_zero, add_div, ← mul_assoc _ _ (Real.log 2),
    mul_div_cancel_right₀ _ log_two.ne', add_comm (n : ℝ) 1]

theorem survivor_antitone : AntitoneOn W3.bitsPerSurvivor (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have sa := sub_pos.mpr ha.2
  have sb := sub_pos.mpr hb.2
  let r := (b-a)/(1-a)
  have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) sa.le
  have r1 : r ≤ 1 := (div_le_one sa).mpr (sub_le_sub hb.2.le le_rfl)
  have eq : combinedDeletion r a = b := by unfold combinedDeletion r; field_simp; ring
  have h : operationalCapacity b hb.1.le hb.2.le ≤
      (1-r) * operationalCapacity a ha.1.le ha.2.le := by
    simpa only [eq] using thinning_capacity ⟨a,ha.1,ha.2⟩ r r0 r1
  rw [W3.bitsPerSurvivor, dite_eq_left ⟨hb.1.le,hb.2⟩, W3.bitsPerSurvivor, dite_eq_left ⟨ha.1.le,ha.2⟩,
    div_le_div_iff₀ sb sa]
  apply (mul_le_mul_of_nonneg_right h sa.le).trans_eq
  unfold r
  field_simp
  ring

theorem survivor_limit : Tendsto W3.bitsPerSurvivor (𝓝[<] (1:ℝ)) (𝓝 W3.cStarLimsup) := by
  have lower : BddBelow (W3.bitsPerSurvivor '' Set.Ioo (0:ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact W3.bitsPerSurvivor_nonneg d
  have h := survivor_antitone.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.mpr zero_lt_one) lower
  rwa [← W3.ordinary_limit_eq_cStarLimsup h]

theorem survivor_floor (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    (1-d)*W3.cStarLimsup ≤ operationalCapacity d hd.le hd1 := by
  rcases hd1.eq_or_lt with rfl | h
  · simpa using (capacity_bounds 1 hd.le le_rfl).1
  have le : W3.cStarLimsup ≤ W3.bitsPerSurvivor d := by
    apply le_of_tendsto survivor_limit
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h),
      (self_mem_nhdsWithin : Set.Iio (1:ℝ) ∈ 𝓝[<] 1)] with t hdt ht
    exact survivor_antitone ⟨hd,h⟩ ⟨hd.trans hdt,ht⟩ (le_of_lt hdt)
  rw [W3.bitsPerSurvivor, dite_eq_left ⟨hd.le,h⟩, le_div_iff₀ (sub_pos.mpr h), mul_comm] at le
  exact le

end DeletionCapacity.Upper.Bounds
