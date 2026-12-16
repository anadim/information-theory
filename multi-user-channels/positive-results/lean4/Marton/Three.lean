import Marton.Receipts

/-! Three-receiver guarantee. A tight limiting profile would have to
saturate all cuts; applying the simultaneous-satellites argument to
each pair then gives the strictly larger two-thirds bound. -/

noncomputable section
namespace Marton
open Finset
variable {X : Type} [Fintype X]

theorem three_profile (W : Tri → Sig X) {u : Profile Tri} (hu : u ∈ profiles W)
    (hs : 0 < ∑ i, rates u i) : 11/18 * (∑ i, rates u i) < M₁_seven W := by
  obtain ⟨p,hp⟩ := Seven.common_price W
  have h := closed_tests hp hu
  have o : Order3 0 1 2 := by unfold Order3; decide
  rw [o.sum] at hs ⊢
  have hr (i : Tri) := (profile_bounds W hu i).1
  have he (i : Tri) : 0 ≤ slack u i := sub_nonneg.mpr (profile_bounds W hu i).2.1
  by_contra! hsmall
  by_cases ht : 0 < slack u 0 + slack u 1 + slack u 2
  · exact Cert.impossible Cert.prices {
      p := p.mass, r := rates u, e := slack u, m := M₁_seven W
      pn := p.nn, pt := (o.sum p.mass).symm.trans p.total, rn := hr, en := he
      rp := hs, ep := ht, small := hsmall, tests := h }
  have zero (i : Tri) : cuts u i = rates u i := by
    apply sub_eq_zero.mp
    apply (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => he i)).mp _ i (mem_univ _)
    rw [o.sum]; linarith [he 0,he 1,he 2]
  have hm : 0 ≤ M₁_seven W := by
    have q := h.plain 0 1 2 o 0 ⟨le_rfl,zero_le_one⟩
    unfold pay at q; linarith [hr 2,he 2]
  have pair {i j k : Tri} (a : Order3 i j k) :=
    Arm.saturated_bound hu a (zero j) (zero k) hm
  linarith [pair o,pair o.rot,pair o.rot.rot]

theorem three_receiver (W : Fin 3 → Sig X) (hp : 0 < Csum W) :
    11/18 * Csum W < M₁_seven W := by
  obtain ⟨u,hu,h⟩ := at_Csum W hp
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 11/18)).trans_lt
    (three_profile W hu (hp.trans_le h))

end Marton
