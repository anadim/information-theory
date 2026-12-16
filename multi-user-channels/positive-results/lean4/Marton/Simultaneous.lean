import Marton.Saturation
import Marton.TwoLaw

noncomputable section
open Finset Filter Topology
namespace Marton
open Sig Cell
open scoped Classical

variable {X ι : Type} [Fintype X] (W : ι → Sig X)

omit [Fintype X] in
theorem near_profile {v : Profile ι} (hv : v ∈ profiles W) {P : Profile ι → Prop}
    (h : ∀ᶠ u in 𝓝 v, P u) : ∃ c : Code X ι, P (c.profile W) := by
  obtain ⟨_,hu,c,rfl⟩ := mem_closure_iff_nhds.mp hv {u | P u} h
  exact ⟨c,hu⟩

namespace Code
variable (c : Code X ι)

theorem row_bill (i : ι) {δ K : ℝ} (hk : 0 ≤ K)
    (h : ∀ p, (W i).label.I p ≤ δ + K * (W i).I p) :
    (c.M i).av (word ((W i).label.sites c.x)).I c.p / c.n ≤
      δ + K * slack (c.profile W) i := by
  have e := (c.M i).av_mono (label_word (W i) hk h c.x) c.p
  rw [av_add, av_const, av_mul] at e
  have f := mul_le_mul_of_nonneg_left (word_le (c.Y W i) c.p) hk
  have g := c.npos
  unfold slack cuts rates profile
  dsimp only
  rw [cor_comm, cor]
  change (c.M i).av (word ((W i).label.sites c.x)).I c.p / _ ≤
    δ + K * (bank (c.Y W i) c.p / c.n -
      ((word (c.Y W i)).I c.p - (c.M i).av (word (c.Y W i)).I c.p) / c.n)
  change _ ≤ c.n * δ + K * (c.M i).av (word (c.Y W i)).I c.p at e
  field_simp
  linarith

omit [Fintype X] in
theorem after_transcript (F : Sig c.Ω) (i : ι) :
    rates (c.profile W) i - F.I c.p / c.n ≤ F.av (bank (c.Y W i)) c.p / c.n := by
  unfold rates profile; dsimp only; rw [← sub_div]
  apply div_le_div_of_nonneg_right _ c.npos.le
  exact (sub_le_sub le_rfl (by rw [cor_comm]; exact cor_le F (c.M i) c.p)).trans
    ((cond_cut (c.M i) F (c.obs W i) c.p).trans (F.av_mono (word_le _) _))

theorem row_trial (F : Sig c.Ω) (i j : ι) {ε : ℝ}
    (h : ∀ t, F.av (((W i).label.pull (c.x t)).cor ((W j).label.pull (c.x t))) c.p ≤ ε) :
    ∃ C : Cloud X, rates (c.profile W) i - F.I c.p / c.n ≤ C.privateY (W i) ∧
      rates (c.profile W) j - F.I c.p / c.n ≤ C.privateZ (W j) ∧ C.E cost ≤ ε := by
  let U := (W i).label.sites c.x
  let V := (W j).label.sites c.x
  let C := c.cloud (fun _ => F) U V
  have e (k : ι) : C.E (cut (W k)) = F.av (bank (c.Y W k)) c.p / c.n := by
    unfold C; rw [cloud_E, av_bank]; rfl
  have hy : C.E (remY (W i)) = 0 := by
    unfold C; rw [cloud_E]
    simp only [remY, U, sites, label_zero, av_const, sum_const_zero, zero_div]
  have hz : C.E (remZ (W j)) = 0 := by
    unfold C; rw [cloud_E]
    simp only [remZ, V, sites, label_zero, av_const, sum_const_zero, zero_div]
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [Cloud.privateY, e, hy, sub_zero]; exact c.after_transcript W F i
  · rw [Cloud.privateZ, e, hz, sub_zero]; exact c.after_transcript W F j
  · unfold C; rw [cloud_E, div_le_iff₀ c.npos]
    have H := sum_le_sum (s := univ) (fun t _ => h t)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    rw [mul_comm ε]; exact H

end Code

/-- When two of the limiting cuts saturate, their one-letter satellites
can recover both rates together with arbitrarily small binning cost. -/
theorem saturated {v : Profile ι} (hv : v ∈ profiles W) {i j : ι} (hij : i ≠ j)
    (hi : cuts v i = rates v i) (hj : cuts v j = rates v j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : Cloud X, rates v i - ε ≤ C.privateY (W i) ∧
      rates v j - ε ≤ C.privateZ (W j) ∧ C.E cost ≤ ε := by
  let D : ℝ := (Fintype.card ((W i).label.Out × (W j).label.Out) : ℝ) + 1
  have hd : 0 < D := by unfold D; positivity
  let L := D / ε
  have hl : 0 < L := div_pos hd he
  let δ := ε / (4 * L)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hk,ak⟩ := (W i).label_control hδ
  obtain ⟨J,hj',aj⟩ := (W j).label_control hδ
  let loss (u : Profile ι) := L * (δ + K * slack u i + (δ + J * slack u j))
  have hc : Continuous loss := by unfold loss slack rates cuts; fun_prop
  have h₀ : loss v = ε / 2 := by
    simp only [loss, slack, hi, hj, sub_self, mul_zero, add_zero, δ]
    field_simp
    ring
  have near (k : ι) : ∀ᶠ u in 𝓝 v, rates v k - ε < rates u k - loss u :=
    (show Continuous fun u => rates u k - loss u by unfold rates; fun_prop).continuousAt
      (lt_mem_nhds (show rates v k - ε < rates v k - loss v by linarith))
  obtain ⟨c,h₁,h₂⟩ := near_profile W hv ((near i).and (near j))
  let U := (W i).label.sites c.x
  let V := (W j).label.sites c.x
  have bound (t : Fin c.n) : (U t ⋈ V t).I c.p + 1 ≤ D :=
    add_le_add (I_card _ _) le_rfl
  obtain ⟨F,hF,hsite⟩ := wringing U V c.p (fun _ => label_self _ _)
    (fun _ => label_self _ _) he hd bound
  have paid : F.I c.p / c.n ≤ loss (c.profile W) := by
    have k := cor_indep (word U) (word V) (c.M i) (c.M j) c.p (c.indep i j hij)
    refine (div_le_div_of_nonneg_right hF c.npos.le).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    exact (div_le_div_of_nonneg_right k c.npos.le).trans
      (by rw [add_div]; exact add_le_add (c.row_bill W i hk.le ak) (c.row_bill W j hj'.le aj))
  obtain ⟨C,a,b,d⟩ := c.row_trial W F i j hsite
  exact ⟨C, by linarith, by linarith, d⟩

end Marton
