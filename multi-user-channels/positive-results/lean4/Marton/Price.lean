import Marton.Seven
import Mathlib.Analysis.LocallyConvex.Separation

/-! One common price for all root trials, not one price per direction. -/

noncomputable section
open Finset Filter Topology
namespace Marton.Seven
variable {X : Type} [Fintype X] (W : Tri → Sig X)

def Price (p : Dist Tri) : Prop :=
  ∀ (C : Law X) (L : Ledger), Valid W C L →
    L.base + p.E (fun i => root C (W i)) ≤ M₁_seven W

private def below : Set (Tri → ℝ) :=
  {u | ∃ (C : Law X) (L : Ledger), Valid W C L ∧ ∀ i, u i < L.base + root C (W i)}

private theorem below_open : IsOpen (below W) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro u ⟨C,L,v,h⟩
  refine ⟨{x | ∀ i, x i < L.base + root C (W i)}, fun _ hx => ⟨C,L,v,hx⟩, ?_, h⟩
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

private theorem below_convex : Convex ℝ (below W) := by
  rintro u ⟨C,A,ha,e⟩ v ⟨D,B,hb,f⟩ t s ht hs he
  have g : s = 1-t := by linarith
  subst s
  have h : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  refine ⟨Mix.blend t h C D, combine A B t, combine_valid ha hb h, fun i => ?_⟩
  rw [combine_base, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have a := mul_le_mul_of_nonneg_left (e i).le ht
  have b := mul_le_mul_of_nonneg_left (f i).le hs
  rcases ht.eq_or_lt with h0|h0
  · have := mul_lt_mul_of_pos_left (f i) (show 0 < 1-t by linarith)
    linarith only [a,this,combine_root C D (W i) h]
  · linarith only [b,mul_lt_mul_of_pos_left (e i) h0,combine_root C D (W i) h]

private theorem below_excludes : (fun _ => M₁_seven W) ∉ below W := by
  rintro ⟨C,L,v,h⟩
  obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset Tri) (fun i => root C (W i)) univ_nonempty
  have ok : Allowed W C L (root C (W m)) := by
    refine ⟨v,root_nn _ _,fun i j k g => ?_⟩
    exact (hm i (mem_univ _)).trans
      (le_add_of_nonneg_right (v.2 i j k g).2.2.2.2.2.2.2.2)
  exact (h m).not_ge (allowed_sum ok)

theorem common_price : ∃ p, Price W p := by
  by_cases hn : (below W).Nonempty
  · obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (below_convex W) (below_open W)
      (below_excludes W)
    obtain ⟨u,hu⟩ := hn
    let w (i : Tri) := f (fun j => if i=j then 1 else 0)
    have linear (v : Tri → ℝ) : f v = ∑ i, w i * v i := by
      conv_lhs => rw [pi_eq_sum_univ v]
      simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
    have nn (i : Tri) : 0 ≤ w i := by
      by_contra! neg
      let a := (f u - f (fun _ => M₁_seven W)) / w i
      have ha : 0 ≤ a := div_nonneg_of_nonpos (sub_nonpos.mpr (hf u hu).le) neg.le
      have hb : u - a • (fun j => if i=j then (1:ℝ) else 0) ∈ below W := by
        obtain ⟨C,L,v,h⟩ := hu
        refine ⟨C,L,v, fun j => lt_of_le_of_lt (sub_le_self _ ?_) (h j)⟩
        change 0 ≤ a * (if i=j then (1:ℝ) else 0)
        split <;> simp [ha]
      have b := hf _ hb
      rw [map_sub,map_smul,smul_eq_mul] at b
      change f u - a * w i < _ at b
      unfold a at b
      rw [div_mul_cancel₀ _ neg.ne] at b
      linarith
    have ht : 0 < ∑ i, w i := by
      refine (sum_nonneg fun i _ => nn i).lt_of_ne ?_
      intro e
      have hw (i : Tri) := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp e.symm i (mem_univ _)
      have a := hf u hu
      rw [linear,linear] at a; simp [hw] at a
    let p : Dist Tri := ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (nn i) ht.le,
      by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ ht.ne']⟩
    have ev (v : Tri → ℝ) : (∑ i, w i) * p.E v = f v := by
      rw [linear, Dist.E, mul_sum]
      apply sum_congr rfl; intro i _
      rw [← mul_assoc]; exact congrArg (· * v i) (mul_div_cancel₀ _ ht.ne')
    refine ⟨p,fun C L valid => ?_⟩
    apply le_of_forall_pos_le_add
    intro ε he
    have a : (fun i => L.base + root C (W i) - ε) ∈ below W :=
      ⟨C,L,valid,fun _ => sub_lt_self _ he⟩
    have h := hf _ a
    rw [← ev, ← ev, Dist.E_sub, Dist.E_add, Dist.E_const, Dist.E_const, Dist.E_const] at h
    linarith [lt_of_mul_lt_mul_left h ht.le]
  · refine ⟨Dist.pure 0, fun C L valid => ?_⟩
    exact False.elim (hn ⟨_, C,L,valid, fun _ => sub_lt_self _ one_pos⟩)

end Marton.Seven
