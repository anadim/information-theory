import Marton.Triangle

/-! At the equal price the rate bound is tight. Affine weights
1/15 + 4p/5 leave an exact square and pay for every nonzero cut slack. -/

noncomputable section
namespace Marton.Cert

private theorem center_charge {x : ℝ} (lo : 7/24 ≤ x) (hi : x ≤ 5/12) :
    Debit x (1/2) (7/20) := by
  have a : Debit 35 60 42 := by
    apply Debit.certify (by norm_num) (by norm_num) (by norm_num)
    rw [show (35+42-60:ℝ) = 17 by norm_num]
    exact_mod_cast (show (35+42:ℕ)*(128*35)^128 ≤ 17*(128*35+60)^128 by decide +kernel)
  have b : Debit 50 60 42 := by
    apply Debit.certify (by norm_num) (by norm_num) (by norm_num)
    rw [show (50+42-60:ℝ) = 32 by norm_num]
    exact_mod_cast (show (50+42:ℕ)*(128*50)^128 ≤ 32*(128*50+60)^128 by decide +kernel)
  have d := (a.scale (show 0 ≤ (50-120*x)/1800 by linarith)).add
    (b.scale (show 0 ≤ (120*x-35)/1800 by linarith))
  convert d using 1 <;> ring

private def weight (x : ℝ) := 1/15 + 4/5*x

private theorem average (F : Failure) (bounds : ∀ i, 7/24 ≤ F.p i ∧ F.p i ≤ 5/12)
    {i j k : Tri} (o : Order3 i j k) :
    weight (F.p i) * (3/4*(F.r i + F.r j + F.r k) + 1/4*(F.e i + F.e j + F.e k)) -
      5/36 * F.r i - 6/25 * F.e i ≤ weight (F.p i) * F.m := by
  have y := F.tests.split i j k o (1/2) (by constructor <;> norm_num) (1/4) (1/4)
    (1/2) (7/20) (by linarith [(bounds j).1]) (by norm_num)
    (by linarith [(bounds k).1]) (by norm_num) (by norm_num) (by norm_num)
    (center_charge (bounds i).1 (bounds i).2)
  unfold pay at y
  have h : 0 ≤ weight (F.p i) := by unfold weight; linarith [F.pn i]
  have u : weight (F.p i) ≤ 2/5 := by unfold weight; linarith [(bounds i).2]
  have t := mul_le_mul_of_nonneg_left y h
  have z := mul_le_mul_of_nonneg_right u (F.en i)
  unfold weight at *
  linarith only [z,t,mul_nonneg (sq_nonneg (F.p i-1/3)) (F.rn i)]

theorem center : Reject ⟨20,14,14⟩ ⟨17,17,14⟩ ⟨16,16,16⟩ := by
  intro F w h
  have bounds (i : Tri) : 7/24 ≤ F.p i ∧ F.p i ≤ 5/12 := by
    have z := h i
    fin_cases i <;> norm_num [Vertex.atIdx,Bary.mix] at z ⊢ <;>
      constructor <;> linarith [w.ha,w.hb,w.hc,w.total]
  have o : Order3 0 1 2 := by unfold Order3; decide
  have u := average F bounds o
  have v := average F bounds o.rot
  have t := average F bounds o.rot.rot
  let b := 3/4*(F.r 0+F.r 1+F.r 2) + 1/4*(F.e 0+F.e 1+F.e 2) - F.m
  have a : weight (F.p 0) + weight (F.p 1) + weight (F.p 2) = 1 := by
    unfold weight; linarith [F.pt]
  have e := congrArg (· * b) a
  unfold b at e
  linarith only [u,v,t,e,F.small,F.ep]

end Marton.Cert
