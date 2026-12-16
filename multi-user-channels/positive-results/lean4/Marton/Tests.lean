import Marton.Debit
import Marton.Pair

/-! Closed tests at one fixed price and one limiting prior. Only the
pair-only and partially disclosed trials will be needed. -/

noncomputable section
namespace Marton
open Sig

def pay (r e : Tri → ℝ) (i j k : Tri) (x y z a b d : ℝ) :=
  x * r i + y * r j + z * r k + a * e j + b * e k - d * e i

structure Tests (p r e : Tri → ℝ) (m : ℝ) : Prop where
  plain : ∀ i j k, Order3 i j k → ∀ v ∈ Set.Icc (0:ℝ) 1,
    pay r e i j k 0 (2*v-v^2) (1-v^2) (v^2) ((1-v)^2) 0 ≤ m
  split : ∀ i j k, Order3 i j k → ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ a b g d,
    a ≤ p j → a ≤ v^2 → b ≤ p k → b ≤ (1-v)^2 →
    2*v*(1-v) + v^2 - a ≤ g → 2*v*(1-v) + (1-v)^2 - b ≤ g →
    Debit (p i) g d → pay r e i j k (p i) (2*v-v^2) (1-v^2) a b d ≤ m

variable {X : Type} [Fintype X]

namespace Code
variable (c : Code X Tri) (W : Tri → Sig X) {p : Dist Tri}

theorem plain (hp : Seven.Price W p) (i j k : Tri) (o : Order3 i j k)
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    pay (rates (c.profile W)) (slack (c.profile W)) i j k 0 (2*v-v^2) (1-v^2)
      (v^2) ((1-v)^2) 0 ≤ M₁_seven W := by
  have h := c.priced_pair W (nil _) hp o hv
  have h₁ : c.credit W (nil _) = fun _ => 0 := by
    funext l; simp [credit, res, cuts, profile]
  have h₂ (l : Tri) : c.res W (nil _) l = cuts (c.profile W) l := by
    rw [res,nil_av]; rfl
  rw [h₁,Dist.E_const,h₂,h₂,pairRate,cor,nil_av,sub_self,zero_div,sub_zero,V] at h
  unfold pay slack
  linarith only [h]

omit [Fintype X] in
theorem leak_bound {i j k : Tri} (o : Order3 i j k) (S : Sig c.Ω) :
    (c.M j ⋈ c.M k).cor (c.M i ⋈ S) c.p ≤ (c.M i).av S.I c.p := by
  let B := c.M j ⋈ c.M k
  have e : B.cor (c.M i) c.p = 0 := c.indep3 j k i o.2.2 o.1.symm o.2.1.symm
  have h := (c.M i).av_mono (fun q => (cor_comm B S q).le.trans (cor_le S B q)) c.p
  rw [av_cor] at h
  change B.cor _ _ ≤ _
  rw [cor,prod_av]; unfold cor at e; linarith

def leakRate (G : Sig c.Ω) (j : Tri) := (c.M j).cor G c.p / c.n

omit [Fintype X] in
theorem leak_res (G : Sig c.Ω) (j : Tri) :
    rates (c.profile W) j - c.leakRate G j ≤ c.res W G j := by
  unfold rates profile leakRate res; dsimp only; rw [← sub_div]
  exact div_le_div_of_nonneg_right
    ((cond_cut _ _ _ _).trans (G.av_mono (word_le _) _)) c.npos.le

omit [Fintype X] in
theorem pay_one (G : Sig c.Ω) (j : Tri) (b a : ℝ) (ha : a ≤ p j) (hb : a ≤ b) :
    b * rates (c.profile W) j + a * slack (c.profile W) j - (b-a)*c.leakRate G j ≤
      p j * c.credit W G j + b * c.res W G j := by
  have e := mul_le_mul_of_nonneg_right ha (c.credit_nn W G j)
  have f := mul_le_mul_of_nonneg_left (c.leak_res W G j) (sub_nonneg.mpr hb)
  unfold slack credit at *
  linarith only [e,f]

theorem masked (hp : Seven.Price W p) {i j k : Tri} (o : Order3 i j k)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) {a b g d : ℝ}
    (ha : a ≤ p j) (ha' : a ≤ v^2) (hb : b ≤ p k) (hb' : b ≤ (1-v)^2)
    (hj : 2*v*(1-v) + v^2 - a ≤ g) (hk : 2*v*(1-v) + (1-v)^2 - b ≤ g)
    (hd : Debit (p i) g d) :
    pay (rates (c.profile W)) (slack (c.profile W)) i j k (p i)
      (2*v-v^2) (1-v^2) a b d ≤ M₁_seven W := by
  let m := M₁_seven W
  let r := rates (c.profile W)
  let e := slack (c.profile W)
  let B := pay r e i j k (p i) (2*v-v^2) (1-v^2) a b d + (p i+d)*e i - m
  have one (S : Sig c.Ω) :
      B ≤ p i * c.res W (c.M i ⋈ S) i + g * ((c.M i).av S.I c.p / c.n) := by
    let G := c.M i ⋈ S
    let u := (c.M i).av S.I c.p / c.n
    let h := c.leakRate G
    let z := (c.M j ⋈ c.M k).cor G c.p / c.n
    have hz : z ≤ u := div_le_div_of_nonneg_right (c.leak_bound o S) c.npos.le
    have hsum : h j + h k ≤ z := by
      unfold h leakRate; rw [← add_div]
      exact div_le_div_of_nonneg_right (leak _ _ G c.p (c.indep j k o.2.2)) c.npos.le
    have nn (l : Tri) : 0 ≤ h l := div_nonneg (cor_nn _ _ _) c.npos.le
    have hβ : 0 ≤ 2*v*(1-v) := mul_nonneg (mul_nonneg (by norm_num) hv.1) (sub_nonneg.mpr hv.2)
    have hu : (v^2-a)*h j + ((1-v)^2-b)*h k + 2*v*(1-v)*z ≤ g*u := by
      have hγ : 0 ≤ g - 2*v*(1-v) := by linarith only [ha',hj]
      linarith only [mul_le_mul_of_nonneg_right hj (nn j),mul_le_mul_of_nonneg_right hk (nn k),
        mul_le_mul_of_nonneg_left (hsum.trans hz) hγ,mul_le_mul_of_nonneg_left hz hβ]
    have H := c.priced_pair W G hp o hv
    rw [Dist.E,o.sum,V] at H
    change p i * c.credit W G i + p j * c.credit W G j + p k * c.credit W G k +
      (v^2*c.res W G j + (1-v)^2*c.res W G k + 2*v*(1-v)*(r j + r k - z)) ≤ m at H
    have y := c.pay_one W G j _ _ ha ha'
    have w := c.pay_one W G k _ _ hb hb'
    have hi : c.credit W G i = r i + e i - c.res W G i := by
      unfold credit e slack r; ring
    rw [hi] at H
    change B ≤ p i * c.res W G i + g * u
    change _ * r j + _ * e j - _ * h j ≤ _ at y
    change _ * r k + _ * e k - _ * h k ≤ _ at w
    unfold B pay
    linarith only [hu,H,y,w]
  have z : B ≤ (p i + d) * ((c.M i).av (c.obs W i).I c.p / c.n) := by
    rw [← mul_div_assoc,le_div_iff₀ c.npos]
    apply disclosure (c.Y W i) (c.M i) _ hd
    intro S
    have h := one S
    unfold res at h
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ c.npos] at h
    exact h
  have f : (c.M i).av (c.obs W i).I c.p / c.n ≤ e i := by
    unfold e slack cuts rates profile; dsimp only
    rw [cor_comm,cor,← sub_div]
    exact div_le_div_of_nonneg_right (by
      change _ ≤ bank (c.Y W i) c.p - ((word (c.Y W i)).I c.p - _)
      linarith [word_le (c.Y W i) c.p]) c.npos.le
  have l := z.trans (mul_le_mul_of_nonneg_left f hd.nn)
  unfold B at l
  exact (show pay r e i j k (p i) (2*v-v^2) (1-v^2) a b d ≤ m by linarith only [l])

theorem tests (hp : Seven.Price W p) :
    Tests p.mass (rates (c.profile W)) (slack (c.profile W)) (M₁_seven W) :=
  ⟨c.plain W hp, fun _ _ _ o _ hv _ _ _ _ => c.masked W hp o hv⟩

end Code

theorem closed_tests {W : Tri → Sig X} {p : Dist Tri} (hp : Seven.Price W p)
    {u : Profile Tri} (hu : u ∈ profiles W) :
    Tests p.mass (rates u) (slack u) (M₁_seven W) := by
  have bound (i j k : Tri) (x y z a b d : ℝ)
      (h : ∀ c : Code X Tri, pay (rates (c.profile W)) (slack (c.profile W)) i j k
        x y z a b d ≤ M₁_seven W) :
      pay (rates u) (slack u) i j k x y z a b d ≤ M₁_seven W :=
    of_profiles W (P := fun v => pay (rates v) (slack v) i j k x y z a b d ≤ M₁_seven W)
      (isClosed_le (by unfold pay slack rates cuts; fun_prop) continuous_const) h hu
  constructor
  · intro i j k o v hv
    exact bound _ _ _ _ _ _ _ _ _ fun c => c.plain W hp i j k o v hv
  · intro i j k o v hv a b g d h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact bound _ _ _ _ _ _ _ _ _ fun c => c.masked W hp o hv h₁ h₂ h₃ h₄ h₅ h₆ h₇

end Marton
