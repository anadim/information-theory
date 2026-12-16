import Marton.Mask
import Mathlib.Analysis.Convex.Mul

/-! The geometric disclosure charge and its convex upper epigraph.
128 colours suffice. Convexity lets us interpolate rational bounds on
the three vertices, instead of rounding an entire triangle down. -/

noncomputable section
open Finset
namespace Marton
open Sig

private def factor (n : ℕ) (x : ℝ) := (1 + x^n)⁻¹

private theorem factor_anti (n : ℕ) : AntitoneOn (factor n) (Set.Ici (1:ℝ)) := by
  intro x hx y _ h
  have hp : 0 ≤ x := zero_le_one.trans hx
  have hq := hp.trans h
  exact (inv_le_inv₀ (by positivity : 0 < 1 + y^n) (by positivity : 0 < 1 + x^n)).mpr
    (add_le_add le_rfl (pow_le_pow_left₀ hp h n))

private theorem factor_convex (n : ℕ) : ConvexOn ℝ (Set.Ici (1:ℝ)) (factor n) := by
  cases n with
  | zero =>
    have e : factor 0 = fun _ => ((1 + 1 : ℝ)⁻¹) := by funext x; simp [factor]
    rw [e]; exact convexOn_const _ (convex_Ici _)
  | succ n =>
    have d (x : ℝ) (hx : 1 ≤ x) :
        HasDerivAt (factor (n+1)) (-((↑(n+1 : ℕ) : ℝ) * x^n) / (1+x^(n+1))^2) x := by
      have hp : 0 < x := zero_lt_one.trans_le hx
      have h := (((hasDerivAt_id' x).pow (n+1)).const_add (1:ℝ)).inv
        (by change 1 + x^(n+1) ≠ 0; positivity)
      simpa only [Nat.add_sub_cancel,mul_one] using! h
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx y hy h
    have a : 1 ≤ x := interior_subset hx
    have b : 1 ≤ y := a.trans h
    have a' := zero_lt_one.trans_le a
    have b' := zero_lt_one.trans_le b
    rw [(d x a).deriv, (d y b).deriv, div_le_div_iff₀ (by positivity) (by positivity),
      neg_mul,neg_mul,neg_le_neg_iff, mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have k := pow_le_pow_left₀ a'.le h n
    have h₁ : 1 ≤ x^n := one_le_pow₀ a
    have h₂ : 1 ≤ y^n := one_le_pow₀ b
    have e : y^n - x^n ≤ x^n * y^n * (y^n * y^2 - x^n * x^2) := by
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a'.le h 2) (pow_nonneg a'.le n)
      have u := le_mul_of_one_le_right (sub_nonneg.mpr k) (show 1 ≤ y^2 from one_le_pow₀ b)
      exact (show y^n-x^n ≤ y^n*y^2 - x^n*x^2 by linarith).trans
        (le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le h₁ h₂))
    rw [pow_succ x n,pow_succ y n]
    linarith only [e,mul_le_mul_of_nonneg_left h
      (mul_nonneg (pow_nonneg a'.le n) (pow_nonneg b'.le n))]

private def invSum (n : ℕ) (z : ℝ) := (∑ i ∈ range n, z^i)⁻¹

private theorem invSum_anti (n : ℕ) (hn : n ≠ 0) :
    AntitoneOn (invSum n) (Set.Ici (1:ℝ)) := by
  intro x hx y _ h
  have a : 0 ≤ x := zero_le_one.trans hx
  exact (inv_le_inv₀ (geom_sum_pos (a.trans h) hn) (geom_sum_pos a hn)).mpr
    (sum_le_sum fun i _ => pow_le_pow_left₀ a h i)

private theorem invSum_convex (k : ℕ) :
    ConvexOn ℝ (Set.Ici (1:ℝ)) (invSum (2^k)) := by
  induction k with
  | zero =>
    have e : invSum (2^0) = fun _ => (1:ℝ) := by funext x; simp [invSum]
    rw [e]; exact convexOn_const _ (convex_Ici _)
  | succ k ih =>
    let n := 2^k
    have he : invSum (2^(k+1)) = invSum n * factor n := by
      funext x
      change invSum (2^(k+1)) x = invSum n x * factor n x
      rw [pow_succ,Nat.mul_two]
      simp only [invSum, factor, sum_range_add, pow_add, ← mul_sum,n]
      rw [← mul_inv, mul_add,mul_one,mul_comm (∑ i ∈ range _, x^i)]
    rw [he]
    exact ih.mul (factor_convex n)
      (fun x hx => inv_nonneg.mpr (geom_sum_pos (zero_le_one.trans hx) (by positivity)).le)
      (fun x hx => by have h : 0 < x := zero_lt_one.trans_le hx; unfold factor; positivity)
      ((invSum_anti _ (by positivity)).monovaryOn (factor_anti _))

def adjustment (p g : ℝ) := p * 128 * invSum 128 (1 + g / (128*p))

def Debit (p g d : ℝ) : Prop := 0 ≤ p ∧ 0 ≤ g ∧ adjustment p g ≤ p + d - g

namespace Debit
variable {p q g h d e : ℝ}

theorem nn (a : Debit p g d) : 0 ≤ p+d := by
  have hp := a.1
  have hg := a.2.1
  have u : 0 ≤ adjustment p g := by
    unfold adjustment invSum; positivity
  linarith [a.2.2]

theorem scale (a : Debit p g d) {s : ℝ} (hs : 0 ≤ s) : Debit (s*p) (s*g) (s*d) := by
  refine ⟨mul_nonneg hs a.1,mul_nonneg hs a.2.1,?_⟩
  rcases hs.eq_or_lt with rfl|hp
  · simp [adjustment]
  have z : adjustment (s*p) (s*g) = s * adjustment p g := by
    unfold adjustment
    rw [mul_left_comm 128 s p,mul_div_mul_left _ _ hp.ne']; ring
  rw [z]; linarith only [mul_le_mul_of_nonneg_left a.2.2 hs]

private theorem zero_add {q g h : ℝ} (hq : 0 ≤ q) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    adjustment q (g+h) ≤ adjustment q h := by
  unfold adjustment
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply invSum_anti _ (by decide)
  · rw [Set.mem_Ici]; exact le_add_of_nonneg_right (by positivity)
  · rw [Set.mem_Ici]; exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

private theorem subadd (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    adjustment (p+q) (g+h) ≤ adjustment p g + adjustment q h := by
  rcases hp.eq_or_lt with rfl|hp
  · simpa [adjustment] using zero_add hq hg hh
  rcases hq.eq_or_lt with rfl|hq
  · rw [add_comm g h]; simpa [adjustment] using zero_add hp.le hh hg
  have cv : ConvexOn ℝ (Set.Ici (1:ℝ)) (invSum 128) := invSum_convex 7
  have hn := add_pos hp hq
  have e := cv.2 (show 1 ≤ 1+g/(128*p) by exact le_add_of_nonneg_right (by positivity))
    (show 1 ≤ 1+h/(128*q) by exact le_add_of_nonneg_right (by positivity))
    (div_nonneg hp.le hn.le) (div_nonneg hq.le hn.le)
    (by rw [← add_div,div_self hn.ne'])
  simp only [smul_eq_mul] at e
  rw [show p/(p+q)*(1+g/(128*p)) + q/(p+q)*(1+h/(128*q)) =
    1+(g+h)/(128*(p+q)) by field_simp; ring] at e
  unfold adjustment
  have z := mul_le_mul_of_nonneg_left e hn.le
  rw [mul_add (p+q), ← mul_assoc (p+q),mul_div_cancel₀ _ hn.ne',
    ← mul_assoc (p+q),mul_div_cancel₀ _ hn.ne'] at z
  linarith only [z]

theorem add (a : Debit p g d) (b : Debit q h e) : Debit (p+q) (g+h) (d+e) :=
  ⟨add_nonneg a.1 b.1,add_nonneg a.2.1 b.2.1,
    (subadd a.1 b.1 a.2.1 b.2.1).trans (by linarith only [a.2.2,b.2.2])⟩

theorem certify (hp : 0 ≤ p) (hg : 0 < g) (hd : g ≤ p+d)
    (he : (p+d)*(128*p)^128 ≤ (p+d-g)*(128*p+g)^128) : Debit p g d := by
  refine ⟨hp,hg.le,?_⟩
  rcases hp.eq_or_lt with rfl|hp
  · simpa [adjustment] using sub_nonneg.mpr hd
  let z := 1+g/(128*p)
  have h : 0 < z := by unfold z; positivity
  have a := geom_sum_pos h.le (by decide : 128 ≠ 0)
  have e : (∑ i ∈ range 128, z^i) * g = (z^128-1)*(128*p) := by
    rw [← geom_sum_mul, mul_assoc, show (z-1)*(128*p) = g by
      unfold z; rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]]
  have b : p+d ≤ (p+d-g)*z^128 := by
    unfold z
    rw [show 1+g/(128*p) = (128*p+g)/(128*p) by field_simp,div_pow,← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr he
  unfold adjustment invSum
  rw [← div_eq_mul_inv, div_le_iff₀ a]
  apply le_of_mul_le_mul_right _ hg
  rw [mul_assoc (p+d-g),e]
  generalize z^128 = y at b ⊢
  linarith only [mul_le_mul_of_nonneg_right b hp.le]

end Debit

private theorem geometric_steps (F : ℕ → ℝ) (B p g : ℝ) (hp : 0 < p) (hg : 0 ≤ g)
    (hf : F 0 = 0)
    (h : ∀ k < 128, B ≤ p * (128 * (F (k+1) - F k)) + g * F (k+1)) :
    B ≤ (g + adjustment p g) * F 128 := by
  let z := 1+g/(128*p)
  have hz : 0 < z := by unfold z; positivity
  have zz : 128*p*z = 128*p + g := by unfold z; field_simp
  have step (n : ℕ) (hn : n ≤ 128) :
      (∑ i ∈ range n, z^i)*B ≤ p*128*z^n * F n := by
    induction n with
    | zero => simp [hf]
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      have a := mul_le_mul_of_nonneg_left (h n hn) (pow_nonneg hz.le n)
      have b := congrArg (fun x => z^n * F (n+1) * x) zz
      linarith only [a,b,ih (by omega)]
  have e := geom_sum_pos hz.le (by decide : 128 ≠ 0)
  apply le_of_mul_le_mul_left _ e
  refine (step 128 le_rfl).trans_eq ?_
  have f : (∑ i ∈ range 128, z^i)*g = (z^128-1)*(128*p) := by
    rw [← geom_sum_mul,mul_assoc,show (z-1)*(128*p) = g by linarith only [zz]]
  change _ = _ * ((g+p*128*(∑ i ∈ range 128, z^i)⁻¹)*_)
  rw [← mul_assoc,mul_add,f, mul_left_comm _ (p*128),mul_inv_cancel₀ e.ne']
  generalize z^128 = y
  ring

theorem disclosure {Ω : Type} [Fintype Ω] {n : ℕ} (Y : Fin n → Sig Ω) (M : Sig Ω)
    (q : Dist Ω) {B p g d : ℝ} (a : Debit p g d)
    (h : ∀ S : Sig Ω, B ≤ p * (M ⋈ S).av (bank Y) q + g * M.av S.I q) :
    B ≤ (p+d) * M.av (word Y).I q := by
  have hn := M.av_nn (word Y).I_nn q
  rcases a.1.eq_or_lt with e|hp
  · have u := a.2.2
    rw [← e] at u
    simp only [adjustment,zero_mul,zero_add] at u
    have t := h (word Y)
    rw [← e,zero_mul,zero_add] at t
    exact t.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  let F (k : ℕ) := ∑ l : Fin n → Fin 128, M.av (Mask.showUp Y l k).I q
  let N : ℝ := Fintype.card (Fin n → Fin 128)
  have hN : 0 < N := by unfold N; positivity
  have f : F 0 = 0 := by
    apply sum_eq_zero; intro l _
    rw [funext (Mask.zero Y l),av_const]
  have t := geometric_steps F (N*B) p g hp a.2.1 f
  have step (k : ℕ) (hk : k < 128) :
      N*B ≤ p*(128*(F (k+1)-F k)) + g*F (k+1) := by
    have w := sum_le_sum (s := univ) fun (l : Fin n → Fin 128) _ => h (Mask.showUp Y l (k+1))
    simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,prod_av] at w
    refine w.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hp.le) le_rfl)
    simpa only [Nat.cast_ofNat] using Mask.mean_step Y k hk q M
  have z := t step
  have endpt : F 128 = N*M.av (word Y).I q := by simp [F,N,Mask.full]
  rw [endpt,mul_left_comm (g+_)] at z
  exact (le_of_mul_le_mul_left z hN).trans (mul_le_mul_of_nonneg_right
    (by linarith only [a.2.2]) hn)

end Marton
