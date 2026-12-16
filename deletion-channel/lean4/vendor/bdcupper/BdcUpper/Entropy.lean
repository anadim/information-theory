import BdcUpper.Basic

namespace BdcUpper
open BDCFormal Finset

private theorem gibbs_branch (v t m r : ℝ) (hv : 0 ≤ v) (ht : 0 < t)
    (hm : 0 < m) (hr : 0 < r) :
    t*v - m*r ≤ t*v*(Real.log v + Real.log t - Real.log m - Real.log r) := by
  by_cases h : v = 0
  · subst v; simp [mul_nonneg hm.le hr.le]
  · have g := Law.gibbs_term (t*v) (m*r) (mul_nonneg ht.le hv) (mul_pos hm hr)
    rw [Real.log_mul ht.ne' h, Real.log_mul hm.ne' hr.ne'] at g
    linarith

private theorem gibbs_pair (p : Anchor) (K : BinaryCode) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let m := p.d*u + p.s*v
    m*Real.log m - p.d*(u*Real.log u) - p.s*(v*Real.log v) ≤
      p.d*(u*(Real.log p.d + K.cost false)) + p.s*(v*(Real.log p.s + K.cost true)) := by
  dsimp only
  let m := p.d*u + p.s*v
  have h₀ := mul_nonneg p.pos.le hu
  have h₁ := mul_nonneg p.spos.le hv
  by_cases hm : m = 0
  · have hz₀ : p.d*u = 0 := by dsimp [m] at hm; linarith
    have hz₁ : p.s*v = 0 := by dsimp [m] at hm; linarith
    obtain rfl := (mul_eq_zero.mp hz₀).resolve_left p.pos.ne'
    obtain rfl := (mul_eq_zero.mp hz₁).resolve_left p.spos.ne'
    simp
  · have hm' : 0 < m := lt_of_le_of_ne (add_nonneg h₀ h₁) (Ne.symm hm)
    have h := mul_le_mul_of_nonneg_left K.kraft hm'.le
    have a := gibbs_branch u p.d m (K.prob false) hu p.pos hm' (K.pos false)
    have b := gibbs_branch v p.s m (K.prob true) hv p.spos hm' (K.pos true)
    dsimp only [m, BinaryCode.cost] at *
    nlinarith only [a,b,h]

/-- A normalized posterior decision code upper-bounds the conditional entropy
of the keep bit. The two probabilities are normalized at the *same* observation. -/
theorem posterior_gap {Y : Type*} [Fintype Y] (p : Anchor) (P Q : Law Y)
    (R : Y → BinaryCode) :
    p.d*P.entropy + p.s*Q.entropy - (P.blend Q p.d p.pos.le p.lt_one.le).entropy ≤
    p.d*expect P (fun z => Real.log p.d + (R z).cost false) +
    p.s*expect Q (fun z => Real.log p.s + (R z).cost true) := by
  have h := sum_le_sum (s := (univ : Finset Y)) fun z _ =>
    gibbs_pair p (R z) _ _ (P.nonneg z) (Q.nonneg z)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  unfold Law.entropy expect
  change p.d*(-∑ z, P.mass z*Real.log (P.mass z)) +
    p.s*(-∑ z, Q.mass z*Real.log (Q.mass z)) -
    (-∑ z, (p.d*P.mass z+p.s*Q.mass z)*Real.log (p.d*P.mass z+p.s*Q.mass z)) ≤ _
  linarith

noncomputable def localCost {I : Type*} (p : Anchor) (o : Observer I) (q : I → BinaryCode)
    (R : I → BinaryCode) (a : Bool) (z : I) :=
  p.d * (Real.log p.d + (R z).cost false) +
  p.s * (Real.log p.s + (R (o.put a z)).cost true + (q z).cost a)

/-- This is a finite-word statement about the true subsequence channel, not an
inequality for a stationary context chain. The selector may depend on the raw word. -/
theorem score_cons {I : Type*} (p : Anchor) (o : Observer I) (q : I → BinaryCode)
    (a : Bool) (x : List Bool) (R : I → BinaryCode) :
    scoreAt p o q (a::x) ≤ scoreAt p o q x + see p o x (localCost p o q R a) := by
  let P := traceLaw p x
  have he := posterior_gap p (P.map Output.embed) (P.map (Output.prepend a))
    (fun z => R (o.read z.val))
  rw [Law.entropy_map_injective P Output.embed (Output.embed_injective _),
    Law.entropy_map_injective P (Output.prepend a) (Output.prepend_injective _ a)] at he
  have hch : traceLaw p (a::x) =
      (P.map Output.embed).blend (P.map (Output.prepend a)) p.d p.pos.le p.lt_one.le := by
    unfold traceLaw; rw [listWord_cons]
    exact deletionChannel_cons a (listWord x) p.d p.pos.le p.lt_one.le
  rw [← hch] at he
  simp only [expect, Law.map_expectation, Output.embed, Output.prepend, Observer.read] at he
  change p.d * P.entropy + p.s * P.entropy - (traceLaw p (a::x)).entropy ≤
    p.d * expect P (fun y => Real.log p.d + (R (o.read y.val)).cost false) +
    p.s * expect P (fun y => Real.log p.s + (R (o.put a (o.read y.val))).cost true) at he
  unfold scoreAt
  rw [mean_cons]
  simp only [outputCost, see, mean, localCost, expect_add, expect_mul, expect_const]
  simp only [expect_add, expect_const] at he
  dsimp only [P] at he
  dsimp only [Anchor.s] at *
  nlinarith only [he]

end BdcUpper
