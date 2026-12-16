import BdcUpper.Entropy

namespace BdcUpper
open BDCFormal

structure Tables (I : Type*) where
  obs : Observer I
  k : Bool → BinaryCode
  q : I → BinaryCode
  r : Bool → Bool → I → BinaryCode
  v : Bool → I → ℝ
  alpha : ℝ
  alpha0 : 0 ≤ alpha
  alpha1 : alpha ≤ 1

noncomputable def inputCost (k : Bool → BinaryCode) : List Bool → ℝ
  | [] => 0
  | a :: x => (k a).cost (x.headD false) + inputCost k x

noncomputable def Tables.mixed {I : Type*} (T : Tables I) (p : Anchor) (x : List Bool) :=
  T.alpha * inputCost T.k x + (1-T.alpha) * scoreAt p T.obs T.q x

noncomputable def Tables.pot {I : Type*} (T : Tables I) (p : Anchor) (x : List Bool) :=
  see p T.obs x (T.v (x.headD false))

/-- In `operator c (operator a f)`, the action of `c` is sampled first,
then `a` is prepended. Noncommuting actions must not be interchanged. -/
noncomputable def Tables.row {I : Type*} (T : Tables I) (p : Anchor)
    (a c : Bool) (z : I) :=
  T.alpha * (T.k a).cost c +
  (1-T.alpha) * operator p T.obs c (localCost p T.obs T.q (T.r a c) a) z +
  operator p T.obs c (T.v c) z -
  operator p T.obs c (operator p T.obs a (T.v a)) z

def Rows {I : Type*} (T : Tables I) (p : Anchor) (θ : ℝ) : Prop :=
  ∀ a c z, T.row p a c z ≤ θ

theorem see_peel {I : Type*} (p : Anchor) (o : Observer I) (x : List Bool) (f : I → ℝ) :
    see p o x f = see p o x.tail (operator p o (x.headD false) f) := by
  cases x with
  | nil => simp [see_nil, operator, o.pad_zero, Anchor.s]; ring
  | cons a t => exact see_cons p o a t f

theorem Tables.step {I : Type*} (T : Tables I) (p : Anchor) {θ : ℝ}
    (h : Rows T p θ) (a : Bool) (x : List Bool) :
    T.mixed p (a::x) - T.pot p (a::x) ≤ T.mixed p x - T.pot p x + θ := by
  let c := x.headD false
  let L := localCost p T.obs T.q (T.r a c) a
  have hr : see p T.obs x.tail (T.row p a c) ≤ θ := by
    unfold see mean
    exact (expect_mono (traceLaw p x.tail) (g := fun _ => θ)
      (fun y => h a c (T.obs.read y.val))).trans_eq (expect_const _ θ)
  have hs := mul_le_mul_of_nonneg_left (score_cons p T.obs T.q a x (T.r a c))
    (sub_nonneg.mpr T.alpha1)
  change _ ≤ (1-T.alpha) * (scoreAt p T.obs T.q x + see p T.obs x L) at hs
  have hL := see_peel p T.obs x L
  have hc := see_peel p T.obs x (T.v c)
  have ha := see_peel p T.obs x (operator p T.obs a (T.v a))
  simp only [Tables.row, see, mean, expect_sub, expect_add, expect_mul, expect_const] at hr
  change T.alpha * (T.k a).cost c +
    (1-T.alpha)*see p T.obs x.tail (operator p T.obs c L) +
    see p T.obs x.tail (operator p T.obs c (T.v c)) -
    see p T.obs x.tail (operator p T.obs c (operator p T.obs a (T.v a))) ≤ θ at hr
  rw [← hL, ← hc, ← ha, ← see_cons] at hr
  change T.alpha*((T.k a).cost c+inputCost T.k x) + (1-T.alpha)*scoreAt p T.obs T.q (a::x) -
    see p T.obs (a::x) (T.v a) ≤ T.mixed p x - see p T.obs x (T.v c) + θ
  unfold Tables.mixed
  linarith

theorem Tables.word_bound {I : Type*} (T : Tables I) (p : Anchor) {θ B : ℝ}
    (h : Rows T p θ) (hb : ∀ a z, |T.v a z| ≤ B) (x : List Bool) :
    T.mixed p x ≤ x.length * θ + 2*B := by
  have hi (w : List Bool) :
      T.mixed p w - T.pot p w ≤ (w.length : ℝ)*θ - T.pot p [] := by
    induction w with
    | nil =>
      have he := (traceLaw p []).entropy_nonneg
      simp [Tables.mixed, inputCost, scoreAt, mean_nil, outputCost]
      exact mul_nonneg (sub_nonneg.mpr T.alpha1) he
    | cons a l ih =>
      have hs := T.step p h a l
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hu : T.pot p x ≤ B := by
    unfold Tables.pot see mean
    exact (expect_mono (traceLaw p x) (g := fun _ => B)
      (fun y => (abs_le.mp (hb (x.headD false) (T.obs.read y.val))).2)).trans_eq
      (expect_const _ B)
  have hl : -B ≤ T.pot p [] := by
    simpa [Tables.pot, see_nil] using (abs_le.mp (hb false T.obs.pad)).1
  linarith [hi x]

end BdcUpper
