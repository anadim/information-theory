import BdcUpper.TailWindow

/-! Reversal of the finite deletion experiment, with the entropy of the
actual output law. A price per survivor may have either sign. -/

namespace DeletionCapacity.Upper.Reverse
open BdcUpper BDCFormal
noncomputable section

variable (p : Anchor)

theorem mean_snoc (x : List Bool) (a : Bool) (f : List Bool → ℝ) :
    mean p (x ++ [a]) f =
      p.d * mean p x f + p.s * mean p x (fun y => f (y ++ [a])) := by
  induction x generalizing f with
  | nil => simp only [List.nil_append, mean_cons, mean_nil]
  | cons b x ih =>
    simp only [List.cons_append, mean_cons, ih]
    ring

theorem reverse_mean (x : List Bool) (f : List Bool → ℝ) :
    mean p x.reverse f = mean p x (fun y => f y.reverse) := by
  induction x generalizing f with
  | nil => simp only [List.reverse_nil, mean_nil]
  | cons b x ih =>
    simp only [List.reverse_cons, mean_snoc, mean_cons, ih]

def atom (x y : List Bool) : ℝ :=
  mean p x (fun z => if z = y then 1 else 0)

theorem entropy (x : List Bool) :
    (traceLaw p x).entropy = -mean p x (fun y => Real.log (atom p x y)) := by
  have h (y : Output x.length) : atom p x y.val = (traceLaw p x).mass y := by
    simp [atom, mean, expect, ← Subtype.ext_iff, mul_ite]
  simp only [Law.entropy, mean, expect, h]

theorem reverse_entropy (x : List Bool) :
    (traceLaw p x.reverse).entropy = (traceLaw p x).entropy := by
  have h (y : List Bool) : atom p x.reverse y.reverse = atom p x y := by
    simp [atom, reverse_mean]
  rw [entropy, entropy, reverse_mean]
  simp only [h]

theorem length_mean (x : List Bool) :
    mean p x (fun y => (y.length : ℝ)) = p.s * x.length :=
  deletionChannel_expected_length x.length (listWord x) p.d p.pos.le p.lt_one.le

def symmetric (f : List Bool → ℝ) (c : ℝ) (y : List Bool) :=
  (1/2 : ℝ) * (f y + f y.reverse) + c * (y.length : ℝ)

variable {I W : Type*} (A : TailWindow I W)

theorem word_bound {θ B : ℝ} (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B)
    (c : ℝ) (x : List Bool) :
    mean p x (symmetric (outputCost A.obs A.q) c) - (traceLaw p x).entropy ≤
      x.length * (θ + p.s*c) + 2*B := by
  have a := A.word_bound p rows radius x
  have b := A.word_bound p rows radius x.reverse
  rw [scoreAt] at a
  rw [scoreAt, reverse_mean, reverse_entropy, List.length_reverse] at b
  have he := length_mean p x
  simp only [mean, symmetric, expect_add, expect_mul] at a b he ⊢
  rw [he]
  linarith only [a,b]

theorem ambient_of_mean {θ B c K : ℝ} (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B)
    (L : List Bool → ℝ) (part : ∀ n : ℕ, partition (weight L) n ≤ n + 1)
    (cost : ∀ x, mean p x L ≤ mean p x (symmetric (outputCost A.obs A.q) c) + K) :
    AmbientEnvelope p (θ + p.s*c) (B + K/2) := by
  intro n
  refine ⟨wordLaw L n, wordLaw_pos _ _, fun x => ?_⟩
  rw [wordLaw_div]
  simp only [thinOutput, expect, Law.map_expectation,
    Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
  have g := word_bound p A rows radius c x.val
  have t := Real.log_le_log (part_pos L n) (part n)
  change mean p x.val L - (traceLaw p x.val).entropy +
    Real.log (partition (weight L) n) ≤ _
  linarith only [g,cost x.val,t]

theorem ambient {θ B c K : ℝ} (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B)
    (L : List Bool → ℝ) (part : ∀ n : ℕ, partition (weight L) n ≤ n + 1)
    (cost : ∀ y, L y ≤ symmetric (outputCost A.obs A.q) c y + K) :
    AmbientEnvelope p (θ + p.s*c) (B + K/2) := by
  apply ambient_of_mean p A rows radius L part
  intro x
  have h := expect_mono (traceLaw p x) (fun y => cost y.val)
  rw [expect_add, expect_const] at h
  exact h

end
end DeletionCapacity.Upper.Reverse
