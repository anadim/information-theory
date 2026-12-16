module

public import DeletionCapacity.Structural.PredictiveRank

/-!
# Exact run memory at a switch

A run of length `n+1` is indexed by `n : ℕ`. A switch specifies the color of
the next run, even for a memory of zero runs. We work with switch intensities
(unnormalized Palm cylinders). A partial outer run is handled by subtraction,
so the change from run tests to bit tests uses only finite linear combinations.
-/

@[expose] public section

namespace DeletionCapacity.Structural

open Finset Filter Topology Matrix

set_option autoImplicit false

namespace Runs

def after : Bool → List ℕ → Bool
  | b, [] => b
  | b, _ :: u => after (!b) u

/-- The first bit of color `b` was already seen. Complete the indicated
runs, including the witness bit of the next run. -/
def test : Bool → List ℕ → Word
  | _, [] => []
  | b, n :: u => List.replicate n b ++ (!b) :: test (!b) u

def flank (b : Bool) (c : List ℕ) : Word := (!b) :: b :: test b c

theorem after_append (b : Bool) (u v : List ℕ) :
    after b (u ++ v) = after (after b u) v := by
  induction u generalizing b <;> simp [after, *]

theorem after_not (b : Bool) (u : List ℕ) : after (!b) u = !(after b u) := by
  induction u generalizing b with
  | nil => rfl
  | cons _ u ih => exact ih (!b)

theorem test_append (b : Bool) (u v : List ℕ) :
    test b (u ++ v) = test b u ++ test (after b u) v := by
  induction u generalizing b <;> simp [test, after, *]

theorem flank_append (b : Bool) (u v : List ℕ) :
    flank b (u ++ v) = flank b u ++ test (after b u) v := by
  simp [flank, test_append]

theorem flank_cons (b : Bool) (n : ℕ) (c : List ℕ) :
    flank (!b) (n :: c) = (test (!b) [n]).reverse ++ flank b c := by
  simp [flank, test]
  simpa only [List.cons_append, List.append_assoc, List.nil_append] using
    congrArg (· ++ b :: test b c)
      (List.replicate_succ (a := !b) (n := n) |>.symm.trans List.replicate_succ')

theorem after_reverse (b : Bool) (u : List ℕ) : after (after b u) u.reverse = b := by
  induction u generalizing b with
  | nil => rfl
  | cons n u ih => simp [after, after_append, ih]

theorem flank_prepend (b : Bool) (u c : List ℕ) :
    flank (after b u) (u.reverse ++ c) = (test (!b) u).reverse ++ flank b c := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u n ih =>
    rw [after_append, test_append, after_not, List.reverse_append, List.reverse_append]
    simp only [after, List.reverse_singleton, List.cons_append, List.nil_append]
    rw [flank_cons, ih, List.append_assoc]

theorem flank_suffix (b : Bool) (c : List ℕ) :
    ∃ x, flank b c = x ++ [!(after b c), after b c] := by
  induction c generalizing b with
  | nil => exact ⟨[], rfl⟩
  | cons n c ih =>
    obtain ⟨x, hx⟩ := ih (!b)
    have he := flank_cons (!b) n c
    rw [Bool.not_not, hx, ← List.append_assoc] at he
    exact ⟨_, he⟩

noncomputable def intensity (μ : StationaryLaw) := μ [true, false] + μ [false, true]

noncomputable def palm (μ : StationaryLaw) (b : Bool) (c : List ℕ) : ℝ :=
  μ (flank b c) / intensity μ

theorem palm_total {μ : StationaryLaw} (h : 0 < intensity μ) :
    palm μ false [] + palm μ true [] = 1 :=
  (add_div _ _ _).symm.trans (div_self h.ne')

private theorem no_last_switch (μ : StationaryLaw) (b : Bool) :
    Tendsto (fun n => μ ([!b, b] ++ List.replicate n b)) atTop (𝓝 0) := by
  let a (n : ℕ) := μ (b :: List.replicate n b)
  have h (n : ℕ) : μ ([!b, b] ++ List.replicate n b) = a n - a (n + 1) := by
    apply eq_sub_iff_add_eq.mpr
    simp only [a, List.replicate_succ, List.cons_append, List.nil_append]
    cases b
    · exact (add_comm _ _).trans (μ.left _)
    · exact μ.left _
  have ha : Antitone a := antitone_nat_of_succ_le fun n =>
    sub_nonneg.mp ((h n) ▸ μ.nonneg ([!b, b] ++ List.replicate n b))
  have ht := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n, rfl⟩; exact μ.nonneg _⟩
  simpa only [Function.comp_def, sub_self, h] using ht.sub (ht.comp (tendsto_add_atTop_nat 1))

private theorem close_run (μ : StationaryLaw) (a : Bool) (p : Word)
    (hp : ∃ x, p = x ++ [!a, a]) : HasSum (fun n => μ (p ++ test a [n])) (μ p) := by
  let tail (n : ℕ) := μ (p ++ List.replicate n a)
  have ht : Tendsto tail atTop (𝓝 0) := by
    obtain ⟨x, hx⟩ := hp
    refine squeeze_zero (fun _ => μ.nonneg _) (fun n => ?_) (no_last_switch μ a)
    dsimp only [tail]
    rw [hx, List.append_assoc]
    exact μ.append_le_right _ _
  have step (n : ℕ) : μ (p ++ test a [n]) + tail (n+1) = tail n := by
    change μ (p ++ (List.replicate n a ++ [!a])) + _ = _
    dsimp only [tail]
    rw [List.replicate_succ', ← List.append_assoc, ← List.append_assoc]
    cases a
    · exact (add_comm _ _).trans (μ.right _)
    · exact μ.right _
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => μ.nonneg _)]
  have e (N : ℕ) : (∑ n ∈ range N, μ (p ++ test a [n])) = μ p - tail N := by
    induction N with
    | zero => simp [tail]
    | succ n ih => rw [sum_range_succ, ih]; linarith [step n]
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := μ p)).sub ht

/-- The infinite sum over all possible next lengths loses no mass. The
switch witness, not an assumption excluding constant components, is key. -/
theorem extend (μ : StationaryLaw) (b : Bool) (c : List ℕ) :
    HasSum (fun n => μ (flank b (c ++ [n]))) (μ (flank b c)) := by
  simp_rw [flank_append]
  exact close_run μ _ _ (flank_suffix b c)

theorem palm_right (μ : StationaryLaw) (b : Bool) (c : List ℕ) :
    HasSum (fun n => palm μ b (c ++ [n])) (palm μ b c) :=
  (extend μ b c).div_const _

theorem palm_left (μ : StationaryLaw) (b : Bool) (c : List ℕ) :
    HasSum (fun n => palm μ (!b) (n :: c)) (palm μ b c) := by
  let ν : StationaryLaw := {
    mass := fun x => μ x.reverse
    nonneg := fun _ => μ.nonneg _
    empty := μ.empty
    left := fun x => by simpa only [List.reverse_cons] using μ.right x.reverse
    right := fun x => by simpa using μ.left x.reverse }
  have hp : ∃ x, (flank b c).reverse = x ++ [!(!b), !b] :=
    ⟨(test b c).reverse, by simp [flank]⟩
  have h := close_run ν (!b) _ hp
  simp only [ν, List.reverse_append, List.reverse_reverse, ← flank_cons] at h
  exact h.div_const _

theorem supported_context {μ : StationaryLaw} (h : 0 < intensity μ) (k : ℕ) :
    ∃ b c, c.length = k ∧ 0 < μ (flank b c) := by
  induction k with
  | zero =>
    by_cases h0 : 0 < μ [true, false]
    · exact ⟨false, [], rfl, h0⟩
    · exact ⟨true, [], rfl, show 0 < μ [false, true] by unfold intensity at h; linarith⟩
  | succ k ih =>
    obtain ⟨b, c, hc, hp⟩ := ih
    have hn : ∃ n, 0 < μ (flank b (c ++ [n])) := by
      by_contra! hzero
      have he : (fun n => μ (flank b (c ++ [n]))) = 0 :=
        funext fun n => le_antisymm (hzero n) (μ.nonneg _)
      have hs := extend μ b c
      rw [he] at hs
      exact hp.ne' (hs.unique hasSum_zero)
    obtain ⟨n, hn⟩ := hn
    exact ⟨b, c ++ [n], by simp [hc], hn⟩

theorem constant_of_no_switch {μ : StationaryLaw} (h : ¬ 0 < intensity μ) :
    μ.MarkovOrderLE 1 := by
  have hs (b : Bool) : μ [b, !b] = 0 := by
    unfold intensity at h
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;>
      linarith [μ.nonneg [true, false], μ.nonneg [false, true]]
  have same (x : Word) (b : Bool) : μ (x ++ [b] ++ [b]) = μ (x ++ [b]) := by
    have he := μ.append_eq_zero_of_right (hs b) x
    have hr := μ.right (x ++ [b])
    cases b <;> simp at he hr ⊢ <;> linarith
  intro x t ht a
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ht
  by_cases hab : a = b
  · subst a
    rw [same, show μ ([b] ++ [b]) = μ [b] from same [] b]
  have he : a = !b := by cases a <;> cases b <;> simp_all
  rw [he, List.append_assoc]
  change μ (x ++ [b, !b]) * μ [b] = μ (x ++ [b]) * μ [b, !b]
  rw [μ.append_eq_zero_of_right (hs b), hs, zero_mul, mul_zero]

abbrev Table := List ℕ → ℝ

noncomputable def readBit (b a : Bool) : Table →ₗ[ℝ] Table where
  toFun g u := if a = b then match u with
    | [] => g [] - g [0]
    | n :: v => g ((n + 1) :: v)
    else g (0 :: u)
  map_add' g h := by
    funext u
    by_cases he : a = b <;> cases u <;> simp [he]
    ring
  map_smul' r g := by
    funext u
    by_cases he : a = b <;> cases u <;> simp [he, mul_sub]

noncomputable def decode : Bool → Word → Table →ₗ[ℝ] ℝ
  | _, [] => LinearMap.proj []
  | b, a :: y => (decode a y).comp (readBit b a)

theorem decode_exact (b : Bool) (y : Word) (f : Word → ℝ)
    (hf : ∀ t, f (t ++ [false]) + f (t ++ [true]) = f t) :
    decode b y (fun v => f (test b v)) = f y := by
  induction y generalizing f b with
  | nil => rw [decode]; rfl
  | cons a y ih =>
    have step : readBit b a (fun v => f (test b v)) = fun v => f (a :: test a v) := by
      funext v
      have h0 := hf []
      simp only [List.nil_append] at h0
      cases a <;> cases b <;> cases v <;>
        simp [readBit, test, List.replicate_succ] <;> linarith
    rw [decode, LinearMap.comp_apply, step]
    exact ih a (fun t => f (a :: t)) fun t => hf (a :: t)

private theorem decode_sum {S : ℕ} (b : Bool) (y : Word) (L : Fin S → Table) (r : Fin S → ℝ) :
    decode b y (fun u => ∑ i, r i * L i u) = ∑ i, r i * decode b y (L i) := by
  rw [show (fun u => ∑ i, r i * L i u) = ∑ i, r i • L i by ext; simp, map_sum]
  simp

/-- A factorization for complete runs suffices, even when the two bit
histories end in the middle of arbitrarily long runs. -/
theorem rank_of_run_tests {μ : StationaryLaw} {S : ℕ} (b : Bool) (c : List ℕ)
    (L R : Fin S → Table)
    (h : ∀ u v, μ ((test (!b) u).reverse ++ flank b c ++ test (after b c) v) =
      ∑ i, L i u * R i v) : RankLE (markerHankel μ (flank b c)) S := by
  rw [← Fintype.card_fin S]
  refine rankLE_of_factorization (fun x i => decode (!b) x.reverse (L i))
    (fun i y => decode (after b c) y (R i)) ?_
  intro x y
  have left (v : List ℕ) :
      μ (x ++ flank b c ++ test (after b c) v) = ∑ i, decode (!b) x.reverse (L i) * R i v := by
    have e := decode_exact (!b) x.reverse
      (fun t => μ (t.reverse ++ flank b c ++ test (after b c) v)) (fun t => by
        simp only [List.reverse_append, List.reverse_singleton, List.nil_append,
          List.cons_append, μ.left])
    rw [List.reverse_reverse] at e
    simp only [h, mul_comm _ (R _ v)] at e ⊢
    rw [← e, decode_sum]
  have e := decode_exact (after b c) y (fun t => μ (x ++ flank b c ++ t))
    (fun t => by rw [← List.append_assoc, ← List.append_assoc, μ.right])
  simp only [left] at e
  rw [decode_sum] at e
  exact e.symm

end Runs

open Runs

/-- `state b h` splits the intensity of the given exact colored run history
over the labels at its final cut. The next length and new label are selected
jointly from the *last* `k` lengths, next color and current label. -/
structure RunLengthMarkov (μ : StationaryLaw) (k S : ℕ) where
  state : Bool → List ℕ → Fin S → ℝ
  kernel : Bool → List ℕ → ℕ → Matrix (Fin S) (Fin S) ℝ
  state_nonneg : ∀ b h i, 0 ≤ state b h i
  kernel_nonneg : ∀ b h n i j, 0 ≤ kernel b h n i j
  stochastic : ∀ b h i, h.length = k → HasSum (fun n => ∑ j, kernel b h n i j) 1
  observe : ∀ b h, ∑ i, state b h i = μ (flank b h)
  step : ∀ b h n, k ≤ h.length → state b (h ++ [n]) =
    state b h ᵥ* kernel (after b h) (h.drop (h.length - k)) n

namespace RunLengthMarkov

variable {μ : StationaryLaw} {k S : ℕ} (H : RunLengthMarkov μ k S)

include H

theorem continuation (b : Bool) (c : List ℕ) (hc : k ≤ c.length) (v : List ℕ) :
    ∃ r : Fin S → ℝ, ∀ a h, after a h = b →
      μ (flank a ((h ++ c) ++ v)) = H.state a (h ++ c) ⬝ᵥ r := by
  induction v generalizing c with
  | nil =>
    refine ⟨1, fun a h _ => ?_⟩
    simp [dotProduct_one, H.observe]
  | cons n v ih =>
    obtain ⟨r, hr⟩ := ih (c ++ [n]) (by simp; omega)
    refine ⟨H.kernel (after b c) (c.drop (c.length - k)) n *ᵥ r, fun a h ha => ?_⟩
    have eq := hr a h ha
    rw [← List.append_assoc h, H.step a (h ++ c) n (by simp; omega),
      after_append, ha, List.length_append, Nat.add_sub_assoc hc, ← List.drop_drop, List.drop_left,
      ← dotProduct_mulVec] at eq
    simpa only [List.append_assoc, List.singleton_append] using eq

theorem marker_rank_le (b : Bool) (c : List ℕ) (hc : k ≤ c.length) :
    RankLE (markerHankel μ (flank b c)) S := by
  choose r hr using H.continuation b c hc
  refine rank_of_run_tests b c (fun i u => H.state (after b u) (u.reverse ++ c) i)
    (fun i v => r v i) ?_
  intro u v
  have he := hr v _ _ (after_reverse b u)
  rw [flank_append, after_append, after_reverse, flank_prepend] at he
  exact he

end RunLengthMarkov

/-- The structural reduction is independent of the channel parameter. Its
premise concerns every supported marker, not just the empty marker. -/
theorem part1_reduction {μ : StationaryLaw}
    (h : ∀ z, 0 < μ z → InfiniteRank (markerHankel μ z)) :
    InfiniteRank (hankel μ) ∧ (∀ k, ¬ μ.MarkovOrderLE k) ∧
      (∀ S (H : HiddenMarkov S), μ ≠ H.law) ∧
      (∀ k S, ¬ Nonempty (RunLengthMarkov μ k S)) := by
  have h0 := h [] (by rw [μ.empty]; exact zero_lt_one)
  have hb (k : ℕ) (hk : μ.MarkovOrderLE k) := h0 _ (hk.marker_rank_le [])
  refine ⟨by simpa using h0, hb, ?_, ?_⟩
  · rintro S H rfl
    exact h0 S (H.marker_rank_le [])
  · rintro k S ⟨H⟩
    have hpos : 0 < intensity μ := by
      by_contra hn
      exact hb 1 (constant_of_no_switch hn)
    obtain ⟨b, c, hc, hp⟩ := supported_context hpos k
    exact h _ hp S (H.marker_rank_le b c hc.ge)

end DeletionCapacity.Structural
