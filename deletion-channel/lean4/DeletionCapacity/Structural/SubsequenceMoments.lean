module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Subsequence counts in a geometric deletion gap

Words are in chronological order. Stationarity is stated on cylinders, without
requiring a choice of sample space. The two counts below distinguish arbitrary
embeddings from embeddings ending at the last raw site.
-/

@[expose] public section

namespace DeletionCapacity.Structural

open Finset Filter Topology Module

set_option autoImplicit false

abbrev Word := List Bool

def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (words n).image (false :: ·) ∪ (words n).image (true :: ·)

@[simp] theorem mem_words {w : Word} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem sum_words_succ {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Word → A) :
    ∑ w ∈ words (n + 1), f w = ∑ w ∈ words n, (f (false :: w) + f (true :: w)) := by
  rw [words, sum_union, sum_image, sum_image, sum_add_distrib]
  · intro a _ b _ h
    exact (List.cons.inj h).2
  · intro a _ b _ h
    exact (List.cons.inj h).2
  · rw [disjoint_left]
    simp

@[simp] theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simpa [ih, pow_succ] using sum_words_succ n (fun _ => (1 : ℕ))

theorem sum_words_add {A : Type*} [AddCommMonoid A] (m n : ℕ) (f : Word → A) :
    ∑ w ∈ words (m + n), f w = ∑ x ∈ words m, ∑ y ∈ words n, f (x ++ y) := by
  induction m generalizing f with
  | zero => simp [words]
  | succ m ih =>
    rw [Nat.succ_add, sum_words_succ, ih, sum_words_succ]
    simp only [List.cons_append, sum_add_distrib]

theorem sum_words_snoc {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Word → A) :
    ∑ w ∈ words (n + 1), f w =
      ∑ w ∈ words n, (f (w ++ [false]) + f (w ++ [true])) := by
  rw [sum_words_add]
  simp only [sum_words_succ, show words 0 = {[]} from rfl, sum_singleton]

@[ext] structure StationaryLaw where
  mass : Word → ℝ
  nonneg : ∀ w, 0 ≤ mass w
  empty : mass [] = 1
  left : ∀ w, mass (false :: w) + mass (true :: w) = mass w
  right : ∀ w, mass (w ++ [false]) + mass (w ++ [true]) = mass w

instance : CoeFun StationaryLaw (fun _ => Word → ℝ) := ⟨StationaryLaw.mass⟩

namespace StationaryLaw

variable (μ : StationaryLaw)

theorem sum_prefix (n : ℕ) (w : Word) : ∑ x ∈ words n, μ (x ++ w) = μ w := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp only [sum_words_succ, List.cons_append, μ.left, ih]

theorem sum_suffix (n : ℕ) (w : Word) : ∑ x ∈ words n, μ (w ++ x) = μ w := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp only [sum_words_snoc, ← List.append_assoc, μ.right, ih]

theorem total (n : ℕ) : ∑ x ∈ words n, μ x = 1 := by
  simpa [μ.empty] using μ.sum_prefix n []

noncomputable def mean (n : ℕ) : (Word → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x ∈ words n, μ x * f x
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by simp [mul_sum, mul_left_comm]

theorem mean_apply (n : ℕ) (f : Word → ℝ) :
    μ.mean n f = ∑ x ∈ words n, μ x * f x := rfl

@[simp] theorem mean_zero (f : Word → ℝ) : μ.mean 0 f = f [] := by
  simp [mean_apply, words, μ.empty]

theorem mean_nonneg (n : ℕ) {f : Word → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.mean n f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (hf x)

theorem mean_le (n : ℕ) {f : Word → ℝ} {c : ℝ}
    (h : ∀ x : Word, x.length = n → f x ≤ c) : μ.mean n f ≤ c := by
  calc
    μ.mean n f ≤ ∑ x ∈ words n, μ x * c :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (mem_words.mp hx)) (μ.nonneg x)
    _ = c := by rw [← sum_mul, μ.total, one_mul]

theorem mean_cons (n : ℕ) {f g : Word → ℝ} (h : ∀ a x, f (a :: x) = g x) :
    μ.mean (n + 1) f = μ.mean n g := by
  simp only [mean_apply, sum_words_succ, h, ← add_mul, μ.left]

theorem mean_snoc (n : ℕ) {f g : Word → ℝ} (h : ∀ x a, f (x ++ [a]) = g x) :
    μ.mean (n + 1) f = μ.mean n g := by
  simp only [mean_apply, sum_words_snoc, h, ← add_mul, μ.right]

end StationaryLaw

/-- Skip the first site, or use it exactly once if its color matches. -/
def embeddings : Word → Word → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: w, b :: x => embeddings (a :: w) x + if a = b then embeddings w x else 0

theorem embeddings_le_choose (w x : Word) :
    embeddings w x ≤ x.length.choose w.length := by
  induction x generalizing w with
  | nil => cases w <;> simp [embeddings]
  | cons b x ih =>
    cases w with
    | nil => simp [embeddings]
    | cons a w =>
      simp only [embeddings, List.length_cons, Nat.choose_succ_succ]
      rw [add_comm (x.length.choose w.length)]
      exact Nat.add_le_add (ih _) (by split; exact ih w; exact Nat.zero_le _)

theorem embeddings_short {w x : Word} (h : x.length < w.length) : embeddings w x = 0 :=
  Nat.eq_zero_of_le_zero ((embeddings_le_choose w x).trans_eq (Nat.choose_eq_zero_of_lt h))

theorem embeddings_diagonal {w x : Word} (h : x.length = w.length) :
    embeddings w x = if w = x then 1 else 0 := by
  induction x generalizing w with
  | nil => cases w <;> simp_all [embeddings]
  | cons b x ih =>
    cases w with
    | nil => simp at h
    | cons a w =>
      have he : x.length = w.length := Nat.succ.inj h
      rw [embeddings, embeddings_short (by simp [he]), ih he]
      by_cases ha : a = b <;> simp [ha]

/-- The empty selector stops at time zero, not at arbitrary positive times. -/
def endEmbeddings : Word → Word → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: w, b :: x => endEmbeddings (a :: w) x + if a = b then endEmbeddings w x else 0

theorem endEmbeddings_nil (w : Word) : endEmbeddings w [] = embeddings w [] := by
  cases w <;> rfl

theorem endEmbeddings_snoc (w x : Word) (a b : Bool) :
    endEmbeddings (w ++ [a]) (x ++ [b]) = if a = b then embeddings w x else 0 := by
  induction x generalizing w with
  | nil =>
    cases w with
    | nil => simp [endEmbeddings, embeddings]
    | cons c w => cases w <;> simp [endEmbeddings, embeddings]
  | cons c x ih =>
    cases w with
    | nil =>
      have h := ih []
      cases x <;> simp_all [endEmbeddings, embeddings]
    | cons e w =>
      have h := ih (e :: w)
      rw [List.cons_append] at h
      rw [List.cons_append, List.cons_append, endEmbeddings, h, ih w, embeddings]
      by_cases h : a = b <;> simp [h]

theorem embeddings_snoc (w x : Word) (a : Bool) :
    embeddings w (x ++ [a]) = embeddings w x + endEmbeddings w (x ++ [a]) := by
  induction x generalizing w with
  | nil => cases w <;> simp [embeddings, endEmbeddings, endEmbeddings_nil]
  | cons b x ih =>
    cases w with
    | nil => simp [embeddings, endEmbeddings]
    | cons c w =>
      rw [List.cons_append, embeddings, endEmbeddings, embeddings, ih, ih]
      split <;> omega

theorem endEmbeddings_le (w x : Word) : endEmbeddings w x ≤ embeddings w x := by
  induction x using List.reverseRecOn with
  | nil => cases w <;> simp [endEmbeddings, embeddings]
  | append_singleton x a _ => rw [embeddings_snoc]; omega

theorem endEmbeddings_short {w x : Word} (h : x.length < w.length) :
    endEmbeddings w x = 0 :=
  Nat.eq_zero_of_le_zero ((endEmbeddings_le w x).trans_eq (embeddings_short h))

/-- Each union site belongs to the first embedding, the second, or both.
Repeated words in this list carry the multiplicity of the corresponding covers. -/
def infiltrate : Word → Word → List Word
  | [], v => [v]
  | u :: us, [] => [u :: us]
  | a :: u, b :: v =>
      (infiltrate u (b :: v)).map (a :: ·) ++
      (infiltrate (a :: u) v).map (b :: ·) ++
      if a = b then (infiltrate u v).map (a :: ·) else []
termination_by u v => u.length + v.length
decreasing_by all_goals simp <;> omega

theorem infiltrate_length {u v w : Word} (h : w ∈ infiltrate u v) :
    w.length ≤ u.length + v.length := by
  induction u generalizing v w with
  | nil => simp [infiltrate] at h; simp [h]
  | cons a u iu =>
    induction v generalizing w with
    | nil => simp [infiltrate] at h; simp [h]
    | cons b v iv =>
      rw [infiltrate] at h
      simp only [List.mem_append, List.mem_map] at h
      rcases h with ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | h)
      · simpa [Nat.add_right_comm] using Nat.succ_le_succ (iu hz)
      · simpa [← Nat.add_assoc] using Nat.succ_le_succ (iv hz)
      · split at h
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          have := iu hz
          simp only [List.length_cons]
          omega
        · contradiction

def countSum (l : List Word) (x : Word) : ℕ := (l.map (embeddings · x)).sum

private theorem countSum_append (l l' : List Word) (x : Word) :
    countSum (l ++ l') x = countSum l x + countSum l' x := by simp [countSum]

private theorem countSum_prepend (l : List Word) (a b : Bool) (x : Word) :
    countSum (l.map (a :: ·)) (b :: x) =
      countSum (l.map (a :: ·)) x + if a = b then countSum l x else 0 := by
  by_cases h : a = b <;> simp [countSum, Function.comp_def, embeddings, h, List.sum_map_add]

private theorem countSum_prepend_nil (l : List Word) (a : Bool) :
    countSum (l.map (a :: ·)) [] = 0 := by
  induction l <;> simp_all [countSum, embeddings]

theorem infiltration_product (u v x : Word) :
    countSum (infiltrate u v) x = embeddings u x * embeddings v x := by
  induction x generalizing u v with
  | nil =>
    cases u with
    | nil => simp [infiltrate, countSum, embeddings]
    | cons a u =>
      cases v with
      | nil => simp [infiltrate, countSum, embeddings]
      | cons b v =>
        rw [infiltrate]
        split <;> simp only [countSum_append, countSum_prepend_nil, embeddings]
        rfl
  | cons c x ih =>
    cases u with
    | nil => simp [infiltrate, countSum, embeddings]
    | cons a u =>
      cases v with
      | nil => simp [infiltrate, countSum, embeddings]
      | cons b v =>
        have h := ih (a :: u) (b :: v)
        rw [infiltrate] at h ⊢
        simp only [embeddings, add_mul, mul_add, ← h]
        cases a <;> cases b <;> cases c <;>
          simp [countSum_append, countSum_prepend, ih] <;> ring

private def refinements (m : ℕ) (w x : Word) : ℕ :=
  ∑ z ∈ words m, embeddings w z * embeddings z x

private theorem refinements_self (w x : Word) :
    refinements w.length w x = embeddings w x := by
  unfold refinements
  rw [sum_eq_single_of_mem w (mem_words.mpr rfl)]
  · simp [embeddings_diagonal (w := w) (x := w) rfl]
  · intro v hv hne
    simp [embeddings_diagonal (mem_words.mp hv), Ne.symm hne]

private theorem refinements_cons (m : ℕ) (w x : Word) (b : Bool) :
    refinements (m + 1) w (b :: x) = refinements (m + 1) w x +
      ∑ z ∈ words m, embeddings w (b :: z) * embeddings z x := by
  simp only [refinements, sum_words_succ, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  cases b <;> simp [embeddings] <;> ring

/-- Count intermediate subsequences by first choosing the marked sites and
then `i` additional sites. This is the binomial-basis change for the local tests. -/
theorem extra_sites (w x : Word) (i : ℕ) :
    ∑ z ∈ words (w.length + i), embeddings w z * embeddings z x =
      embeddings w x * (x.length - w.length).choose i := by
  change refinements _ _ _ = _
  induction x generalizing w i with
  | nil =>
    cases i with
    | zero => simp [refinements_self]
    | succ i =>
      rw [refinements, sum_eq_zero]
      · simp
      · intro z hz
        rw [embeddings_short (w := z) (x := []) (by simp [mem_words.mp hz]), mul_zero]
  | cons b x ih =>
    cases i with
    | zero => simp [refinements_self]
    | succ i =>
      rw [Nat.add_succ, refinements_cons, Nat.add_assoc, ih]
      cases w with
      | nil =>
        have h := ih [] i
        simp [refinements, embeddings] at h
        simp [embeddings, h, Nat.choose_succ_succ, add_comm]
      | cons a w =>
        have he :
            (∑ z ∈ words ((a :: w).length + i), embeddings (a :: w) (b :: z) * embeddings z x) =
              refinements ((a :: w).length + i) (a :: w) x +
                if a = b then refinements (w.length + (i + 1)) w x else 0 := by
          by_cases h : a = b <;>
            simp [refinements, embeddings, h, add_mul, sum_add_distrib, Nat.succ_add, Nat.add_assoc]
        rw [he, ih, ih, embeddings]
        have hc : embeddings (a :: w) x * (x.length + 1 - (a :: w).length).choose (i + 1) =
            embeddings (a :: w) x * (x.length - (a :: w).length).choose (i + 1) +
            embeddings (a :: w) x * (x.length - (a :: w).length).choose i := by
          by_cases h : x.length < (a :: w).length
          · simp [embeddings_short h]
          · rw [show x.length + 1 - (a :: w).length =
                (x.length - (a :: w).length) + 1 by omega, Nat.choose_succ_succ, mul_add, add_comm]
        rw [show (b :: x).length = x.length + 1 from rfl, add_mul, hc]
        split <;> simp [Nat.succ_sub_succ_eq_sub, add_assoc]

theorem sum_embeddings (x : Word) (k : ℕ) :
    ∑ w ∈ words k, embeddings w x = x.length.choose k := by
  simpa [embeddings] using extra_sites [] x k

theorem length_counts (x : Word) : embeddings [false] x + embeddings [true] x = x.length := by
  have h := sum_embeddings x 1
  rw [sum_words_succ] at h
  simpa [words] using h

noncomputable def subseq (w x : Word) : ℝ := embeddings w x

theorem StationaryLaw.mean_subseq_le (μ : StationaryLaw) (w : Word) (n : ℕ) :
    μ.mean n (subseq w) ≤ (n : ℝ) ^ w.length := by
  apply μ.mean_le
  intro x hx
  rw [← hx, subseq]
  exact_mod_cast (embeddings_le_choose w x).trans (Nat.choose_le_pow _ _)

theorem StationaryLaw.mean_subseq_short (μ : StationaryLaw) (w : Word) {n : ℕ}
    (h : n < w.length) : μ.mean n (subseq w) = 0 := by
  apply sum_eq_zero
  intro x hx
  simp [subseq, embeddings_short (w := w) (x := x) (by rw [mem_words.mp hx]; exact h)]

theorem StationaryLaw.mean_subseq_self (μ : StationaryLaw) (w : Word) :
    μ.mean w.length (subseq w) = μ w := by
  rw [mean_apply, sum_eq_single_of_mem w (mem_words.mpr rfl)]
  · simp [subseq, embeddings_diagonal (w := w) (x := w) rfl]
  · intro v hv hne
    simp [subseq, embeddings_diagonal (mem_words.mp hv), Ne.symm hne]

theorem subseq_linearIndependent : LinearIndependent ℝ subseq := by
  rw [linearIndependent_iff']
  intro s c hs w hw
  suffices ∀ n, ∀ v ∈ s, v.length = n → c v = 0 from this w.length w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hn
    have he := congrFun hs v
    rw [Finset.sum_apply, sum_eq_single_of_mem v hv] at he
    · simpa [subseq, embeddings_diagonal (w := v) (x := v) rfl] using he
    intro u hu huv
    simp only [Pi.smul_apply, smul_eq_mul, subseq]
    rcases lt_trichotomy u.length v.length with h | h | h
    · rw [ih u.length (by omega) u hu rfl, zero_mul]
    · simp [embeddings_diagonal h.symm, huv]
    · simp [embeddings_short h]

noncomputable abbrev WordPolys := Submodule.span ℝ (Set.range subseq)

noncomputable def subseqBasis : Basis Word ℝ WordPolys := Basis.span subseq_linearIndependent

@[simp] theorem coe_subseqBasis (w : Word) : (subseqBasis w : Word → ℝ) = subseq w := by
  rw [subseqBasis, Basis.span_apply]

theorem subseq_mem (w : Word) : subseq w ∈ WordPolys := Submodule.subset_span ⟨w, rfl⟩

private theorem countSum_mem (l : List Word) : (fun x => (countSum l x : ℝ)) ∈ WordPolys := by
  induction l with
  | nil =>
    have h : (fun x => (countSum [] x : ℝ)) = (0 : Word → ℝ) := by
      funext x
      simp [countSum]
    rw [h]
    exact WordPolys.zero_mem
  | cons w l ih =>
    convert WordPolys.add_mem (subseq_mem w) ih using 1
    ext x
    simp [countSum, subseq]

theorem subseq_mul_mem (u v : Word) : subseq u * subseq v ∈ WordPolys := by
  convert countSum_mem (infiltrate u v) using 1
  ext x
  simp [infiltration_product, subseq]

theorem wordPolys_mul {f g : Word → ℝ} (hf : f ∈ WordPolys) (hg : g ∈ WordPolys) :
    f * g ∈ WordPolys := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨v, rfl⟩ := h; exact subseq_mul_mem u v
    | zero => rw [mul_zero]; exact WordPolys.zero_mem
    | add _ _ _ _ ih ig => rw [mul_add]; exact WordPolys.add_mem ih ig
    | smul a _ _ ih => rw [mul_smul_comm]; exact WordPolys.smul_mem a ih
  | zero => rw [zero_mul]; exact WordPolys.zero_mem
  | add _ _ _ _ ih ig => rw [add_mul]; exact WordPolys.add_mem ih ig
  | smul a _ _ ih => rw [smul_mul_assoc]; exact WordPolys.smul_mem a ih

theorem wordPolys_one : (1 : Word → ℝ) ∈ WordPolys := by
  have h : subseq [] = 1 := by ext; simp [subseq, embeddings]
  rw [← h]
  exact subseq_mem []

theorem wordPolys_pow {f : Word → ℝ} (hf : f ∈ WordPolys) (n : ℕ) : f ^ n ∈ WordPolys := by
  induction n with
  | zero => rw [pow_zero]; exact wordPolys_one
  | succ n ih => rw [pow_succ]; exact wordPolys_mul ih hf

theorem shifted_length_mem (k : ℕ) :
    (fun x : Word => (x.length : ℝ) - k) ∈ WordPolys := by
  convert WordPolys.sub_mem (WordPolys.add_mem (subseq_mem [false]) (subseq_mem [true]))
    (WordPolys.smul_mem (k : ℝ) wordPolys_one) using 1
  ext x
  simp [subseq, ← Nat.cast_add, length_counts]

theorem poly_shift_mem (p : Polynomial ℝ) (k : ℕ) :
    (fun x : Word => p.eval ((x.length : ℝ) - k)) ∈ WordPolys := by
  induction p using Polynomial.induction_on' with
  | add p q ih iq =>
    simp only [Polynomial.eval_add]
    exact WordPolys.add_mem ih iq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact WordPolys.smul_mem a (wordPolys_pow (shifted_length_mem k) n)

structure DeletionRate where
  d : ℝ
  pos : 0 < d
  lt_one : d < 1

namespace DeletionRate

variable (q : DeletionRate)

noncomputable abbrev s : ℝ := 1 - q.d

noncomputable abbrev r : ℝ := q.d / q.s

theorem s_pos : 0 < q.s := sub_pos.mpr q.lt_one

theorem r_pos : 0 < q.r := div_pos q.pos q.s_pos

theorem r_mul_s : q.r * q.s = q.d := div_mul_cancel₀ _ q.s_pos.ne'

theorem norm_d : ‖q.d‖ < 1 := by rw [Real.norm_of_nonneg q.pos.le]; exact q.lt_one

/-- Probability of stopping exactly at the end of `x` with retained text `w`. -/
noncomputable def selector (w x : Word) : ℝ :=
  q.s ^ w.length * q.d ^ (x.length - w.length) * endEmbeddings w x

theorem selector_nonneg (w x : Word) : 0 ≤ q.selector w x :=
  mul_nonneg (mul_nonneg (pow_nonneg q.s_pos.le _) (pow_nonneg q.pos.le _)) (Nat.cast_nonneg _)

@[simp] theorem selector_nil_nil : q.selector [] [] = 1 := by simp [selector, endEmbeddings]

@[simp] theorem selector_nil_cons (b : Bool) (x : Word) : q.selector [] (b :: x) = 0 := by
  simp [selector, endEmbeddings]

@[simp] theorem selector_cons_nil (a : Bool) (w : Word) : q.selector (a :: w) [] = 0 := by
  simp [selector, endEmbeddings]

theorem scale_selector (w x : Word) :
    q.r ^ w.length * q.selector w x = q.d ^ x.length * endEmbeddings w x := by
  by_cases h : w.length ≤ x.length
  · rw [selector, ← mul_assoc, ← mul_assoc, ← mul_pow, q.r_mul_s, ← pow_add, Nat.add_sub_of_le h]
  · simp [selector, endEmbeddings_short (not_le.mp h)]

theorem selector_cons (a b : Bool) (w x : Word) :
    q.selector (a :: w) (b :: x) =
      q.d * q.selector (a :: w) x + if a = b then q.s * q.selector w x else 0 := by
  apply mul_left_cancel₀ (pow_ne_zero (a :: w).length q.r_pos.ne')
  rw [q.scale_selector, mul_add, mul_left_comm _ q.d, q.scale_selector]
  have he : q.r ^ (a :: w).length * (q.s * q.selector w x) =
      q.d * (q.d ^ x.length * endEmbeddings w x) := by
    rw [List.length_cons, pow_succ, mul_assoc, ← mul_assoc q.r, q.r_mul_s, mul_left_comm,
      q.scale_selector]
  rw [endEmbeddings]
  split
  · rw [he, List.length_cons, pow_succ, Nat.cast_add]
    ring
  · rw [List.length_cons, pow_succ, Nat.cast_add, Nat.cast_zero]
    ring

/-- Negative-binomial clock, including the atom at zero for the empty test. -/
noncomputable def stopTime : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => q.s ^ (k + 1) * q.d ^ (n - k) * n.choose k

theorem stopTime_nonneg (k n : ℕ) : 0 ≤ q.stopTime k n := by
  cases k <;> cases n <;> simp only [stopTime] <;>
    first | exact le_rfl | exact zero_le_one |
      exact mul_nonneg (mul_nonneg (pow_nonneg q.s_pos.le _) (pow_nonneg q.pos.le _))
        (Nat.cast_nonneg _)

theorem selector_le_stopTime (w x : Word) :
    q.selector w x ≤ q.stopTime w.length x.length := by
  induction w using List.reverseRecOn with
  | nil => cases x <;> simp [stopTime]
  | append_singleton w a _ =>
    induction x using List.reverseRecOn with
    | nil => cases w <;> simp [stopTime]
    | append_singleton x b _ =>
      simp only [selector, List.length_append, List.length_singleton, stopTime, Nat.add_sub_add_right]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg q.s_pos.le _) (pow_nonneg q.pos.le _))
      apply Nat.cast_le.mpr
      rw [endEmbeddings_snoc]
      split
      · exact embeddings_le_choose w x
      · exact Nat.zero_le _

theorem hasSum_stopTime (k : ℕ) : HasSum (q.stopTime k) 1 := by
  cases k with
  | zero =>
    rw [← hasSum_nat_add_iff' 1]
    simp [stopTime]
  | succ k =>
    have hz : ∑ i ∈ range (k + 1), q.stopTime (k + 1) i = 0 := by
      apply sum_eq_zero
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have hi' : i < k := Nat.succ_lt_succ_iff.mp (mem_range.mp hi)
        simp [stopTime, Nat.choose_eq_zero_of_lt hi']
    rw [← hasSum_nat_add_iff' (k + 1), hz, sub_zero]
    have ht := (hasSum_choose_mul_geometric_of_norm_lt_one k q.norm_d).mul_left (q.s ^ (k + 1))
    rw [show q.s ^ (k + 1) * (1 / (1 - q.d) ^ (k + 1)) = 1 by
      rw [one_div]; exact mul_inv_cancel₀ (pow_ne_zero _ q.s_pos.ne')] at ht
    refine ht.congr_fun fun i => ?_
    rw [show i + (k + 1) = i + k + 1 by omega, stopTime, Nat.add_sub_cancel]
    ring

/-- A finite trace need only *start* with the requested text. -/
noncomputable def tracePrefix (w x : Word) : ℝ :=
  ∑ i ∈ range (x.length + 1), q.selector w (x.take i)

@[simp] theorem tracePrefix_nil (x : Word) : q.tracePrefix [] x = 1 := by
  cases x with
  | nil => simp [tracePrefix]
  | cons b x =>
    rw [tracePrefix, List.length_cons, sum_range_succ']
    simp

@[simp] theorem tracePrefix_empty (w : Word) : q.tracePrefix w [] = q.selector w [] := by
  simp [tracePrefix]

theorem tracePrefix_cons (a b : Bool) (w x : Word) :
    q.tracePrefix (a :: w) (b :: x) =
      q.d * q.tracePrefix (a :: w) x + if a = b then q.s * q.tracePrefix w x else 0 := by
  rw [tracePrefix, List.length_cons, sum_range_succ']
  by_cases h : a = b <;> simp [tracePrefix, selector_cons, h, sum_add_distrib, mul_sum]

theorem tracePrefix_snoc (w x : Word) (a : Bool) :
    q.tracePrefix w (x ++ [a]) = q.tracePrefix w x + q.selector w (x ++ [a]) := by
  rw [tracePrefix, sum_range_succ, List.take_length, List.length_append]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt_succ (mem_range.mp hi))]

variable (μ : StationaryLaw)

theorem mean_tracePrefix (w : Word) (N : ℕ) :
    μ.mean N (q.tracePrefix w) = ∑ n ∈ range (N + 1), μ.mean n (q.selector w) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := μ.mean_snoc N (f := q.tracePrefix w - q.selector w) (g := q.tracePrefix w)
      (fun x a => by rw [Pi.sub_apply, tracePrefix_snoc, add_sub_cancel_right])
    rw [map_sub, ih] at h
    rw [sum_range_succ, ← h, sub_add_cancel]

noncomputable def gapTerm (f : Word → ℝ) (n : ℕ) : ℝ := q.s * q.d ^ n * μ.mean n f

private theorem mean_difference (w : Word) (n : ℕ) :
    q.d ^ (n + 1) * (μ.mean (n + 1) (subseq w) - μ.mean n (subseq w)) =
      q.r ^ w.length * μ.mean (n + 1) (q.selector w) := by
  let e : Word → ℝ := fun x => endEmbeddings w x
  have h := μ.mean_snoc n (f := subseq w - e) (g := subseq w)
    (fun x a => by simp [e, subseq, embeddings_snoc])
  rw [map_sub] at h
  rw [← h, sub_sub_cancel, StationaryLaw.mean_apply,
    StationaryLaw.mean_apply, mul_sum, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_left_comm, mul_left_comm (q.r ^ _), q.scale_selector, mem_words.mp hx]

/-- Exact finite experiment: the gap is censored at `N`, so its boundary atom
is `d^N`, not `s d^N`. On the right the trace uses exactly `N` raw letters. -/
theorem geometric_gap_finite (w : Word) (N : ℕ) :
    (∑ n ∈ range N, q.gapTerm μ (subseq w) n) + q.d ^ N * μ.mean N (subseq w) =
      q.r ^ w.length * μ.mean N (q.tracePrefix w) := by
  rw [mean_tracePrefix]
  induction N with
  | zero =>
    simp only [sum_range_zero, pow_zero, one_mul, zero_add, sum_range_one, StationaryLaw.mean_zero,
      scale_selector, List.length_nil, endEmbeddings_nil]
    rfl
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ _ (N + 1), mul_add, ← ih, ← mean_difference, gapTerm,
      pow_succ]
    unfold s
    ring

/-- The law of consecutive retained symbols, read after a fixed raw cut. -/
noncomputable def observed (w : Word) : ℝ := ∑' n, μ.mean n (q.selector w)

theorem hasSum_selector (w : Word) :
    HasSum (fun n => μ.mean n (q.selector w)) (q.observed μ w) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => μ.mean_nonneg n (q.selector_nonneg w)) ?_
    (q.hasSum_stopTime w.length).summable
  intro n
  apply μ.mean_le
  intro x hx
  rw [← hx]
  exact q.selector_le_stopTime w x

theorem tendsto_tracePrefix (w : Word) :
    Tendsto (fun n => μ.mean n (q.tracePrefix w)) atTop (𝓝 (q.observed μ w)) := by
  simpa only [Function.comp_def, mean_tracePrefix] using
    (q.hasSum_selector μ w).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem boundary_tends_zero (w : Word) :
    Tendsto (fun n => q.d ^ n * μ.mean n (subseq w)) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg q.pos.le _) (μ.mean_nonneg n fun _ => Nat.cast_nonneg _))
    ?_ (summable_pow_mul_geometric_of_norm_lt_one w.length q.norm_d)
  intro n
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (μ.mean_subseq_le w n) (pow_nonneg q.pos.le _)

theorem geometric_gap (w : Word) :
    HasSum (q.gapTerm μ (subseq w)) (q.r ^ w.length * q.observed μ w) := by
  have hn (n : ℕ) : 0 ≤ q.gapTerm μ (subseq w) n :=
    mul_nonneg (mul_nonneg q.s_pos.le (pow_nonneg q.pos.le _))
      (μ.mean_nonneg n fun _ => Nat.cast_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have ht := ((q.tendsto_tracePrefix μ w).const_mul (q.r ^ w.length)).sub
    (q.boundary_tends_zero μ w)
  rw [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun N => (eq_sub_of_add_eq (q.geometric_gap_finite μ w N)).symm)

private theorem observed_projection (u v w : Word)
    (hu : u.length = w.length + 1) (hv : v.length = w.length + 1)
    (hstep : ∀ n, μ.mean (n + 1) (subseq u + subseq v) =
      μ.mean n (subseq u + subseq v + subseq w)) :
    q.observed μ u + q.observed μ v = q.observed μ w := by
  have h := (q.geometric_gap μ u).add (q.geometric_gap μ v)
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  have h0 (x : Word) (hx : x.length = w.length + 1) : q.gapTerm μ (subseq x) 0 = 0 := by
    simp [gapTerm, subseq, embeddings_short (w := x) (x := []) (by simp [hx])]
  rw [sum_range_one, h0 u hu, h0 v hv, add_zero, sub_zero] at hshift
  have he := hshift.unique (((h.add (q.geometric_gap μ w)).mul_left q.d).congr_fun (by
    intro n
    simp only [gapTerm, ← mul_add, ← map_add, hstep, pow_succ]
    ring))
  rw [hu, hv, pow_succ] at he
  apply mul_left_cancel₀ (mul_ne_zero q.pos.ne' (pow_ne_zero w.length q.r_pos.ne'))
  calc
    _ = (q.r * q.s) * q.r ^ w.length * (q.observed μ u + q.observed μ v) := by rw [q.r_mul_s]
    _ = _ := by unfold s; linarith

theorem observed_empty : q.observed μ [] = 1 := by
  refine tendsto_nhds_unique (q.tendsto_tracePrefix μ []) ?_
  simp [StationaryLaw.mean_apply, μ.total]

theorem observed_left (w : Word) :
    q.observed μ (false :: w) + q.observed μ (true :: w) = q.observed μ w := by
  apply q.observed_projection μ _ _ w rfl rfl
  intro n
  apply μ.mean_cons
  intro b x
  cases b <;> simp [subseq, embeddings] <;> ring

theorem observed_right (w : Word) :
    q.observed μ (w ++ [false]) + q.observed μ (w ++ [true]) = q.observed μ w := by
  apply q.observed_projection μ _ _ w (by simp) (by simp)
  intro n
  apply μ.mean_snoc
  intro x b
  cases b <;> simp [subseq, embeddings_snoc, endEmbeddings_snoc] <;> ring

noncomputable def survivor : StationaryLaw where
  mass := q.observed μ
  nonneg w := (q.hasSum_selector μ w).nonneg fun n => μ.mean_nonneg n (q.selector_nonneg w)
  empty := q.observed_empty μ
  left := q.observed_left μ
  right := q.observed_right μ

def Physical (P : StationaryLaw) : Prop := ∃ ν : StationaryLaw, q.survivor ν = P

/-- Defined on the count algebra for any candidate, not by assuming a raw law. -/
noncomputable def moment (P : StationaryLaw) : WordPolys →ₗ[ℝ] ℝ :=
  subseqBasis.constr ℝ (fun w => q.r ^ w.length * P w)

@[simp] theorem moment_basis (P : StationaryLaw) (w : Word) :
    q.moment P (subseqBasis w) = q.r ^ w.length * P w :=
  subseqBasis.constr_basis ℝ _ w

theorem hasSum_moment (f : WordPolys) :
    HasSum (q.gapTerm μ f) (q.moment (q.survivor μ) f) := by
  have hf : f ∈ Submodule.span ℝ (Set.range subseqBasis) := by simp [subseqBasis.span_eq]
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    rw [moment_basis, coe_subseqBasis]
    exact q.geometric_gap μ w
  | zero =>
    rw [map_zero (q.moment _)]
    exact hasSum_zero.congr_fun fun n => by simp [gapTerm]
  | add f g _ _ ih ig =>
    rw [map_add (q.moment _)]
    exact (ih.add ig).congr_fun fun n => by simp [gapTerm, mul_add]
  | smul a f _ ih =>
    rw [map_smul (q.moment _), smul_eq_mul]
    exact (ih.mul_left a).congr_fun fun n => by simp [gapTerm, mul_left_comm]

theorem moment_nonneg {P : StationaryLaw} (hP : q.Physical P)
    (f : WordPolys) (hf : ∀ x, 0 ≤ (f : Word → ℝ) x) : 0 ≤ q.moment P f := by
  obtain ⟨ν, rfl⟩ := hP
  exact (q.hasSum_moment ν f).nonneg fun n =>
    mul_nonneg (mul_nonneg q.s_pos.le (pow_nonneg q.pos.le _)) (ν.mean_nonneg n hf)

noncomputable def binomialTest (w : Word) (i : ℕ) : WordPolys :=
  ∑ z ∈ words (w.length + i), subseq w z • subseqBasis z

theorem binomialTest_apply (w x : Word) (i : ℕ) :
    (binomialTest w i : Word → ℝ) x = subseq w x * (x.length - w.length).choose i := by
  simp only [binomialTest, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, coe_subseqBasis,
    Pi.smul_apply, smul_eq_mul, subseq, ← Nat.cast_mul, ← Nat.cast_sum, extra_sites]

theorem moment_binomialTest (P : StationaryLaw) (w : Word) (i : ℕ) :
    q.moment P (binomialTest w i) = q.r ^ (w.length + i) * P.mean (w.length + i) (subseq w) := by
  rw [binomialTest, map_sum, StationaryLaw.mean_apply, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [map_smul, smul_eq_mul, moment_basis, mem_words.mp hz]
  ring

noncomputable def localTest (w : Word) (p : Polynomial ℝ) : WordPolys :=
  ⟨fun x => subseq w x * p.eval ((x.length : ℝ) - w.length),
    wordPolys_mul (subseq_mem w) (poly_shift_mem p w.length)⟩

theorem localTest_apply (w x : Word) (p : Polynomial ℝ) :
    (localTest w p : Word → ℝ) x = subseq w x * p.eval ((x.length : ℝ) - w.length) := rfl

theorem physical_square_nonneg {P : StationaryLaw} (hP : q.Physical P)
    (w : Word) (p : Polynomial ℝ) : 0 ≤ q.moment P (localTest w (p ^ 2)) := by
  apply q.moment_nonneg hP
  intro x
  rw [localTest_apply, Polynomial.eval_pow]
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

noncomputable def momentMatrix {ι : Type*} (P : StationaryLaw) (w : Word)
    (p : ι → Polynomial ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => q.moment P (localTest w (p i * p j))

theorem physical_momentMatrix_psd {P : StationaryLaw} (hP : q.Physical P)
    {ι : Type*} [Fintype ι] (w : Word) (p : ι → Polynomial ℝ) :
    (q.momentMatrix P w p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    simp [momentMatrix, mul_comm]
  intro c
  let F := ∑ i, ∑ j, (c i * c j) • localTest w (p i * p j)
  have hf (x : Word) : 0 ≤ (F : Word → ℝ) x := by
    have he : (F : Word → ℝ) x =
        subseq w x * (∑ i, c i * (p i).eval ((x.length : ℝ) - w.length)) ^ 2 := by
      rw [sq, sum_mul_sum]
      simp only [F, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, localTest_apply, Polynomial.eval_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  simpa [F, Matrix.mulVec, dotProduct, momentMatrix, mul_sum, mul_assoc, mul_left_comm, mul_comm]
    using q.moment_nonneg hP F hf

/-! ## Separation of raw laws by survivor cylinders

The binomial tests change the geometric weight from `d` to `d * t`.
Absolute domination only permits a local change. Repeating short steps avoids
evaluating a divergent inverse series at high deletion. -/

private noncomputable def window (u : ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ range m, u ^ i * n.choose i

private theorem window_stable (u : ℝ) {m n : ℕ} (h : n < m) :
    window u m n = (1 + u) ^ n := by
  rw [add_comm, add_pow]
  simp only [window, one_pow, mul_one]
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  simp only [mem_range] at hi
  simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

private theorem window_bound (u : ℝ) (m n : ℕ) : |window u m n| ≤ (1 + |u|) ^ n := by
  calc
    _ ≤ window |u| m n := by
      simpa [window, abs_mul] using abs_sum_le_sum_abs (fun i => u ^ i * n.choose i) (range m)
    _ ≤ _ := by
      by_cases h : n < m
      · exact (window_stable _ h).le
      rw [← window_stable |u| (Nat.lt_succ_self n)]
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intros
      positivity

private noncomputable def reweight (w : Word) (u : ℝ) (m : ℕ) : WordPolys :=
  ∑ i ∈ range m, u ^ i • binomialTest w i

private theorem reweight_apply (w x : Word) (u : ℝ) (m : ℕ) :
    (reweight w u m : Word → ℝ) x = subseq w x * window u m (x.length - w.length) := by
  simp only [reweight, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, binomialTest_apply, window, mul_sum]
  apply sum_congr rfl
  intros
  ring

private theorem gapTerm_reweight (w : Word) (u : ℝ) (m n : ℕ) :
    q.gapTerm μ (reweight w u m) n = q.gapTerm μ (subseq w) n * window u m (n - w.length) := by
  have he : μ.mean n (reweight w u m) = μ.mean n (subseq w) * window u m (n - w.length) := by
    rw [StationaryLaw.mean_apply, StationaryLaw.mean_apply, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [reweight_apply, mem_words.mp hx, mul_assoc]
  rw [gapTerm, gapTerm, he, ← mul_assoc]

private noncomputable def countSeries (w : Word) (v : ℝ) : ℝ :=
  ∑' n : ℕ, v ^ (n - w.length) * μ.mean n (subseq w)

private theorem countSeries_zero (w : Word) : countSeries μ w 0 = μ w := by
  rw [countSeries, tsum_eq_single w.length]
  · simp [μ.mean_subseq_self]
  intro n h
  rcases lt_or_gt_of_ne h with hn | hn
  · rw [μ.mean_subseq_short w hn, mul_zero]
  · rw [zero_pow (by omega : n - w.length ≠ 0), zero_mul]

private theorem scaled_countSeries (w : Word) (t : ℝ) :
    q.s * q.d ^ w.length * countSeries μ w (q.d * t) =
      ∑' n, q.gapTerm μ (subseq w) n * t ^ (n - w.length) := by
  rw [countSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gapTerm]
  by_cases h : n < w.length
  · simp [μ.mean_subseq_short w h]
  have hp : q.d ^ w.length * q.d ^ (n - w.length) = q.d ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [mul_pow, ← hp]
  ring

private theorem countSeries_at_d (w : Word) :
    q.s * q.d ^ w.length * countSeries μ w q.d = q.r ^ w.length * q.survivor μ w := by
  simpa only [mul_one, one_pow, (q.geometric_gap μ w).tsum_eq, survivor] using
    q.scaled_countSeries μ w 1

private theorem reweight_limit (w : Word) (t : ℝ) (ht : q.d * (1 + |t - 1|) < 1) :
    Tendsto (fun m => q.moment (q.survivor μ) (reweight w (t - 1) m)) atTop
      (𝓝 (q.s * q.d ^ w.length * countSeries μ w (q.d * t))) := by
  rw [scaled_countSeries]
  have hn : ‖q.d * (1 + |t - 1|)‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg q.pos.le (by positivity))]
    exact ht
  have hs := (summable_pow_mul_geometric_of_norm_lt_one w.length hn).mul_left q.s
  have hl (n : ℕ) : Tendsto (fun m => q.gapTerm μ (reweight w (t - 1) m) n) atTop
      (𝓝 (q.gapTerm μ (subseq w) n * t ^ (n - w.length))) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    rw [gapTerm_reweight, window_stable _ (show n - w.length < m by omega), add_sub_cancel]
  have hb (m n : ℕ) : ‖q.gapTerm μ (reweight w (t - 1) m) n‖ ≤
      q.s * ((n : ℝ) ^ w.length * (q.d * (1 + |t - 1|)) ^ n) := by
    have hsd := mul_nonneg q.s_pos.le (pow_nonneg q.pos.le n)
    have hm : 0 ≤ μ.mean n (subseq w) := μ.mean_nonneg n fun _ => Nat.cast_nonneg _
    rw [gapTerm_reweight, Real.norm_eq_abs, abs_mul, gapTerm, abs_of_nonneg (mul_nonneg hsd hm)]
    calc
      _ ≤ q.s * q.d ^ n * (n : ℝ) ^ w.length * (1 + |t - 1|) ^ n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (μ.mean_subseq_le w n) hsd) _
          (abs_nonneg _) (mul_nonneg hsd (by positivity))
        exact (window_bound _ _ _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.sub_le _ _))
      _ = _ := by rw [mul_pow]; ring
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun m n => q.gapTerm μ (reweight w (t - 1) m) n)
    (g := fun n => q.gapTerm μ (subseq w) n * t ^ (n - w.length))
    hs hl (Eventually.of_forall hb)
  exact hlim.congr' (Eventually.of_forall fun m => (q.hasSum_moment μ _).tsum_eq)

private theorem countSeries_eq {ν : StationaryLaw} (he : q.survivor μ = q.survivor ν)
    (w : Word) (t : ℝ) (ht : q.d * (1 + |t - 1|) < 1) :
    countSeries μ w (q.d * t) = countSeries ν w (q.d * t) := by
  have h := q.reweight_limit μ w t ht
  rw [he] at h
  exact mul_left_cancel₀ (mul_ne_zero q.s_pos.ne' (pow_ne_zero _ q.pos.ne'))
    (tendsto_nhds_unique h (q.reweight_limit ν w t ht))

theorem survivor_eq_at_lower_deletion {ν : StationaryLaw} (he : q.survivor μ = q.survivor ν)
    (p : DeletionRate) (hp : p.d ≤ q.d) (hstep : q.d - p.d < q.s) :
    p.survivor μ = p.survivor ν := by
  have hd : q.d * (p.d / q.d) = p.d := mul_div_cancel₀ _ q.pos.ne'
  have ht : q.d * (1 + |p.d / q.d - 1|) < 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one q.pos).mpr hp)), mul_add, mul_one, mul_neg,
      mul_sub, hd, mul_one]
    unfold s at hstep
    linarith
  ext w
  have h := q.countSeries_eq μ he w _ ht
  rw [hd] at h
  apply mul_left_cancel₀ (pow_ne_zero w.length p.r_pos.ne')
  rw [← p.countSeries_at_d, ← p.countSeries_at_d, h]

/-- At every interior deletion probability the entire mark law uniquely
determines the entire stationary input law, including nonergodic mixtures. -/
theorem survivor_injective : Function.Injective q.survivor := by
  suffices ∀ n : ℕ, ∀ p : DeletionRate, p.d < n * (p.s / 2) → Function.Injective p.survivor by
    obtain ⟨n, hn⟩ := exists_nat_gt (q.d / (q.s / 2))
    exact this n q ((div_lt_iff₀ (half_pos q.s_pos)).mp hn)
  intro n
  induction n with
  | zero =>
    intro p hp
    simp only [Nat.cast_zero, zero_mul] at hp
    exact (p.pos.not_gt hp).elim
  | succ n ih =>
    intro p hp ν ν' he
    by_cases h : p.d < p.s
    · have ht : p.d * (1 + |(0 : ℝ) - 1|) < 1 := by
        unfold s at h
        norm_num
        linarith
      ext w
      simpa only [mul_zero, countSeries_zero] using p.countSeries_eq ν he w 0 ht
    have hs := p.s_pos
    let p' : DeletionRate := ⟨p.d - p.s / 2, by linarith, by linarith [p.lt_one]⟩
    have hp' : p'.d < n * (p'.s / 2) := by
      rw [Nat.cast_succ, add_mul, one_mul] at hp
      have hle : p.s ≤ p'.s := by change 1 - p.d ≤ 1 - (p.d - p.s / 2); linarith
      exact lt_of_lt_of_le (show p.d - p.s / 2 < n * (p.s / 2) by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    apply ih p' hp'
    exact p.survivor_eq_at_lower_deletion ν he p' (by change p.d - p.s / 2 ≤ p.d; linarith)
      (by change p.d - (p.d - p.s / 2) < p.s; linarith)

end DeletionRate

end DeletionCapacity.Structural
