module

public import DeletionCapacity.Structural.SubsequenceMoments
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Predictive rank and stopped selectors

The rank bound quantifies over all finite submatrices. Markers are unnormalized:
zero-mass markers and the empty marker require no conditioning convention.
-/

@[expose] public section

namespace DeletionCapacity.Structural

open Finset Matrix

set_option autoImplicit false

noncomputable def hankel (μ : StationaryLaw) : Matrix Word Word ℝ :=
  Matrix.of fun x y => μ (x ++ y)

noncomputable def markerHankel (μ : StationaryLaw) (z : Word) : Matrix Word Word ℝ :=
  Matrix.of fun x y => μ (x ++ z ++ y)

@[simp] theorem markerHankel_empty (μ : StationaryLaw) : markerHankel μ [] = hankel μ := by
  ext x y
  simp [markerHankel, hankel]

def RankLE (K : Matrix Word Word ℝ) (r : ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄ (x : Fin m → Word) (y : Fin n → Word), (K.submatrix x y).rank ≤ r

def InfiniteRank (K : Matrix Word Word ℝ) : Prop := ∀ r, ¬ RankLE K r

theorem RankLE.mono {K : Matrix Word Word ℝ} {r t : ℕ} (h : RankLE K r) (hrt : r ≤ t) :
    RankLE K t := fun _ _ x y => (h x y).trans hrt

theorem RankLE.marker {μ : StationaryLaw} {r : ℕ} (h : RankLE (hankel μ) r) (z : Word) :
    RankLE (markerHankel μ z) r :=
  fun _ _ x y => h (fun i => x i ++ z) y

theorem rankLE_of_factorization {K : Matrix Word Word ℝ} {ι : Type*} [Fintype ι]
    (L : Word → ι → ℝ) (R : ι → Word → ℝ)
    (h : ∀ x y, K x y = ∑ i, L x i * R i y) : RankLE K (Fintype.card ι) := by
  intro m n x y
  let A : Matrix (Fin m) ι ℝ := Matrix.of fun i => L (x i)
  let B : Matrix ι (Fin n) ℝ := Matrix.of fun i j => R i (y j)
  have he : K.submatrix x y = A * B := by
    ext i j
    exact h (x i) (y j)
  rw [he]
  exact (rank_mul_le_left A B).trans A.rank_le_card_width

namespace StationaryLaw

variable (μ : StationaryLaw)

theorem append_le_left (x y : Word) : μ (x ++ y) ≤ μ x := by
  calc
    _ ≤ ∑ u ∈ words y.length, μ (x ++ u) :=
      single_le_sum (f := fun u => μ (x ++ u)) (fun u _ => μ.nonneg _) (mem_words.mpr rfl)
    _ = _ := μ.sum_suffix _ _

theorem append_le_right (x y : Word) : μ (x ++ y) ≤ μ y := by
  calc
    _ ≤ ∑ u ∈ words x.length, μ (u ++ y) :=
      single_le_sum (f := fun u => μ (u ++ y)) (fun u _ => μ.nonneg _) (mem_words.mpr rfl)
    _ = _ := μ.sum_prefix _ _

theorem append_eq_zero_of_right {t : Word} (ht : μ t = 0) (x : Word) : μ (x ++ t) = 0 :=
  le_antisymm ((μ.append_le_right x t).trans_eq ht) (μ.nonneg _)

/-- One-step Markov property on histories of length at least `k`, with no
division on null cylinders. No condition is imposed on shorter histories. -/
def MarkovOrderLE (k : ℕ) : Prop :=
  ∀ (x t : Word), t.length = k → ∀ b : Bool,
    μ (x ++ t ++ [b]) * μ t = μ (x ++ t) * μ (t ++ [b])

noncomputable def contexts (k : ℕ) : Finset Word := (words k).filter fun t => μ t ≠ 0

theorem contexts_card_le (k : ℕ) : (μ.contexts k).card ≤ 2 ^ k :=
  (card_filter_le _ _).trans_eq (card_words k)

end StationaryLaw

def lastBits (k : ℕ) (x : Word) : Word := x.drop (x.length - k)

theorem lastBits_length {k : ℕ} {x : Word} (hx : k ≤ x.length) : (lastBits k x).length = k := by
  simp only [lastBits, List.length_drop]
  omega

theorem lastBits_split (k : ℕ) (x y : Word) :
    x ++ y.take (y.length - k) ++ lastBits k y = x ++ y := by
  rw [List.append_assoc, lastBits, List.take_append_drop]

namespace StationaryLaw.MarkovOrderLE

variable {μ : StationaryLaw} {k : ℕ} (h : μ.MarkovOrderLE k)

include h

theorem one_step (x t : Word) (ht : t.length = k) (b : Bool) :
    μ (x ++ t ++ [b]) = μ (x ++ t) * (μ (t ++ [b]) / μ t) := by
  by_cases hz : μ t = 0
  · have ht' := μ.append_eq_zero_of_right hz x
    have he := (μ.append_le_left (x ++ t) [b]).trans_eq ht'
    rw [le_antisymm he (μ.nonneg _), ht', zero_mul]
  rw [← mul_div_assoc]
  exact (eq_div_iff hz).mpr (h x t ht b)

theorem common_step (v : Word) (hv : k ≤ v.length) (b : Bool) :
    ∃ c : ℝ, ∀ x : Word, μ (x ++ v ++ [b]) = μ (x ++ v) * c := by
  refine ⟨μ (lastBits k v ++ [b]) / μ (lastBits k v), fun x => ?_⟩
  have he := h.one_step (x ++ v.take (v.length - k)) _ (lastBits_length hv) b
  rw [lastBits_split] at he
  exact he

theorem continuation (x t y : Word) (ht : t.length = k) :
    μ (x ++ t ++ y) = μ (x ++ t) * (μ (t ++ y) / μ t) := by
  induction y using List.reverseRecOn with
  | nil =>
    by_cases hz : μ t = 0
    · simp [μ.append_eq_zero_of_right hz x]
    · simp [hz]
  | append_singleton y b ih =>
    obtain ⟨c, hc⟩ := h.common_step (t ++ y) (by simp [ht]) b
    have hcy := hc []
    simp only [List.nil_append] at hcy
    rw [← List.append_assoc (x ++ t), ← List.append_assoc t, List.append_assoc x t y,
      hc, hcy, ← List.append_assoc x t y, ih]
    ring

theorem factor_at_marker (x z y : Word) (hz : k ≤ z.length) :
    μ (x ++ z ++ y) = μ (x ++ z) * (μ (lastBits k z ++ y) / μ (lastBits k z)) := by
  have he := h.continuation (x ++ z.take (z.length - k)) _ y (lastBits_length hz)
  rw [lastBits_split] at he
  exact he

theorem rank_one (z : Word) (hz : k ≤ z.length) : RankLE (markerHankel μ z) 1 := by
  rw [← Fintype.card_fin 1]
  refine rankLE_of_factorization (fun x (_ : Fin 1) => μ (x ++ z))
    (fun _ y => μ (lastBits k z ++ y) / μ (lastBits k z)) ?_
  intro x y
  simpa [markerHankel] using h.factor_at_marker x z y hz

private theorem factor_long (v y : Word) (hv : k ≤ v.length) :
    μ (v ++ y) = ∑ t ∈ μ.contexts k,
      (if lastBits k v = t then μ v else 0) * (μ (t ++ y) / μ t) := by
  have he := h.factor_at_marker [] v y hv
  simp only [List.nil_append] at he
  rw [he]
  simp only [ite_mul, zero_mul, sum_ite_eq]
  by_cases hz : μ (lastBits k v) = 0 <;> simp [contexts, lastBits_length hv, hz]

/-- Pad on the left using stationarity, then group by the final `k` bits.
This is why the bound includes rows shorter than the memory length. -/
theorem rank_contexts : RankLE (hankel μ) (μ.contexts k).card := by
  let L (x t : Word) := ∑ u ∈ words k, if lastBits k (u ++ x) = t then μ (u ++ x) else 0
  let R (t y : Word) := μ (t ++ y) / μ t
  rw [← Fintype.card_coe]
  refine rankLE_of_factorization (fun x (t : μ.contexts k) => L x t) (fun t y => R t y) ?_
  intro x y
  change μ (x ++ y) = ∑ t : μ.contexts k, L x t * R t y
  refine Eq.trans ?_ (sum_finset_coe (fun t => L x t * R t y) (μ.contexts k)).symm
  rw [← μ.sum_prefix k (x ++ y)]
  simp only [L, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [← List.append_assoc]
  exact h.factor_long (u ++ x) y (by simp [mem_words.mp hu])

theorem marker_rank_contexts (z : Word) : RankLE (markerHankel μ z) (μ.contexts k).card :=
  h.rank_contexts.marker z

theorem marker_rank_le (z : Word) : RankLE (markerHankel μ z) (2 ^ k) :=
  (h.marker_rank_contexts z).mono (μ.contexts_card_le k)

end StationaryLaw.MarkovOrderLE

noncomputable def transfer {S : ℕ} (T : Bool → Matrix (Fin S) (Fin S) ℝ) (w : Word) :=
  (w.map T).prod

@[simp] theorem transfer_append {S : ℕ} (T : Bool → Matrix (Fin S) (Fin S) ℝ) (x y : Word) :
    transfer T (x ++ y) = transfer T x * transfer T y := by simp [transfer]

theorem rankLE_of_transfer {μ : StationaryLaw} {S : ℕ} (l b : Fin S → ℝ)
    (T : Bool → Matrix (Fin S) (Fin S) ℝ) (h : ∀ w, μ w = l ⬝ᵥ (transfer T w *ᵥ b)) :
    RankLE (hankel μ) S := by
  rw [← Fintype.card_fin S]
  refine rankLE_of_factorization (fun x => l ᵥ* transfer T x) (fun i y => (transfer T y *ᵥ b) i) ?_
  intro x y
  change μ (x ++ y) = _
  rw [h, transfer_append, ← mulVec_mulVec, dotProduct_mulVec]
  rfl

/-- Edge-emitting HMM: `step a i j` is the joint probability of emitting `a`
and moving to `j`, given `i`. Ordinary state-emitting models are a special case. -/
structure HiddenMarkov (S : ℕ) where
  initial : Fin S → ℝ
  step : Bool → Matrix (Fin S) (Fin S) ℝ
  initial_nonneg : ∀ i, 0 ≤ initial i
  step_nonneg : ∀ a i j, 0 ≤ step a i j
  initial_total : ∑ i, initial i = 1
  stochastic : (step false + step true) *ᵥ (1 : Fin S → ℝ) = 1
  stationary : initial ᵥ* (step false + step true) = initial

namespace HiddenMarkov

variable {S : ℕ} (H : HiddenMarkov S)

noncomputable def weight (w : Word) : ℝ := H.initial ⬝ᵥ (transfer H.step w *ᵥ 1)

theorem weight_nonneg (w : Word) : 0 ≤ H.weight w := by
  have hm : ∀ i, 0 ≤ (transfer H.step w *ᵥ (1 : Fin S → ℝ)) i := by
    induction w with
    | nil => simp [transfer]
    | cons a w ih =>
      intro i
      rw [show transfer H.step (a :: w) = H.step a * transfer H.step w from rfl, ← mulVec_mulVec]
      exact sum_nonneg (s := univ) fun j _ => mul_nonneg (H.step_nonneg a i j) (ih j)
  exact sum_nonneg (s := univ) fun i _ => mul_nonneg (H.initial_nonneg i) (hm i)

noncomputable def law : StationaryLaw where
  mass := H.weight
  nonneg := H.weight_nonneg
  empty := by simp [weight, transfer, dotProduct_one, H.initial_total]
  left w := by
    simp only [weight, transfer, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← dotProduct_add,
      ← add_mulVec]
    rw [dotProduct_mulVec, H.stationary]
  right w := by
    have he (a : Bool) : transfer H.step [a] = H.step a := by simp [transfer]
    simp only [weight, transfer_append, he, ← mulVec_mulVec, ← dotProduct_add, ← mulVec_add,
      ← add_mulVec, H.stochastic]

theorem rank_le : RankLE (hankel H.law) S :=
  rankLE_of_transfer H.initial 1 H.step fun _ => rfl

theorem marker_rank_le (z : Word) : RankLE (markerHankel H.law z) S := H.rank_le.marker z

end HiddenMarkov

namespace WordSeries

abbrev Series := Word → ℝ

/-- Concatenation of formal series. Every coefficient is a finite sum,
irrespective of the total mass of either factor. -/
noncomputable def concat (A B : Series) (x : Word) : ℝ :=
  ∑ i ∈ range (x.length + 1), A (x.take i) * B (x.drop i)

scoped infixl:70 " ⋆ₛ " => DeletionCapacity.Structural.WordSeries.concat

def tail (a : Bool) (A : Series) : Series := fun x => A (a :: x)

@[simp] theorem concat_nil (A B : Series) : (A ⋆ₛ B) [] = A [] * B [] := by simp [concat]

theorem concat_cons (A B : Series) (a : Bool) (x : Word) :
    (A ⋆ₛ B) (a :: x) = A [] * B (a :: x) + (tail a A ⋆ₛ B) x := by
  rw [concat, List.length_cons, sum_range_succ', add_comm]
  simp [concat, tail]

theorem tail_concat (A B : Series) (a : Bool) :
    tail a (A ⋆ₛ B) = A [] • tail a B + (tail a A ⋆ₛ B) := by
  funext x
  exact concat_cons A B a x

theorem add_concat (A B C : Series) : (A + B) ⋆ₛ C = (A ⋆ₛ C) + (B ⋆ₛ C) := by
  funext x
  simp [concat, add_mul, sum_add_distrib]

theorem concat_add (A B C : Series) : A ⋆ₛ (B + C) = (A ⋆ₛ B) + (A ⋆ₛ C) := by
  funext x
  simp [concat, mul_add, sum_add_distrib]

theorem smul_concat (c : ℝ) (A B : Series) : (c • A) ⋆ₛ B = c • (A ⋆ₛ B) := by
  funext x
  simp [concat, mul_assoc, mul_sum]

theorem concat_smul (c : ℝ) (A B : Series) : A ⋆ₛ (c • B) = c • (A ⋆ₛ B) := by
  funext x
  simp [concat, mul_left_comm, mul_sum]

@[simp] theorem zero_concat (A : Series) : 0 ⋆ₛ A = 0 := by funext x; simp [concat]
@[simp] theorem concat_zero (A : Series) : A ⋆ₛ 0 = 0 := by funext x; simp [concat]

theorem concat_assoc (A B C : Series) : (A ⋆ₛ B) ⋆ₛ C = A ⋆ₛ (B ⋆ₛ C) := by
  funext x
  induction x generalizing A B with
  | nil => simp [mul_assoc]
  | cons a x ih =>
    rw [concat_cons, concat_cons A, concat_nil, concat_cons B, tail_concat, add_concat, smul_concat,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    ring

theorem concat_nonneg {A B : Series} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A ⋆ₛ B := by
  intro x
  exact sum_nonneg fun i _ => mul_nonneg (hA _) (hB _)

noncomputable def single (u : Word) : Series := fun x => if x = u then 1 else 0

theorem single_concat_single (u v : Word) : single u ⋆ₛ single v = single (u ++ v) := by
  funext x
  by_cases he : x = u ++ v
  · subst x
    unfold concat
    rw [sum_eq_single_of_mem u.length (by simp)]
    · simp [single]
    intro i hi hne
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have h : (u ++ v).take i ≠ u := fun h => hne (by
      simpa only [List.length_take, min_eq_left hi'] using congrArg List.length h)
    simp [single, h]
  · rw [concat, sum_eq_zero]
    · simp [single, he]
    intro i _
    by_cases hu : x.take i = u
    · have hv : x.drop i ≠ v := by
        intro hv
        exact he (by rw [← hu, ← hv, List.take_append_drop])
      simp [single, hv]
    · simp [single, hu]

theorem concat_letter (A : Series) (x : Word) (a b : Bool) :
    (A ⋆ₛ single [a]) (x ++ [b]) = if b = a then A x else 0 := by
  rw [concat, sum_eq_single_of_mem x.length (by simp)]
  · simp [single, mul_ite]
  intro i hi hne
  have he : (x ++ [b]).drop i ≠ [a] := by
    intro h
    have ht := congrArg List.length h
    simp only [List.length_drop, List.length_append, List.length_singleton] at ht
    omega
  simp [single, he]

/-- The sum of all length-`j` words. `Dpow_add` identifies it with `D^j`. -/
noncomputable def Dpow (j : ℕ) : Series := fun x => if x.length = j then 1 else 0

noncomputable abbrev D := Dpow 1

theorem D_letters : D = single [false] + single [true] := by
  funext x
  cases x with
  | nil => simp [D, Dpow, single]
  | cons b x => cases b <;> simp [D, Dpow, single]

theorem Dpow_concat (j : ℕ) (A : Series) (x : Word) :
    (Dpow j ⋆ₛ A) x = if j ≤ x.length then A (x.drop j) else 0 := by
  calc
    _ = ∑ i ∈ range (x.length + 1), if i = j then A (x.drop i) else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [Dpow, min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)), ite_mul]
    _ = _ := by simp

theorem Dpow_add (i j : ℕ) : Dpow (i + j) = Dpow i ⋆ₛ Dpow j := by
  funext x
  rw [Dpow_concat]
  by_cases h : i ≤ x.length
  · simp [Dpow, h, show x.length - i = j ↔ x.length = i + j by omega]
  · simp [Dpow, h, show x.length ≠ i + j by omega]

@[simp] theorem unit_concat (A : Series) : Dpow 0 ⋆ₛ A = A := by
  funext x
  simp [Dpow_concat]

@[simp] theorem concat_unit (A : Series) : A ⋆ₛ Dpow 0 = A := by
  funext x
  rw [concat, sum_eq_single_of_mem x.length (by simp)]
  · simp [Dpow]
  intro i hi hne
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  simp [Dpow, show x.length - i ≠ 0 by omega]

variable {μ : StationaryLaw} {A B : Series} {a b : ℝ}

/-- The bracket `⟨A⟩ = a` includes convergence. A formal series need not have
finite total coefficient mass even when this bracket is finite. -/
def HasMass (μ : StationaryLaw) (A : Series) (a : ℝ) : Prop :=
  HasSum (fun n => μ.mean n A) a

theorem HasMass.unique (hA : HasMass μ A a) (hB : HasMass μ A b) : a = b :=
  HasSum.unique hA hB

theorem HasMass.add (hA : HasMass μ A a) (hB : HasMass μ B b) :
    HasMass μ (A + B) (a + b) :=
  (HasSum.add hA hB).congr_fun fun _ => map_add _ _ _

theorem HasMass.smul (hA : HasMass μ A a) (c : ℝ) : HasMass μ (c • A) (c * a) :=
  (HasSum.mul_left c hA).congr_fun fun n => by rw [map_smul, smul_eq_mul]

theorem HasMass.mono (hA : HasMass μ A a) (hB : HasMass μ B b) (h : A ≤ B) : a ≤ b :=
  hasSum_le (fun _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)) hA hB

theorem hasMass_single (μ : StationaryLaw) (x : Word) : HasMass μ (single x) (μ x) := by
  unfold HasMass
  refine (hasSum_ite_eq x.length (μ x)).congr_fun fun n => ?_
  simp [StationaryLaw.mean_apply, single, mul_ite, eq_comm]

theorem hasMass_D_left : HasMass μ (D ⋆ₛ A) a ↔ HasMass μ A a := by
  have hm (n : ℕ) : μ.mean (n + 1) (D ⋆ₛ A) = μ.mean n A := by
    apply μ.mean_cons
    intro b x
    simp [D, Dpow_concat]
  unfold HasMass
  rw [← hasSum_nat_add_iff' 1]
  simp [hm, D, Dpow]

theorem hasMass_D_right : HasMass μ (A ⋆ₛ D) a ↔ HasMass μ A a := by
  have hm (n : ℕ) : μ.mean (n + 1) (A ⋆ₛ D) = μ.mean n A := by
    apply μ.mean_snoc
    intro x b
    rw [D_letters, concat_add, Pi.add_apply, concat_letter, concat_letter]
    cases b <;> simp
  unfold HasMass
  rw [← hasSum_nat_add_iff' 1]
  simp [hm, D, Dpow]

theorem hasMass_Dpow_left (j : ℕ) : HasMass μ (Dpow j ⋆ₛ A) a ↔ HasMass μ A a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_comm, Dpow_add, concat_assoc, hasMass_D_left, ih]

theorem hasMass_Dpow_right (j : ℕ) : HasMass μ (A ⋆ₛ Dpow j) a ↔ HasMass μ A a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Dpow_add, ← concat_assoc, hasMass_D_right, ih]

theorem mean_concat (μ : StationaryLaw) (n : ℕ) (A B : Series) :
    μ.mean n (A ⋆ₛ B) = ∑ i ∈ range (n + 1),
      ∑ x ∈ words i, ∑ y ∈ words (n - i), μ (x ++ y) * (A x * B y) := by
  calc
    _ = ∑ w ∈ words n, ∑ i ∈ range (n + 1), μ w * (A (w.take i) * B (w.drop i)) := by
      apply sum_congr rfl
      intro w hw
      rw [concat, mem_words.mp hw, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hsplit (f : Word → ℝ) :
          ∑ w ∈ words n, f w = ∑ x ∈ words i, ∑ y ∈ words (n - i), f (x ++ y) := by
        simpa only [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] using
          sum_words_add i (n - i) f
      rw [hsplit]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y _
      rw [← mem_words.mp hx, List.take_left, List.drop_left]

private theorem mass_bound {u v : ℕ → ℝ} (hu : HasSum u a) (hv : HasSum v b)
    (hA : 0 ≤ A) (h : ∀ n, μ.mean n A ≤ ∑ i ∈ range (n + 1), u i * v (n - i)) :
    ∃ c ≤ a * b, HasMass μ A c := by
  have hnu : Summable fun n => ‖u n‖ := by simpa only [Real.norm_eq_abs] using hu.summable.abs
  have hnv : Summable fun n => ‖v n‖ := by simpa only [Real.norm_eq_abs] using hv.summable.abs
  have ht := hasSum_sum_range_mul_of_summable_norm hnu hnv
  rw [hu.tsum_eq, hv.tsum_eq] at ht
  have hh := (Summable.of_nonneg_of_le (fun n => μ.mean_nonneg n hA) h ht.summable).hasSum
  exact ⟨_, hasSum_le h hh ht, hh⟩

/-- A length-only majorant on the right can be summed without conditioning
on the actual history. The symmetric statement uses stationarity on the left. -/
theorem HasMass.concat_right (ha : HasMass μ A a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℕ → ℝ} (hp : HasSum p b) (hb : ∀ y, B y ≤ p y.length) :
    ∃ c ≤ a * b, HasMass μ (A ⋆ₛ B) c := by
  refine mass_bound ha hp (concat_nonneg hA hB) fun n => ?_
  rw [mean_concat]
  apply sum_le_sum
  intro i _
  rw [StationaryLaw.mean_apply, sum_mul]
  apply sum_le_sum
  intro x _
  calc
    _ ≤ ∑ y ∈ words (n - i), μ (x ++ y) * (A x * p (n - i)) := by
      apply sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by rw [← mem_words.mp hy]; exact hb y) (hA x)) (μ.nonneg _)
    _ = _ := by rw [← sum_mul, μ.sum_suffix, mul_assoc]

theorem HasMass.concat_left (hb : HasMass μ B b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℕ → ℝ} (hp : HasSum p a) (ha : ∀ x, A x ≤ p x.length) :
    ∃ c ≤ a * b, HasMass μ (A ⋆ₛ B) c := by
  refine mass_bound hp hb (concat_nonneg hA hB) fun n => ?_
  rw [mean_concat]
  apply sum_le_sum
  intro i _
  rw [sum_comm, StationaryLaw.mean_apply, mul_sum]
  apply sum_le_sum
  intro y _
  calc
    _ ≤ ∑ x ∈ words i, μ (x ++ y) * (p i * B y) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by rw [← mem_words.mp hx]; exact ha x) (hB y)) (μ.nonneg _)
    _ = _ := by rw [← sum_mul, μ.sum_prefix, mul_left_comm]

end WordSeries

open WordSeries

namespace DeletionRate

variable (q : DeletionRate)

theorem selector_empty : q.selector [] = Dpow 0 := by
  funext x
  cases x <;> simp [Dpow]

private theorem selector_tail (a b : Bool) (u : Word) :
    tail b (q.selector (a :: u)) =
      q.d • q.selector (a :: u) + if a = b then q.s • q.selector u else 0 := by
  funext x
  by_cases h : a = b <;> simp [tail, selector_cons, h]

theorem selector_append (u v : Word) :
    q.selector (u ++ v) = q.selector u ⋆ₛ q.selector v := by
  funext x
  induction x generalizing u with
  | nil => cases u <;> simp
  | cons b x ih =>
    cases u with
    | nil => rw [List.nil_append, selector_empty, unit_concat]
    | cons a u =>
      have hu := ih (a :: u)
      rw [List.cons_append] at hu
      rw [List.cons_append, selector_cons, concat_cons, selector_cons_nil, zero_mul, zero_add,
        selector_tail, add_concat, smul_concat, hu]
      by_cases h : a = b <;> simp [h, smul_concat, ih]

/-- Requiring the first `j` sites to be deleted gives a subevent. For the
empty test the stop is already at zero, so the nonempty hypothesis is essential. -/
theorem selector_dominates (z : Word) (hz : z ≠ []) (j : ℕ) :
    q.d ^ j • (Dpow j ⋆ₛ q.selector z) ≤ q.selector z := by
  intro x
  simp only [Pi.smul_apply, smul_eq_mul, Dpow_concat]
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    cases x with
    | nil => simpa using q.selector_nonneg z []
    | cons b x =>
      simp only [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons]
      rw [pow_succ', mul_assoc]
      apply (mul_le_mul_of_nonneg_left (ih x) q.pos.le).trans
      cases z with
      | nil => contradiction
      | cons a w =>
        rw [selector_cons]
        apply le_add_of_nonneg_right
        split
        · exact mul_nonneg q.s_pos.le (q.selector_nonneg _ _)
        · exact le_rfl

theorem selector_mass (μ : StationaryLaw) (z : Word) :
    HasMass μ (q.selector z) (q.survivor μ z) := q.hasSum_selector μ z

theorem selector_contract_right {μ : StationaryLaw} {A : Series} {a : ℝ}
    (hA : 0 ≤ A) (ha : HasMass μ A a) (z : Word) :
    ∃ c ≤ a, HasMass μ (A ⋆ₛ q.selector z) c := by
  simpa only [mul_one] using ha.concat_right hA (q.selector_nonneg z) (q.hasSum_stopTime z.length)
    (q.selector_le_stopTime z)

theorem selector_contract_left {μ : StationaryLaw} {A : Series} {a : ℝ}
    (hA : 0 ≤ A) (ha : HasMass μ A a) (z : Word) :
    ∃ c ≤ a, HasMass μ (q.selector z ⋆ₛ A) c := by
  simpa only [one_mul] using ha.concat_left (q.selector_nonneg z) hA (q.hasSum_stopTime z.length)
    (q.selector_le_stopTime z)

theorem marker_mass (μ : StationaryLaw) (z x y : Word) :
    HasMass μ (q.selector x ⋆ₛ q.selector z ⋆ₛ q.selector y) (markerHankel (q.survivor μ) z x y) := by
  rw [← selector_append, ← selector_append]
  exact q.selector_mass μ _

/-- Deleted interval with the factor for the next retention already charged. -/
noncomputable def gapKernel (w : Word) : Series :=
  fun x => q.s * q.d ^ x.length * subseq w x

theorem gapKernel_letter (w : Word) (a : Bool) :
    q.gapKernel w ⋆ₛ single [a] = q.r ^ w.length • q.selector (w ++ [a]) := by
  funext x
  induction x using List.reverseRecOn with
  | nil => cases w <;> simp [WordSeries.single]
  | append_singleton x b _ =>
    rw [concat_letter, Pi.smul_apply, smul_eq_mul]
    have h := q.scale_selector (w ++ [a]) (x ++ [b])
    simp only [List.length_append, List.length_singleton, endEmbeddings_snoc] at h
    apply mul_left_cancel₀ q.r_pos.ne'
    rw [← mul_assoc q.r (q.r ^ _), ← pow_succ', h]
    by_cases he : b = a
    · subst b
      simp only [↓reduceIte, gapKernel, subseq, ← mul_assoc, q.r_mul_s, pow_succ']
    · simp [he, Ne.symm he]

/-- Joint insertion with a past `a` and nonempty future `c :: b`. The letter
`c` is forced at the next retention; its coin is counted by `gapKernel`. -/
theorem exterior_insertion (μ : StationaryLaw) (a w : Word) (c : Bool) (b : Word) :
    HasMass μ (q.selector a ⋆ₛ (q.gapKernel w ⋆ₛ single [c] ⋆ₛ q.selector b))
      (q.r ^ w.length * q.survivor μ (a ++ w ++ c :: b)) := by
  rw [gapKernel_letter, smul_concat, concat_smul, ← selector_append, ← selector_append]
  simp only [List.append_assoc, List.singleton_append]
  exact (q.selector_mass μ _).smul _

theorem past_insertion (μ : StationaryLaw) (a w : Word) :
    HasMass μ (q.selector a ⋆ₛ q.gapKernel w) (q.r ^ w.length * q.survivor μ (a ++ w)) := by
  have h (c : Bool) := q.exterior_insertion μ a w c []
  simp only [selector_empty, concat_unit] at h
  rw [← hasMass_D_right, D_letters, concat_assoc, concat_add, concat_add,
    ← (q.survivor μ).right (a ++ w), mul_add]
  exact (h false).add (h true)

end DeletionRate

end DeletionCapacity.Structural
