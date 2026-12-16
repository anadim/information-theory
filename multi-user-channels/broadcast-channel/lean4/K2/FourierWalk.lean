module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Broadcast core, section 4.1. All sums are unnormalized, including on subrectangles.
The budget `N` is the size of the original question space on one shore. -/

noncomputable section

open Finset
open scoped Pointwise

namespace K2.FourierPFR

abbrev F := ZMod 2

def rk {U V : Type*} [AddCommMonoid U] [Module F U] [AddCommMonoid V] [Module F V]
    (L : U →ₗ[F] V) : ℕ := Module.finrank F (LinearMap.range L)

def InPatch {G : Type*} [AddCommGroup G] [Module F G] (N : ℝ) (A : Finset G)
    (a : G) (H : Submodule F G) : Prop :=
  (Nat.card H : ℝ) ≤ N ∧ ∀ x ∈ A, x - a ∈ H

def Patch {G : Type*} [AddCommGroup G] [Module F G] (N : ℝ) (A : Finset G) : Prop :=
  ∃ a H, InPatch N A a H

def sign (t : F) : ℝ := if t = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

@[simp] theorem abs_sign (t : F) : |sign t| = 1 := by
  unfold sign
  split <;> simp

theorem sign_add (x y : F) : sign (x + y) = sign x * sign y := by
  have h : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;>
    simp [sign, show (1:F)+1 = 0 by decide]

section Orthogonality

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

theorem sign_sum_zero [Fintype Y] (l : Y →ₗ[F] F) (hl : l ≠ 0) :
    ∑ y, sign (l y) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, l t ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  have h := Equiv.sum_comp (Equiv.addRight t) (fun y => sign (l y))
  simp only [Equiv.coe_addRight, map_add, sign_add, ← sum_mul] at h
  rw [show sign (l t) = -1 from ite_eq_right ht] at h
  linarith

theorem orthogonality [DecidableEq X] [Fintype Y] (B : X →ₗ[F] Y →ₗ[F] F)
    (hB : Function.Injective B)
    (x z : X) :
    ∑ y, sign (B x y) * sign (B z y) =
      if x = z then (Fintype.card Y : ℝ) else 0 := by
  classical
  by_cases hx : x = z
  · subst z
    have hsq (a : F) : sign a * sign a = 1 := by unfold sign; split <;> norm_num
    simp [hsq]
  have hn : B x + B z ≠ 0 := by
    intro he
    apply hx
    apply hB
    ext y
    have h := DFunLike.congr_fun he y
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)
  simp only [ite_eq_right hx, ← sign_add]
  exact sign_sum_zero (B x + B z) hn

end Orthogonality

section Energy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def reps (A : Finset G) (s : G) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if x + y = s then (1 : ℝ) else 0

def energy [Fintype G] (A : Finset G) : ℝ := ∑ s, reps A s ^ 2

theorem reps_nonneg (A : Finset G) (s : G) : 0 ≤ reps A s := by
  unfold reps
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem reps_le (A : Finset G) (s : G) : reps A s ≤ A.card := by
  calc
    reps A s ≤ ∑ _x ∈ A, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      simp only [show ∀ y, x + y = s ↔ y = s - x from
        fun y => by rw [add_comm, eq_sub_iff_add_eq], sum_ite_eq']
      split <;> norm_num
    _ = _ := by simp

variable [Fintype G]

theorem sum_reps_mul (A : Finset G) (f : G → ℝ) :
    ∑ s, reps A s * f s = ∑ x ∈ A, ∑ y ∈ A, f (x + y) := by
  simp only [reps, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp

theorem sum_reps (A : Finset G) : ∑ s, reps A s = (A.card : ℝ) ^ 2 := by
  simpa [sq] using sum_reps_mul A (fun _ => 1)

variable [Module F G]

def rect (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) : ℝ :=
  ∑ y ∈ D, ∑ x ∈ A, sign (B x y)

theorem fourth_moment (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A : Finset G) :
    ∑ y, (∑ x ∈ A, sign (B x y)) ^ 4 = Fintype.card G * energy A := by
  have hs (y : G) : (∑ x ∈ A, sign (B x y)) ^ 2 =
      ∑ s, reps A s * sign (B s y) := by
    rw [sum_reps_mul, sq, sum_mul]
    simp only [mul_sum, map_add, LinearMap.add_apply, sign_add]
  calc
    _ = ∑ y, ∑ s, ∑ t, reps A s * reps A t * (sign (B s y) * sign (B t y)) := by
      refine sum_congr rfl fun y _ => ?_
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs, sq, sum_mul]
      simp only [mul_sum, mul_mul_mul_comm (reps A _) (sign _) (reps A _) (sign _)]
    _ = _ := by
      rw [sum_comm, energy, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, orthogonality B hB, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true]
      ring

theorem fourth_moment_energy (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N δ : ℝ} (hN : 0 < N) (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hD : (D.card : ℝ) ≤ N) (hδ : 0 ≤ δ) (hc : δ * N ^ 2 ≤ |rect B A D|) :
    δ ^ 4 * N ^ 3 ≤ energy A := by
  let f (y : G) := ∑ x ∈ A, sign (B x y)
  have cs (g : G → ℝ) :
      (∑ y ∈ D, g y) ^ 2 ≤ N * ∑ y ∈ D, g y ^ 2 := by
    calc
      _ ≤ (D.card : ℝ) * ∑ y ∈ D, g y ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) g
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < N ^ 5 by positivity)
  calc
    _ = (δ * N ^ 2) ^ 4 := by ring
    _ ≤ |rect B A D| ^ 4 := by gcongr
    _ = ((∑ y ∈ D, f y) ^ 2) ^ 2 := by rw [← pow_mul, Even.pow_abs (by decide : Even 4)]; rfl
    _ ≤ (N * ∑ y ∈ D, f y ^ 2) ^ 2 := by gcongr; exact cs f
    _ = N ^ 2 * (∑ y ∈ D, f y ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ N ^ 2 * (N * ∑ y ∈ D, (f y ^ 2) ^ 2) := by
      gcongr
      exact cs (fun y => f y ^ 2)
    _ ≤ N ^ 2 * (N * ∑ y, f y ^ 4) := by
      simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by rfl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity) hN.le)
        (sq_nonneg N)
    _ = _ := by dsimp [f]; rw [fourth_moment B hB, hG]; ring

end Energy

private theorem mean_witness {α : Type*} (A : Finset α) (hne : A.Nonempty)
    (f : α → ℝ) {k : ℝ} (hk : A.card * k ≤ ∑ x ∈ A, f x) :
    ∃ x ∈ A, k ≤ f x := by
  by_contra! h
  have ht : (∑ x ∈ A, f x) < ∑ _x ∈ A, k :=
    sum_lt_sum_of_nonempty hne h
  exact (not_lt_of_ge hk) (by simpa using ht)

section Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def nbr (A S : Finset G) (b : G) : Finset G := A.filter fun x => x + b ∈ S

def common (A S : Finset G) (x y : G) : Finset G :=
  A.filter fun b => x + b ∈ S ∧ y + b ∈ S

def bad (A S : Finset G) (t : ℝ) (T : Finset G) (x : G) : Finset G :=
  T.filter fun y => ((common A S x y).card : ℝ) < t

def badPairs (A S : Finset G) (t : ℝ) (T : Finset G) : ℝ :=
  ∑ x ∈ T, ((bad A S t T x).card : ℝ)

theorem popular_sums [Fintype G] (A : Finset G) {v N : ℝ} (hv : 0 < v)
    (hN : 0 < N) (hA : (A.card : ℝ) ≤ N) (he : 2 * v * N ^ 3 ≤ energy A) :
    ∃ S : Finset G, (S.card : ℝ) ≤ N / v ∧
      v * N ^ 2 ≤ ∑ b ∈ A, ((nbr A S b).card : ℝ) := by
  let S := univ.filter fun s => v * N ≤ reps A s
  have hS (s : G) : s ∈ S ↔ v * N ≤ reps A s := by simp [S]
  have htot : (∑ s, reps A s) ≤ N ^ 2 := by rw [sum_reps]; gcongr
  refine ⟨S, ?_, ?_⟩
  · have h : (S.card : ℝ) * (v * N) ≤ N ^ 2 := by
      calc
        _ = ∑ _s ∈ S, v * N := by simp
        _ ≤ ∑ s ∈ S, reps A s := sum_le_sum fun s hs => (hS s).mp hs
        _ ≤ ∑ s, reps A s :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => reps_nonneg A s
        _ ≤ _ := htot
    rw [le_div_iff₀ hv]
    apply le_of_mul_le_mul_right _ hN
    simpa [sq, mul_assoc] using h
  · let f : G → ℝ := fun s => if s ∈ S then 1 else 0
    have count : (∑ s, reps A s * f s) = ∑ b ∈ A, ((nbr A S b).card : ℝ) := by
      rw [sum_reps_mul, sum_comm]
      simp [nbr, f]
    have hu : energy A ≤ N * (∑ s, reps A s * f s) + v * N * N ^ 2 := by
      calc
        energy A ≤ ∑ s, (N * (reps A s * f s) + v * N * reps A s) := by
          refine sum_le_sum fun s _ => ?_
          have hp := reps_nonneg A s
          by_cases hs : s ∈ S
          · simp only [f, ite_eq_left hs, mul_one, sq]
            exact (mul_le_mul_of_nonneg_right ((reps_le A s).trans hA) hp).trans
              (le_add_of_nonneg_right (by positivity))
          · simp only [f, ite_eq_right hs, mul_zero, zero_add, sq]
            exact mul_le_mul_of_nonneg_right (le_of_not_ge (mt (hS s).mpr hs)) hp
        _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; gcongr
    rw [count] at hu
    apply le_of_mul_le_mul_left _ hN
    linarith

theorem bad_pairs_total (A S : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    (∑ b ∈ A, badPairs A S t (nbr A S b)) ≤ (A.card : ℝ) ^ 2 * t := by
  let c (x y : G) := (common A S x y).card
  have expand (b : G) : badPairs A S t (nbr A S b) =
      ∑ x ∈ A, ∑ y ∈ A,
        if (c x y : ℝ) < t then (if x+b ∈ S ∧ y+b ∈ S then (1 : ℝ) else 0) else 0 := by
    unfold badPairs
    rw [show nbr A S b = A.filter (fun x => x + b ∈ S) from rfl, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [bad, filter_filter, c]
    rw [← show ∑ _y ∈ A.filter (fun y => y + b ∈ S ∧ ((common A S x y).card : ℝ) < t),
        (1 : ℝ) = ((A.filter fun y => y + b ∈ S ∧ ((common A S x y).card : ℝ) < t).card : ℝ)
        by simp, sum_filter]
    by_cases hx : x+b ∈ S
    · simp only [hx, true_and, ite_true]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp_all
    · simp [hx]
  simp_rw [expand]
  rw [sum_comm, sq, mul_assoc]
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, t := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      by_cases h : (c x y : ℝ) < t
      · simp only [ite_eq_left h, ← sum_filter]
        simpa [c, common] using h.le
      · simpa [h] using ht
    _ = _ := by simp

theorem dense_nbr (A S : Finset G) {v N : ℝ} (hv : 0 < v) (hN : 0 < N)
    (hA : (A.card : ℝ) ≤ N) (he : v * N ^ 2 ≤ ∑ b ∈ A, ((nbr A S b).card : ℝ)) :
    ∃ T ⊆ A, (v * N) ^ 2 / 2 ≤ (T.card : ℝ) ^ 2 - 64 * badPairs A S (v^2*N/128) T := by
  have hne : A.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at he
    exact (not_le_of_gt (by positivity : 0 < v * N ^ 2)) he
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hne
  let d (b : G) := ((nbr A S b).card : ℝ)
  let t := v^2*N/128
  have hsum : A.card * (v*N) ≤ ∑ b ∈ A, d b := by
    calc
      _ ≤ N * (v*N) := by gcongr
      _ = v*N^2 := by ring
      _ ≤ _ := he
  have hs : A.card * (v*N)^2 ≤ ∑ b ∈ A, d b ^ 2 := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (A.card * (v*N)) ^ 2 := by ring
      _ ≤ (∑ b ∈ A, d b) ^ 2 := by gcongr
      _ ≤ _ := by simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) d
  have hb : 64 * (∑ b ∈ A, badPairs A S t (nbr A S b)) ≤ A.card * (v*N)^2 / 2 := by
    calc
      _ ≤ 64 * ((A.card : ℝ)^2 * t) := by
        gcongr
        exact bad_pairs_total A S (by dsimp [t]; positivity)
      _ = A.card * ((A.card : ℝ) * (v^2*N/2)) := by dsimp [t]; ring
      _ ≤ A.card * (N * (v^2*N/2)) := by gcongr
      _ = _ := by ring
  obtain ⟨b, hbA, h⟩ := mean_witness A hne
    (fun b => d b ^ 2 - 64 * badPairs A S t (nbr A S b)) (k := (v*N)^2/2)
    (by rw [sum_sub_distrib, ← mul_sum]; linarith)
  exact ⟨nbr A S b, filter_subset _ _, h⟩

theorem prune (A S T : Finset G) {r t : ℝ} (hr : 0 < r)
    (hT : r ^ 2 / 2 ≤ (T.card : ℝ) ^ 2 - 64 * badPairs A S t T) :
    ∃ R ⊆ T, r/4 ≤ (R.card : ℝ) ∧ ∀ x ∈ R, ∀ z ∈ R,
      ∃ U : Finset G, r/4 ≤ (U.card : ℝ) ∧
        ∀ y ∈ U, t ≤ ((common A S x y).card : ℝ) ∧ t ≤ ((common A S z y).card : ℝ) := by
  let R := T.filter fun x => ((bad A S t T x).card : ℝ) ≤ (T.card : ℝ)/4
  have hR : R ⊆ T := filter_subset _ _
  have hb : 0 ≤ badPairs A S t T := by unfold badPairs; positivity
  have hl : r/2 ≤ (T.card : ℝ) := by
    by_contra! h
    nlinarith [sq_nonneg (r/2), mul_self_lt_mul_self (by positivity : (0:ℝ) ≤ T.card) h]
  have hpos : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hl
  refine ⟨R, hR, ?_, fun x hx z hz => ?_⟩
  · have hu : ((T \ R).card : ℝ) * (T.card/4 : ℝ) ≤ badPairs A S t T := by
      calc
        _ = ∑ _x ∈ T \ R, (T.card/4 : ℝ) := by simp
        _ ≤ ∑ x ∈ T \ R, ((bad A S t T x).card : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          have hm := mem_sdiff.mp hx
          exact le_of_not_ge fun h => hm.2 (mem_filter.mpr ⟨hm.1, h⟩)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
    rw [card_sdiff_of_subset hR, Nat.cast_sub (card_le_card hR)] at hu
    have hh : (T.card : ℝ)/2 ≤ R.card := by
      apply le_of_mul_le_mul_right _ hpos
      nlinarith [sq_nonneg r, sq_nonneg (T.card : ℝ)]
    linarith
  · let U := T \ (bad A S t T x ∪ bad A S t T z)
    refine ⟨U, ?_, fun y hy => ?_⟩
    · have ht : (T.card : ℝ) ≤ (U.card : ℝ) +
          (bad A S t T x).card + (bad A S t T z).card := by
        have hc := card_union_le (bad A S t T x) (bad A S t T z)
        have hu := card_le_card_sdiff_add_card (s := T) (t := bad A S t T x ∪ bad A S t T z)
        dsimp [U]
        exact_mod_cast (by omega : T.card ≤
          (T \ (bad A S t T x ∪ bad A S t T z)).card +
          (bad A S t T x).card + (bad A S t T z).card)
      linarith [(mem_filter.mp hx).2, (mem_filter.mp hz).2]
    · obtain ⟨hyT, hny⟩ := mem_sdiff.mp hy
      constructor
      · exact le_of_not_gt fun h => hny (mem_union_left _ (mem_filter.mpr ⟨hyT, h⟩))
      · exact le_of_not_gt fun h => hny (mem_union_right _ (mem_filter.mpr ⟨hyT, h⟩))

def wordValue (p : (G × G) × (G × G)) : G :=
  p.1.1 - p.1.2 + (p.2.1 - p.2.2)

def words (S : Finset G) : Finset ((G × G) × (G × G)) := (S ×ˢ S) ×ˢ (S ×ˢ S)

omit [DecidableEq G] in
theorem neg_self [Module F G] (x : G) : -x = x := by
  simpa only [neg_smul, one_smul] using congrArg (fun t : F => t • x) (ZMod.neg_eq_self_mod_two 1)

/-- Count walks for a single endpoint pair. The decoded value depends only on
the four edge labels. The first endpoint is fixed for injectivity. -/
theorem four_step [Module F G] (A S U : Finset G) (x z : G) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ y ∈ U, t ≤ ((common A S x y).card : ℝ) ∧ t ≤ ((common A S z y).card : ℝ)) :
    U.card * t^2 ≤ (((words S).filter fun p => wordValue p = x+z).card : ℝ) := by
  let walks := U.sigma fun y => common A S x y ×ˢ common A S z y
  let enc : (Σ _ : G, G × G) → (G × G) × (G × G) :=
    fun ⟨y,b,c⟩ => ((x+b,y+b),(y+c,z+c))
  have hinj : Function.Injective enc := by
    rintro ⟨y,b,c⟩ ⟨w,b',c'⟩ he
    simp only [enc, Prod.mk.injEq] at he
    obtain rfl := add_left_cancel he.1.1
    obtain rfl := add_left_cancel he.2.2
    obtain rfl := add_right_cancel he.1.2
    rfl
  have hc : walks.card ≤ ((words S).filter fun p => wordValue p = x+z).card := by
    refine card_le_card_of_injOn enc ?_ hinj.injOn
    rintro ⟨y,b,c⟩ hp
    obtain ⟨_, hbc⟩ := mem_sigma.mp hp
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    obtain ⟨_,hxb,hyb⟩ := mem_filter.mp hb
    obtain ⟨_,hzc,hyc⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hxb,hyb⟩,mem_product.mpr ⟨hyc,hzc⟩⟩
    · change x+b-(y+b)+(y+c-(z+c)) = x+z
      rw [show x+b-(y+b)+(y+c-(z+c)) = x-z by abel, sub_eq_add_neg, neg_self]
  calc
    _ = ∑ _y ∈ U, t^2 := by simp
    _ ≤ (walks.card : ℝ) := by
      simp only [walks, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul, sq]
      exact sum_le_sum fun y hy => mul_le_mul (h y hy).1 (h y hy).2 ht (by positivity)
    _ ≤ _ := by exact_mod_cast hc

theorem walk_doubling [Module F G] (A S : Finset G) {v N : ℝ} (hv : 0 < v) (hN : 0 < N)
    (hA : (A.card : ℝ) ≤ N) (hS : (S.card : ℝ) ≤ N/v)
    (he : v * N ^ 2 ≤ ∑ b ∈ A, ((nbr A S b).card : ℝ)) :
    ∃ R ⊆ A, v*N/4 ≤ (R.card : ℝ) ∧ ((R+R).card : ℝ) ≤ 2^18 / v^10 * R.card := by
  obtain ⟨T,hTA,hT⟩ := dense_nbr A S hv hN hA he
  obtain ⟨R,hRT,hR,hw⟩ := prune A S T (by positivity : 0 < v*N) hT
  refine ⟨R, hRT.trans hTA, hR, ?_⟩
  let t := v^2*N/128
  have ht : 0 < t := by dsimp [t]; positivity
  have hbound : ((R+R).card : ℝ) * (v*N/4 * t^2) ≤ (N/v)^4 := by
    calc
      _ = ∑ _s ∈ R+R, v*N/4 * t^2 := by simp
      _ ≤ ∑ s ∈ R+R, (((words S).filter fun p => wordValue p = s).card : ℝ) := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨x,hx,z,hz,rfl⟩ := Finset.mem_add.mp hs
        obtain ⟨U,hU,hu⟩ := hw x hx z hz
        exact (mul_le_mul_of_nonneg_right hU (sq_nonneg t)).trans
          (four_step A S U x z ht.le hu)
      _ ≤ ((words S).card : ℝ) := by
        rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
        exact_mod_cast card_filter_le _ _
      _ = (S.card : ℝ) ^ 4 := by simp only [words, card_product, Nat.cast_mul]; ring
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ (show 0 < v*N/4 * t^2 by positivity)
  calc
    _ ≤ (N/v)^4 := hbound
    _ = 2^18 / v^10 * (v*N/4) * (v*N/4 * t^2) := by dsimp [t]; field_simp; ring
    _ ≤ _ := by gcongr

theorem bsg [Module F G] [Fintype G] (A : Finset G) {v N : ℝ} (hv : 0 < v) (hN : 0 < N)
    (hA : (A.card : ℝ) ≤ N) (he : 2 * v * N ^ 3 ≤ energy A) :
    ∃ R ⊆ A, v*N/4 ≤ (R.card : ℝ) ∧ ((R+R).card : ℝ) ≤ 2^18 / v^10 * R.card := by
  obtain ⟨S,hS,hedge⟩ := popular_sums A hv hN hA he
  exact walk_doubling A S hv hN hA hS hedge

end Walk

end K2.FourierPFR

#print axioms K2.FourierPFR.fourth_moment_energy
#print axioms K2.FourierPFR.bsg
