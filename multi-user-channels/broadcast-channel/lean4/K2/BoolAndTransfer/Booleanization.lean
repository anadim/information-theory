module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace K2.BoolAndTransfer

/-! ## Section 1: Finite Free Games and Threshold Booleanization -/

namespace Poly

/-- A finite rational two-player free game with independent uniform questions and
nonnegative rational payoff `num x y a b / denom ≤ 1`. -/
structure RatFreeGame (X Y A B : Type*) where
  denom : ℕ
  denom_pos : 0 < denom
  num : X → Y → A → B → ℕ
  num_le : ∀ x y a b, num x y a b ≤ denom

/-- A finite Boolean two-player free game with independent uniform questions. -/
structure BoolFreeGame (X Y A B : Type*) where
  pred : X → Y → A → B → Bool

/-- View a Boolean free game as a rational free game with denominator `1`. -/
def BoolFreeGame.toRat {X Y A B : Type*} (H : BoolFreeGame X Y A B) : RatFreeGame X Y A B where
  denom := 1
  denom_pos := Nat.one_pos
  num x y a b := if H.pred x y a b then 1 else 0
  num_le x y a b := by split_ifs <;> omega

section FreeGameValues

variable {X Y A B : Type*}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [DecidableEq X] [DecidableEq Y]

/-- Real payoff weight `num / denom ∈ [0, 1]` of a rational free game. -/
def RatFreeGame.weight (G : RatFreeGame X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (G.num x y a b : ℝ) / (G.denom : ℝ)

lemma RatFreeGame.weight_nonneg (G : RatFreeGame X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ G.weight x y a b := by
  unfold RatFreeGame.weight
  positivity

lemma RatFreeGame.weight_le_one (G : RatFreeGame X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    G.weight x y a b ≤ 1 := by
  unfold RatFreeGame.weight
  have hd : (0 : ℝ) < (G.denom : ℝ) := by exact_mod_cast G.denom_pos
  rw [div_le_one hd]
  exact_mod_cast G.num_le x y a b

/-- All-win `n`-fold repetition score of a deterministic strategy pair `(f, g)`. -/
def ratScore (G : RatFreeGame X Y A B) (n : ℕ)
    (f : (Fin n → X) → (Fin n → A)) (g : (Fin n → Y) → (Fin n → B)) : ℝ :=
  ((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, G.weight (x i) (y i) (f x i) (g y i)

lemma ratScore_nonneg (G : RatFreeGame X Y A B) (n : ℕ) (f g) :
    0 ≤ ratScore G n f g := by
  unfold ratScore
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro y _
    exact Finset.prod_nonneg fun i _ => G.weight_nonneg _ _ _ _

lemma ratScore_le_one (G : RatFreeGame X Y A B) (n : ℕ) (f g) :
    ratScore G n f g ≤ 1 := by
  unfold ratScore
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) ^ n := by positivity
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) ^ n := by positivity
  have hsum :
      ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, G.weight (x i) (y i) (f x i) (g y i) ≤
        (Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n := by
    calc
      ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, G.weight (x i) (y i) (f x i) (g y i)
          ≤ ∑ _x : Fin n → X, ∑ _y : Fin n → Y, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            apply Finset.sum_le_sum; intro y _
            have hprod1 : ∀ (s : Finset (Fin n)),
                ∏ i ∈ s, G.weight (x i) (y i) (f x i) (g y i) ≤ 1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have h0 : 0 ≤ ∏ i ∈ s, G.weight (x i) (y i) (f x i) (g y i) :=
                  Finset.prod_nonneg fun i _ => G.weight_nonneg _ _ _ _
                have ha0 := G.weight_nonneg (x a) (y a) (f x a) (g y a)
                have ha1 := G.weight_le_one (x a) (y a) (f x a) (g y a)
                nlinarith
            exact hprod1 Finset.univ
      _ = (Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n := by
            simp [Fintype.card_pi, Fintype.card_fin]
  calc
    ((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, G.weight (x i) (y i) (f x i) (g y i)
        ≤ ((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n)⁻¹ *
            ((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n) := by
          gcongr
    _ = 1 := inv_mul_cancel₀ (mul_pos hX hY).ne'

/-- Optimal deterministic `n`-fold repetition value `v_n(G)`. -/
def ratVal (G : RatFreeGame X Y A B) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : ((Fin n → X) → (Fin n → A)) × ((Fin n → Y) → (Fin n → B)) =>
      ratScore G n p.1 p.2)

lemma ratScore_le_ratVal (G : RatFreeGame X Y A B) (n : ℕ) (f g) :
    ratScore G n f g ≤ ratVal G n :=
  Finset.le_sup' (f := fun p : ((Fin n → X) → (Fin n → A)) × ((Fin n → Y) → (Fin n → B)) =>
    ratScore G n p.1 p.2) (Finset.mem_univ (f, g))

lemma ratVal_le_iff (G : RatFreeGame X Y A B) (n : ℕ) {c : ℝ} :
    ratVal G n ≤ c ↔ ∀ f g, ratScore G n f g ≤ c := by
  unfold ratVal
  rw [Finset.sup'_le_iff]
  constructor
  · intro h f g; exact h (f, g) (Finset.mem_univ _)
  · intro h p _; exact h p.1 p.2

lemma ratVal_attained (G : RatFreeGame X Y A B) (n : ℕ) :
    ∃ f g, ratScore G n f g = ratVal G n := by
  obtain ⟨⟨f, g⟩, _, hfg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : ((Fin n → X) → (Fin n → A)) × ((Fin n → Y) → (Fin n → B)) =>
      ratScore G n p.1 p.2)
  exact ⟨f, g, hfg.symm⟩

lemma ratVal_nonneg (G : RatFreeGame X Y A B) (n : ℕ) : 0 ≤ ratVal G n := by
  obtain ⟨f, g, hfg⟩ := ratVal_attained G n
  rw [← hfg]
  exact ratScore_nonneg G n f g

lemma ratVal_le_one (G : RatFreeGame X Y A B) (n : ℕ) : ratVal G n ≤ 1 :=
  (ratVal_le_iff G n).2 fun f g => ratScore_le_one G n f g

/-- Helper equivalence splitting `Fin (m + n) → α` into `(Fin m → α) × (Fin n → α)`. -/
def piAddEquiv (α : Type*) (m n : ℕ) : (Fin (m + n) → α) ≃ (Fin m → α) × (Fin n → α) where
  toFun x := (fun i => x (finSumFinEquiv (Sum.inl i)), fun j => x (finSumFinEquiv (Sum.inr j)))
  invFun p t := Sum.elim p.1 p.2 (finSumFinEquiv.symm t)
  left_inv x := by
    funext t
    cases h : finSumFinEquiv.symm t with
    | inl i =>
      have ht : finSumFinEquiv (Sum.inl i) = t := by
        simpa [h] using finSumFinEquiv.apply_symm_apply t
      dsimp only
      rw [h]; dsimp only [Sum.elim]; rw [ht]
    | inr j =>
      have ht : finSumFinEquiv (Sum.inr j) = t := by
        simpa [h] using finSumFinEquiv.apply_symm_apply t
      dsimp only
      rw [h]; dsimp only [Sum.elim]; rw [ht]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i <;> simp

/-- Supermultiplicativity of `v_n(G)` by concatenating strategies. -/
theorem ratVal_supermul (G : RatFreeGame X Y A B) (m n : ℕ) :
    ratVal G m * ratVal G n ≤ ratVal G (m + n) := by
  obtain ⟨f1, g1, h1⟩ := ratVal_attained G m
  obtain ⟨f2, g2, h2⟩ := ratVal_attained G n
  rw [← h1, ← h2]
  let f : (Fin (m + n) → X) → (Fin (m + n) → A) := fun x =>
    (piAddEquiv A m n).symm (f1 (piAddEquiv X m n x).1, f2 (piAddEquiv X m n x).2)
  let g : (Fin (m + n) → Y) → (Fin (m + n) → B) := fun y =>
    (piAddEquiv B m n).symm (g1 (piAddEquiv Y m n y).1, g2 (piAddEquiv Y m n y).2)
  have hconcat : ratScore G (m + n) f g = ratScore G m f1 g1 * ratScore G n f2 g2 := by
    unfold ratScore
    have hsum :
        (∑ x : Fin (m + n) → X, ∑ y : Fin (m + n) → Y,
            ∏ t : Fin (m + n), G.weight (x t) (y t) (f x t) (g y t)) =
          (∑ x1 : Fin m → X, ∑ y1 : Fin m → Y,
            ∏ i : Fin m, G.weight (x1 i) (y1 i) (f1 x1 i) (g1 y1 i)) *
          (∑ x2 : Fin n → X, ∑ y2 : Fin n → Y,
            ∏ j : Fin n, G.weight (x2 j) (y2 j) (f2 x2 j) (g2 y2 j)) := by
      rw [← Equiv.sum_comp (piAddEquiv X m n).symm]
      simp_rw [← Equiv.sum_comp (piAddEquiv Y m n).symm]
      have hterm : ∀ (x : (Fin m → X) × (Fin n → X)) (y : (Fin m → Y) × (Fin n → Y)),
          (∏ t : Fin (m + n),
              G.weight ((piAddEquiv X m n).symm x t) ((piAddEquiv Y m n).symm y t)
                (f ((piAddEquiv X m n).symm x) t) (g ((piAddEquiv Y m n).symm y) t)) =
            (∏ i : Fin m, G.weight (x.1 i) (y.1 i) (f1 x.1 i) (g1 y.1 i)) *
            (∏ j : Fin n, G.weight (x.2 j) (y.2 j) (f2 x.2 j) (g2 y.2 j)) := by
        intro x y
        rw [← Equiv.prod_comp finSumFinEquiv]
        rw [Fintype.prod_sum_type]
        congr 1
        · apply Finset.prod_congr rfl; intro i _
          simp [f, g, piAddEquiv]
        · apply Finset.prod_congr rfl; intro j _
          simp [f, g, piAddEquiv]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.mul_sum]
    rw [hsum]
    simp only [pow_add]
    ring
  rw [← hconcat]
  exact ratScore_le_ratVal G (m + n) f g

theorem ratVal_pow_le_mul (G : RatFreeGame X Y A B) (m k : ℕ) :
    (ratVal G m) ^ k ≤ ratVal G (k * m) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    have h0 : ratScore G 0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) = 1 := by
      unfold ratScore
      simp [Fintype.card_pi]
    have hle := ratScore_le_ratVal G 0 (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    linarith
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    calc
      (ratVal G m) ^ k * ratVal G m ≤ ratVal G (k * m) * ratVal G m :=
        mul_le_mul_of_nonneg_right ih (ratVal_nonneg G m)
      _ ≤ ratVal G (k * m + m) := ratVal_supermul G (k * m) m

/-- Parallel repetition root `r(G) = sup_{n ≥ 1} v_n(G)^{1/n}`. -/
def ratRoot (G : RatFreeGame X Y A B) : ℝ :=
  ⨆ n : ℕ, (ratVal G (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))

lemma ratRoot_bddAbove (G : RatFreeGame X Y A B) :
    BddAbove (Set.range fun n : ℕ => (ratVal G (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact Real.rpow_le_one (ratVal_nonneg G (n + 1)) (ratVal_le_one G (n + 1)) (by positivity)

lemma ratRoot_nonneg (G : RatFreeGame X Y A B) : 0 ≤ ratRoot G := by
  unfold ratRoot
  refine le_trans ?_ (le_ciSup (ratRoot_bddAbove G) 0)
  exact Real.rpow_nonneg (ratVal_nonneg G 1) _

lemma ratRoot_le_one (G : RatFreeGame X Y A B) : ratRoot G ≤ 1 := by
  unfold ratRoot
  apply ciSup_le
  intro n
  exact Real.rpow_le_one (ratVal_nonneg G (n + 1)) (ratVal_le_one G (n + 1)) (by positivity)

lemma ratVal_rpow_le_ratRoot (G : RatFreeGame X Y A B) {n : ℕ} (hn : 1 ≤ n) :
    (ratVal G n) ^ ((1 : ℝ) / (n : ℝ)) ≤ ratRoot G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact le_ciSup (ratRoot_bddAbove G) m

lemma ratVal_le_ratRoot_pow (G : RatFreeGame X Y A B) {n : ℕ} (hn : 1 ≤ n) :
    ratVal G n ≤ (ratRoot G) ^ n := by
  have h1 := ratVal_rpow_le_ratRoot G hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ ratVal G n := ratVal_nonneg G n
  have hpow : ((ratVal G n) ^ ((1 : ℝ) / (n : ℝ))) ^ (n : ℝ) ≤ (ratRoot G) ^ (n : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h1 hn_pos.le
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hn_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

lemma le_ratRoot_of_pow_le_ratVal (G : RatFreeGame X Y A B) {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (h : u ^ n ≤ ratVal G n) :
    u ≤ ratRoot G := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (u ^ (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ≤ (ratVal G n) ^ ((1 : ℝ) / (n : ℝ)) := by
    apply Real.rpow_le_rpow (Real.rpow_nonneg hu _) _ (by positivity)
    simpa [Real.rpow_natCast] using h
  rw [← Real.rpow_mul hu, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
  exact h1.trans (ratVal_rpow_le_ratRoot G hn)

lemma ratRoot_le_of_ratVal_le_pow (G : RatFreeGame X Y A B) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ n, 1 ≤ n → ratVal G n ≤ u ^ n) :
    ratRoot G ≤ u := by
  unfold ratRoot
  apply ciSup_le
  intro m
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (ratVal G (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      (u ^ ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow (ratVal_nonneg G (m + 1)) _ (by positivity)
    rw [Real.rpow_natCast]
    exact h (m + 1) (Nat.succ_pos m)
  rw [← Real.rpow_mul hu, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
  exact h1

/-- Repetition score, value, and root for Boolean free games. -/
abbrev boolScore (H : BoolFreeGame X Y A B) := ratScore H.toRat
abbrev boolVal (H : BoolFreeGame X Y A B) := ratVal H.toRat
abbrev boolRoot (H : BoolFreeGame X Y A B) := ratRoot H.toRat

lemma BoolFreeGame.toRat_weight (H : BoolFreeGame X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    H.toRat.weight x y a b = if H.pred x y a b then 1 else 0 := by
  unfold RatFreeGame.weight BoolFreeGame.toRat
  cases h : H.pred x y a b <;> simp [h]

end FreeGameValues

/-! ### Threshold Booleanization (broadcast core §6 §5) -/

section ThresholdBooleanization

variable {X Y A B : Type*}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The blocked Boolean free game `H_k` obtained from a rational free game `G` by
grouping `k` copies and revealing a uniform threshold `θ ∈ Fin (G.denom ^ k)` to Alice. -/
def boolBlockGame (G : RatFreeGame X Y A B) (k : ℕ) :
    BoolFreeGame ((Fin k → X) × Fin (G.denom ^ k)) (Fin k → Y) (Fin k → A) (Fin k → B) where
  pred xθ y a b := decide (xθ.2.val < ∏ i : Fin k, G.num (xθ.1 i) (y i) (a i) (b i))

/-- Number of distinct integer numerators in `G`. -/
def distinctNumCount (G : RatFreeGame X Y A B) : ℕ :=
  (Finset.univ.image (fun p : X × Y × A × B => G.num p.1 p.2.1 p.2.2.1 p.2.2.2)).card

/-- Set of all achievable `k`-fold products of numerators of `G`. -/
def blockProducts (G : RatFreeGame X Y A B) (k : ℕ) : Finset ℕ :=
  Finset.univ.image (fun p : (Fin k → X) × (Fin k → Y) × (Fin k → A) × (Fin k → B) =>
    ∏ i : Fin k, G.num (p.1 i) (p.2.1 i) (p.2.2.1 i) (p.2.2.2 i))

lemma prod_num_mem_blockProducts (G : RatFreeGame X Y A B) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A) (b : Fin k → B) :
    (∏ i : Fin k, G.num (x i) (y i) (a i) (b i)) ∈ blockProducts G k :=
  Finset.mem_image.2 ⟨(x, y, a, b), Finset.mem_univ _, rfl⟩

lemma prod_num_le_denom_pow (G : RatFreeGame X Y A B) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A) (b : Fin k → B) :
    (∏ i : Fin k, G.num (x i) (y i) (a i) (b i)) ≤ G.denom ^ k := by
  calc
    ∏ i : Fin k, G.num (x i) (y i) (a i) (b i)
        ≤ ∏ _i : Fin k, G.denom :=
          Finset.prod_le_prod' fun i _ => G.num_le (x i) (y i) (a i) (b i)
    _ = G.denom ^ k := by simp

/-- The number of distinct `k`-fold products of `a` base weights is at most `(k + 1)^a`. -/
theorem blockProducts_card_le (G : RatFreeGame X Y A B) (k : ℕ) :
    (blockProducts G k).card ≤ (k + 1) ^ distinctNumCount G := by
  let S : Finset ℕ :=
    Finset.univ.image (fun p : X × Y × A × B => G.num p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hS : S.card = distinctNumCount G := rfl
  let evalMult : (S → Fin (k + 1)) → ℕ := fun m => ∏ v : S, (v.1 : ℕ) ^ (m v).val
  have hsub : blockProducts G k ⊆ Finset.univ.image evalMult := by
    intro val hval
    rcases Finset.mem_image.1 hval with ⟨⟨x, y, a, b⟩, _, rfl⟩
    let c : Fin k → ℕ := fun i => G.num (x i) (y i) (a i) (b i)
    have hc_mem : ∀ i : Fin k, c i ∈ S := fun i =>
      Finset.mem_image.2 ⟨(x i, y i, a i, b i), Finset.mem_univ _, rfl⟩
    let m : S → Fin (k + 1) := fun v =>
      ⟨(Finset.univ.filter (fun i : Fin k => c i = v.1)).card, by
        have hle : (Finset.univ.filter (fun i : Fin k => c i = v.1)).card ≤
            (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega⟩
    refine Finset.mem_image.2 ⟨m, Finset.mem_univ _, ?_⟩
    show ∏ v : S, (v.1 : ℕ) ^ (Finset.univ.filter (fun i : Fin k => c i = v.1)).card =
      ∏ i : Fin k, c i
    rw [Finset.prod_coe_sort S (fun v => v ^ (Finset.univ.filter (fun i : Fin k => c i = v)).card)]
    have hfiber := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
      (t := S) (g := c) (fun i _ => hc_mem i) (f := c)
    rw [← hfiber]
    apply Finset.prod_congr rfl
    intro v _
    have hconst : ∏ i ∈ Finset.univ.filter (fun i : Fin k => c i = v), c i =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin k => c i = v), v := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (Finset.mem_filter.1 hi).2
    rw [hconst, Finset.prod_const]
  calc
    (blockProducts G k).card ≤ (Finset.univ.image evalMult).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S → Fin (k + 1))).card := Finset.card_image_le
    _ = (k + 1) ^ distinctNumCount G := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS]

/-- Bin index of a threshold `θ`: number of achievable `k`-fold products strictly exceeding `θ`. -/
def thresholdBinIdx (G : RatFreeGame X Y A B) (k : ℕ) (θ : Fin (G.denom ^ k)) : ℕ :=
  ((blockProducts G k).filter (fun p => θ.val < p)).card

/-- Set of nonempty threshold bins. -/
def blockBins (G : RatFreeGame X Y A B) (k : ℕ) : Finset ℕ :=
  haveI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  Finset.univ.image (thresholdBinIdx G k)

/-- Number of actual nonempty threshold bins `B_k`. -/
def blockBinCount (G : RatFreeGame X Y A B) (k : ℕ) : ℕ :=
  (blockBins G k).card

lemma blockBinCount_pos (G : RatFreeGame X Y A B) (k : ℕ) : 0 < blockBinCount G k := by
  haveI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  unfold blockBinCount blockBins
  exact Finset.card_pos.2 (Finset.univ_nonempty.image _)

lemma blockBinCount_le (G : RatFreeGame X Y A B) (k : ℕ) :
    blockBinCount G k ≤ 1 + (k + 1) ^ distinctNumCount G := by
  have hsub : blockBins G k ⊆ Finset.range ((blockProducts G k).card + 1) := by
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨θ, _, rfl⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  calc
    blockBinCount G k ≤ (Finset.range ((blockProducts G k).card + 1)).card :=
      Finset.card_le_card hsub
    _ = (blockProducts G k).card + 1 := Finset.card_range _
    _ ≤ 1 + (k + 1) ^ distinctNumCount G := by
      have := blockProducts_card_le G k
      omega

/-- Two thresholds in the same bin agree on every comparison against `blockProducts G k`. -/
theorem thresholdBinIdx_agree (G : RatFreeGame X Y A B) (k : ℕ)
    {θ₁ θ₂ : Fin (G.denom ^ k)} (h : thresholdBinIdx G k θ₁ = thresholdBinIdx G k θ₂)
    {p : ℕ} (hp : p ∈ blockProducts G k) :
    (θ₁.val < p) ↔ (θ₂.val < p) := by
  unfold thresholdBinIdx at h
  have hsets :
      (blockProducts G k).filter (fun q => θ₁.val < q) =
        (blockProducts G k).filter (fun q => θ₂.val < q) := by
    rcases le_total θ₁.val θ₂.val with hle | hle
    · refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq h)).symm
      intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hq1, hq2⟩
      exact Finset.mem_filter.2 ⟨hq1, lt_of_le_of_lt hle hq2⟩
    · refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq h.symm)
      intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hq1, hq2⟩
      exact Finset.mem_filter.2 ⟨hq1, lt_of_le_of_lt hle hq2⟩
  have hmem := Finset.ext_iff.1 hsets p
  simpa [Finset.mem_filter, hp] using hmem

/-- Reindexing equivalence `(Fin j → Fin k → α) ≃ (Fin (k * j) → α)`. -/
def blockFlattenEquiv (α : Type*) (k j : ℕ) : (Fin j → Fin k → α) ≃ (Fin (k * j) → α) where
  toFun x t := x (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1
  invFun y r i := y (finProdFinEquiv (i, r))
  left_inv x := by
    funext r i
    simp
  right_inv y := by
    funext t
    exact congrArg y (finProdFinEquiv.apply_symm_apply t)

lemma blockFlattenEquiv_finProd (α : Type*) (k j : ℕ) (x : Fin j → Fin k → α)
    (r : Fin j) (i : Fin k) :
    blockFlattenEquiv α k j x (finProdFinEquiv (i, r)) = x r i := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i, r))).2
    (finProdFinEquiv.symm (finProdFinEquiv (i, r))).1 = x r i
  rw [Equiv.symm_apply_apply]

lemma blockFlattenEquiv_symm_apply (α : Type*) (k j : ℕ) (y : Fin (k * j) → α)
    (r : Fin j) (i : Fin k) :
    (blockFlattenEquiv α k j).symm y r i = y (finProdFinEquiv (i, r)) := rfl

/-- Exact threshold counting identity: `∑_{θ : Fin D} 1[θ < N] = N` for `N ≤ D`. -/
lemma sum_threshold_indicator {D N : ℕ} (hN : N ≤ D) :
    (∑ θ : Fin D, (if θ.val < N then (1 : ℝ) else 0)) = (N : ℝ) := by
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun θ : Fin D => θ.val < N)).card = N := by
    have heq : (Finset.univ.filter (fun θ : Fin D => θ.val < N)).image Fin.val =
        Finset.range N := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨θ, hθ, rfl⟩; exact hθ
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hN⟩, hm, rfl⟩
    have hinj : Set.InjOn Fin.val (Finset.univ.filter (fun θ : Fin D => θ.val < N) : Set (Fin D)) :=
      fun _ _ _ _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj, heq, Finset.card_range]
  exact_mod_cast hcard

/-- Helper: splitting `Fin j → (α × β)` into `(Fin j → α) × (Fin j → β)`. -/
def piProdEquiv (α β : Type*) (j : ℕ) : (Fin j → α × β) ≃ (Fin j → α) × (Fin j → β) where
  toFun f := (fun r => (f r).1, fun r => (f r).2)
  invFun p r := (p.1 r, p.2 r)
  left_inv f := by funext r; exact Prod.eta (f r)
  right_inv p := by rcases p with ⟨p1, p2⟩; rfl

/-- Threshold Booleanization lower bound: `v_{k*j}(G) ≤ v_j(H_k)`. -/
theorem ratVal_mul_le_boolBlockVal (G : RatFreeGame X Y A B) (k j : ℕ) :
    letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
    ratVal G (k * j) ≤ boolVal (boolBlockGame G k) j := by
  letI hDne : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  obtain ⟨f, g, hfg⟩ := ratVal_attained G (k * j)
  rw [← hfg]
  let fH : (Fin j → (Fin k → X) × Fin (G.denom ^ k)) → (Fin j → Fin k → A) :=
    fun xθ => (blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j (fun r => (xθ r).1)))
  let gH : (Fin j → Fin k → Y) → (Fin j → Fin k → B) :=
    fun y => (blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y))
  have hscore : boolScore (boolBlockGame G k) j fH gH = ratScore G (k * j) f g := by
    unfold boolScore ratScore
    simp only [BoolFreeGame.toRat_weight, boolBlockGame, decide_eq_true_eq]
    rw [← Equiv.sum_comp (piProdEquiv (Fin k → X) (Fin (G.denom ^ k)) j).symm]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin j → Fin (G.denom ^ k))))]
    have hinner : ∀ (x : Fin j → Fin k → X) (y : Fin j → Fin k → Y),
        (∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i)
                      ((blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j x)) r i)
                      ((blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y)) r i)
                then (1 : ℝ) else 0)) =
          (G.denom : ℝ) ^ (k * j) *
            ∏ t : Fin (k * j),
              G.weight (blockFlattenEquiv X k j x t) (blockFlattenEquiv Y k j y t)
                (f (blockFlattenEquiv X k j x) t) (g (blockFlattenEquiv Y k j y) t) := by
      intro x y
      rw [← Fintype.prod_sum (fun r (t : Fin (G.denom ^ k)) =>
        if t.val < ∏ i : Fin k,
              G.num (x r i) (y r i)
                ((blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j x)) r i)
                ((blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y)) r i)
          then (1 : ℝ) else 0)]
      have hfac : ∀ r : Fin j,
          (∑ t : Fin (G.denom ^ k),
            (if t.val < ∏ i : Fin k,
                  G.num (x r i) (y r i)
                    ((blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j x)) r i)
                    ((blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y)) r i)
              then (1 : ℝ) else 0)) =
            (∏ i : Fin k,
              (G.num (x r i) (y r i)
                ((blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j x)) r i)
                ((blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y)) r i) : ℝ)) := by
        intro r
        rw [sum_threshold_indicator (prod_num_le_denom_pow G k _ _ _ _)]
        push_cast
        rfl
      simp_rw [hfac]
      have hprod_eq :
          (∏ r : Fin j, ∏ i : Fin k,
              (G.num (x r i) (y r i)
                ((blockFlattenEquiv A k j).symm (f (blockFlattenEquiv X k j x)) r i)
                ((blockFlattenEquiv B k j).symm (g (blockFlattenEquiv Y k j y)) r i) : ℝ)) =
            ∏ t : Fin (k * j),
              (G.num (blockFlattenEquiv X k j x t) (blockFlattenEquiv Y k j y t)
                (f (blockFlattenEquiv X k j x) t) (g (blockFlattenEquiv Y k j y) t) : ℝ) := by
        rw [← Equiv.prod_comp finProdFinEquiv]
        rw [Fintype.prod_prod_type_right]
        apply Finset.prod_congr rfl; intro r _
        apply Finset.prod_congr rfl; intro i _
        rw [blockFlattenEquiv_finProd, blockFlattenEquiv_finProd,
          blockFlattenEquiv_symm_apply, blockFlattenEquiv_symm_apply]
      rw [hprod_eq]
      have hd_ne : (G.denom : ℝ) ≠ 0 := by exact_mod_cast G.denom_pos.ne'
      simp only [RatFreeGame.weight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hd_ne)]
    have hsymm : ∀ (x : Fin j → Fin k → X) (θ : Fin j → Fin (G.denom ^ k)) (r : Fin j),
        (piProdEquiv (Fin k → X) (Fin (G.denom ^ k)) j).symm (x, θ) r = (x r, θ r) :=
      fun _ _ _ => rfl
    dsimp only [fH, gH]
    simp only [hsymm]
    simp_rw [hinner]
    simp_rw [← Finset.mul_sum]
    rw [Equiv.sum_comp (blockFlattenEquiv X k j) (fun x => ∑ y, ∏ t,
      G.weight (x t) (blockFlattenEquiv Y k j y t) (f x t) (g (blockFlattenEquiv Y k j y) t))]
    have hsumY : ∀ x : Fin (k * j) → X,
        (∑ y : Fin j → Fin k → Y, ∏ t,
          G.weight (x t) (blockFlattenEquiv Y k j y t) (f x t) (g (blockFlattenEquiv Y k j y) t)) =
        ∑ y : Fin (k * j) → Y, ∏ t, G.weight (x t) (y t) (f x t) (g y t) := fun x =>
      Equiv.sum_comp (blockFlattenEquiv Y k j) (fun y => ∏ t, G.weight (x t) (y t) (f x t) (g y t))
    simp_rw [hsumY]
    have hcard :
        ((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
          (Fintype.card (Fin k → Y) : ℝ) ^ j) =
        ((Fintype.card X : ℝ) ^ (k * j) * (Fintype.card Y : ℝ) ^ (k * j)) *
          (G.denom : ℝ) ^ (k * j) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    rw [hcard, mul_inv, mul_assoc, ← mul_assoc ((G.denom : ℝ) ^ (k * j))⁻¹]
    have hdk_ne : (G.denom : ℝ) ^ (k * j) ≠ 0 := by
      exact pow_ne_zero _ (by exact_mod_cast G.denom_pos.ne')
    rw [inv_mul_cancel₀ hdk_ne, one_mul]
  rw [← hscore]
  exact ratScore_le_ratVal (boolBlockGame G k).toRat j fH gH

/-- Threshold Booleanization upper bound: `v_j(H_k) ≤ B_k^j * v_{k*j}(G)`. -/
theorem boolBlockVal_le_mul_ratVal (G : RatFreeGame X Y A B) (k j : ℕ) :
    letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
    boolVal (boolBlockGame G k) j ≤ (blockBinCount G k : ℝ) ^ j * ratVal G (k * j) := by
  letI hDne : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  rw [ratVal_le_iff]
  intro fH gH
  let binSet : ℕ → Finset (Fin (G.denom ^ k)) := fun b =>
    Finset.univ.filter (fun θ : Fin (G.denom ^ k) => thresholdBinIdx G k θ = b)
  have hbinSet_pos : ∀ θ : Fin (G.denom ^ k), 0 < (binSet (thresholdBinIdx G k θ)).card := by
    intro θ
    exact Finset.card_pos.2 ⟨θ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  let W : (Fin j → Fin (G.denom ^ k)) → ℝ := fun t =>
    ∏ r : Fin j, ((binSet (thresholdBinIdx G k (t r))).card : ℝ)⁻¹
  have hW_nonneg : ∀ t, 0 ≤ W t := fun t => Finset.prod_nonneg fun r _ => by positivity
  -- Step 1: `∑ t, W t = B_k ^ j`.
  have hsum_W : (∑ t : Fin j → Fin (G.denom ^ k), W t) = (blockBinCount G k : ℝ) ^ j := by
    change (∑ t : Fin j → Fin (G.denom ^ k),
      ∏ r : Fin j, ((binSet (thresholdBinIdx G k (t r))).card : ℝ)⁻¹) = _
    rw [← Fintype.prod_sum (fun (_ : Fin j) (t0 : Fin (G.denom ^ k)) =>
      ((binSet (thresholdBinIdx G k t0)).card : ℝ)⁻¹)]
    have hone : (∑ t0 : Fin (G.denom ^ k), ((binSet (thresholdBinIdx G k t0)).card : ℝ)⁻¹) =
        (blockBinCount G k : ℝ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (G.denom ^ k))))
        (t := blockBins G k)
        (g := thresholdBinIdx G k)
        (fun θ _ => Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩)
        (f := fun θ => ((binSet (thresholdBinIdx G k θ)).card : ℝ)⁻¹)
      rw [← hfib]
      have hconst : ∀ b ∈ blockBins G k,
          (∑ θ ∈ binSet b, ((binSet (thresholdBinIdx G k θ)).card : ℝ)⁻¹) = 1 := by
        intro b hb
        rcases Finset.mem_image.1 hb with ⟨θ0, _, rfl⟩
        have hpos : ((binSet (thresholdBinIdx G k θ0)).card : ℝ) ≠ 0 := by
          exact_mod_cast (hbinSet_pos θ0).ne'
        have hrew : (∑ θ ∈ binSet (thresholdBinIdx G k θ0),
            ((binSet (thresholdBinIdx G k θ)).card : ℝ)⁻¹) =
            ∑ _θ ∈ binSet (thresholdBinIdx G k θ0),
              ((binSet (thresholdBinIdx G k θ0)).card : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro θ hθ
          rw [(Finset.mem_filter.1 hθ).2]
        rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]
      calc
        ∑ b ∈ blockBins G k, ∑ θ ∈ binSet b, ((binSet (thresholdBinIdx G k θ)).card : ℝ)⁻¹
            = ∑ _b ∈ blockBins G k, (1 : ℝ) := Finset.sum_congr rfl hconst
        _ = (blockBinCount G k : ℝ) := by simp [blockBinCount]
    simp [hone]
  -- Step 2: For each fictitious threshold vector `t`, define a `(k * j)`-use strategy for `G`.
  let fG : (Fin j → Fin (G.denom ^ k)) → (Fin (k * j) → X) → (Fin (k * j) → A) := fun t x =>
    blockFlattenEquiv A k j (fH (fun r => ((blockFlattenEquiv X k j).symm x r, t r)))
  let gG : (Fin (k * j) → Y) → (Fin (k * j) → B) := fun y =>
    blockFlattenEquiv B k j (gH ((blockFlattenEquiv Y k j).symm y))
  have hupper : (∑ t : Fin j → Fin (G.denom ^ k), W t * ratScore G (k * j) (fG t) gG) ≤
      (blockBinCount G k : ℝ) ^ j * ratVal G (k * j) := by
    calc
      ∑ t, W t * ratScore G (k * j) (fG t) gG
          ≤ ∑ t, W t * ratVal G (k * j) := by
            apply Finset.sum_le_sum; intro t _
            exact mul_le_mul_of_nonneg_left (ratScore_le_ratVal G (k * j) (fG t) gG) (hW_nonneg t)
      _ = (∑ t, W t) * ratVal G (k * j) := by rw [← Finset.sum_mul]
      _ = (blockBinCount G k : ℝ) ^ j * ratVal G (k * j) := by rw [hsum_W]
  -- Step 3: Lower-bound the weighted sum by `boolScore (boolBlockGame G k) j fH gH`.
  suffices hlower : boolScore (boolBlockGame G k) j fH gH ≤
      ∑ t : Fin j → Fin (G.denom ^ k), W t * ratScore G (k * j) (fG t) gG from
    hlower.trans hupper
  -- Expand both sides into sums over `(x, y, t)`.
  have hexpand : ∀ t : Fin j → Fin (G.denom ^ k),
      ratScore G (k * j) (fG t) gG =
        ((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
          (Fintype.card (Fin k → Y) : ℝ) ^ j)⁻¹ *
        ∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
          ∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0) := by
    intro t
    unfold ratScore
    rw [← Equiv.sum_comp (blockFlattenEquiv X k j)]
    simp_rw [← Equiv.sum_comp (blockFlattenEquiv Y k j)]
    have hinner : ∀ (x : Fin j → Fin k → X) (y : Fin j → Fin k → Y),
        (∏ u : Fin (k * j),
            G.weight (blockFlattenEquiv X k j x u) (blockFlattenEquiv Y k j y u)
              (fG t (blockFlattenEquiv X k j x) u) (gG (blockFlattenEquiv Y k j y) u)) =
        ((G.denom : ℝ) ^ (k * j))⁻¹ *
          ∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0) := by
      intro x y
      rw [← Fintype.prod_sum (fun r (θr : Fin (G.denom ^ k)) =>
        if θr.val < ∏ i : Fin k,
              G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
          then (1 : ℝ) else 0)]
      have hfac : ∀ r : Fin j,
          (∑ θr : Fin (G.denom ^ k),
            (if θr.val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0)) =
            ∏ i : Fin k,
              (G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i) : ℝ) := by
        intro r
        rw [sum_threshold_indicator (prod_num_le_denom_pow G k _ _ _ _)]
        push_cast
        rfl
      simp_rw [hfac]
      have hprod_eq :
          (∏ r : Fin j, ∏ i : Fin k,
              (G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i) : ℝ)) =
            ∏ u : Fin (k * j),
              (G.num (blockFlattenEquiv X k j x u) (blockFlattenEquiv Y k j y u)
                (fG t (blockFlattenEquiv X k j x) u) (gG (blockFlattenEquiv Y k j y) u) : ℝ) := by
        rw [← Equiv.prod_comp finProdFinEquiv]
        rw [Fintype.prod_prod_type_right]
        apply Finset.prod_congr rfl; intro r _
        apply Finset.prod_congr rfl; intro i _
        dsimp only [fG, gG]
        simp only [Equiv.symm_apply_apply, blockFlattenEquiv_finProd]
      rw [hprod_eq]
      simp only [RatFreeGame.weight, div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow]
    simp_rw [hinner, ← Finset.mul_sum]
    have hcard :
        ((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
          (Fintype.card (Fin k → Y) : ℝ) ^ j) =
        ((Fintype.card X : ℝ) ^ (k * j) * (Fintype.card Y : ℝ) ^ (k * j)) *
          (G.denom : ℝ) ^ (k * j) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    rw [hcard, mul_inv]
    ring
  simp_rw [hexpand]
  unfold boolScore ratScore
  simp only [BoolFreeGame.toRat_weight, boolBlockGame, decide_eq_true_eq]
  rw [← Equiv.sum_comp (piProdEquiv (Fin k → X) (Fin (G.denom ^ k)) j).symm]
  rw [Fintype.sum_prod_type]
  have hsymm : ∀ (x : Fin j → Fin k → X) (t : Fin j → Fin (G.denom ^ k)),
      (piProdEquiv (Fin k → X) (Fin (G.denom ^ k)) j).symm (x, t) = fun s => (x s, t s) :=
    fun _ _ => rfl
  simp only [hsymm]
  -- Move the normalizing constant out of the `t`-sum on the RHS.
  have hrhs :
      (∑ t : Fin j → Fin (G.denom ^ k),
        W t * (((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
            (Fintype.card (Fin k → Y) : ℝ) ^ j)⁻¹ *
          ∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
            ∑ θ : Fin j → Fin (G.denom ^ k),
              ∏ r : Fin j,
                (if (θ r).val < ∏ i : Fin k,
                      G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                  then (1 : ℝ) else 0))) =
      ((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
          (Fintype.card (Fin k → Y) : ℝ) ^ j)⁻¹ *
        ∑ x : Fin j → Fin k → X, ∑ t : Fin j → Fin (G.denom ^ k), ∑ y : Fin j → Fin k → Y,
          W t * ∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0) := by
    have hpull : ∀ t : Fin j → Fin (G.denom ^ k),
        W t * (((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
            (Fintype.card (Fin k → Y) : ℝ) ^ j)⁻¹ *
          ∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
            ∑ θ : Fin j → Fin (G.denom ^ k),
              ∏ r : Fin j,
                (if (θ r).val < ∏ i : Fin k,
                      G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                  then (1 : ℝ) else 0)) =
        ((Fintype.card ((Fin k → X) × Fin (G.denom ^ k)) : ℝ) ^ j *
            (Fintype.card (Fin k → Y) : ℝ) ^ j)⁻¹ *
          (W t * ∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
            ∑ θ : Fin j → Fin (G.denom ^ k),
              ∏ r : Fin j,
                (if (θ r).val < ∏ i : Fin k,
                      G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                  then (1 : ℝ) else 0)) := fun t => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    congr 1
    have hstep : ∀ t : Fin j → Fin (G.denom ^ k),
        W t * (∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
          ∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0)) =
        ∑ x : Fin j → Fin k → X, ∑ y : Fin j → Fin k → Y,
          W t * ∑ θ : Fin j → Fin (G.denom ^ k),
            ∏ r : Fin j,
              (if (θ r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0) := by
      intro t
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
  rw [hrhs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro t _
  apply Finset.sum_le_sum; intro y _
  -- Pointwise lower bound for fixed `(x, t, y)`: keep only `θ` in the same bin as `t`!
  let matchBins : Finset (Fin j → Fin (G.denom ^ k)) :=
    Finset.univ.filter (fun θ => ∀ r : Fin j, thresholdBinIdx G k (θ r) = thresholdBinIdx G k (t r))
  have hdrop :
      (∑ θ ∈ matchBins,
          ∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0)) ≤
      ∑ θ : Fin j → Fin (G.denom ^ k),
          ∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro θ
    exact Finset.prod_nonneg fun r _ => by split_ifs <;> norm_num
  have hconst_match :
      (∑ θ ∈ matchBins,
          ∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0)) =
      (matchBins.card : ℝ) *
        ∏ r : Fin j,
          (if (t r).val < ∏ i : Fin k,
                G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
            then (1 : ℝ) else 0) := by
    have heq : ∀ θ ∈ matchBins,
        (∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0)) =
        ∏ r : Fin j,
            (if (t r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0) := by
      intro θ hθ
      have hbin := (Finset.mem_filter.1 hθ).2
      apply Finset.prod_congr rfl; intro r _
      have hag := thresholdBinIdx_agree G k (hbin r)
        (prod_num_mem_blockProducts G k (x r) (y r) (fH (fun s => (x s, t s)) r) (gH y r))
      simp [hag]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hcard_match :
      (matchBins.card : ℝ) = ∏ r : Fin j, ((binSet (thresholdBinIdx G k (t r))).card : ℝ) := by
    have hnat : matchBins.card = ∏ r : Fin j, (binSet (thresholdBinIdx G k (t r))).card := by
      have heq : matchBins = Fintype.piFinset (fun r : Fin j => binSet (thresholdBinIdx G k (t r))) := by
        ext θ
        simp [matchBins, binSet, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
    exact_mod_cast hnat
  have hcancel : W t * (matchBins.card : ℝ) = 1 := by
    rw [hcard_match]
    change (∏ r : Fin j, ((binSet (thresholdBinIdx G k (t r))).card : ℝ)⁻¹) *
        (∏ r : Fin j, ((binSet (thresholdBinIdx G k (t r))).card : ℝ)) = 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r _
    exact inv_mul_cancel₀ (by exact_mod_cast (hbinSet_pos (t r)).ne')
  calc
    ∏ r : Fin j,
        (if (t r).val < ∏ i : Fin k,
              G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
          then (1 : ℝ) else 0)
        = W t * ((matchBins.card : ℝ) *
            ∏ r : Fin j,
              (if (t r).val < ∏ i : Fin k,
                    G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
                then (1 : ℝ) else 0)) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ = W t * ∑ θ ∈ matchBins,
          ∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0) := by
          rw [hconst_match]
    _ ≤ W t * ∑ θ : Fin j → Fin (G.denom ^ k),
          ∏ r : Fin j,
            (if (θ r).val < ∏ i : Fin k,
                  G.num (x r i) (y r i) (fH (fun s => (x s, t s)) r i) (gH y r i)
              then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hdrop (hW_nonneg t)

/-- Elementary `m^2 ≤ 2^m` for `m ≥ 4`. -/
lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h4 : m < 4
    · have : m = 3 := by omega
      subst this
      norm_num
    · have hm4 : 4 ≤ m := by omega
      have ih' := ih hm4
      have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
      calc
        (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        _ ≤ m ^ 2 + m ^ 2 := by omega
        _ = 2 * m ^ 2 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (m + 1) := by ring

/-- Computable block size `k` guaranteeing `k ≥ 4`, `k ≥ gap`, and `(1 + (k + 1)^a)^2 ≤ 2^k`. -/
def chooseBlockSize (a gap : ℕ) : ℕ :=
  2 ^ (2 * a + 4 + gap)

lemma chooseBlockSize_ge_four (a gap : ℕ) : 4 ≤ chooseBlockSize a gap := by
  unfold chooseBlockSize
  calc
    4 ≤ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (2 * a + 4 + gap) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma chooseBlockSize_ge_gap (a gap : ℕ) : gap ≤ chooseBlockSize a gap := by
  unfold chooseBlockSize
  have h1 : 2 * a + 4 + gap ≤ 2 ^ (2 * a + 4 + gap) := le_of_lt (Nat.lt_two_pow_self)
  omega

theorem chooseBlockSize_bin_sq_le (a gap : ℕ) :
    (1 + (chooseBlockSize a gap + 1) ^ a) ^ 2 ≤ 2 ^ chooseBlockSize a gap := by
  set m := 2 * a + 4 + gap
  set k := 2 ^ m
  have hm4 : 4 ≤ m := by omega
  have h1 : 1 ≤ (k + 1) ^ a := Nat.one_le_pow a (k + 1) (Nat.succ_pos k)
  have h2 : (1 + (k + 1) ^ a) ^ 2 ≤ 4 * (k + 1) ^ (2 * a) := by
    have hle : 1 + (k + 1) ^ a ≤ 2 * (k + 1) ^ a := by omega
    calc
      (1 + (k + 1) ^ a) ^ 2 ≤ (2 * (k + 1) ^ a) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 4 * ((k + 1) ^ a) ^ 2 := by ring
      _ = 4 * (k + 1) ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]
  have hk1 : k + 1 ≤ 2 ^ (m + 1) := by
    have hkp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    show 2 ^ m + 1 ≤ 2 ^ (m + 1)
    rw [pow_succ]
    omega
  have h3 : 4 * (k + 1) ^ (2 * a) ≤ 2 ^ (2 + 2 * a * (m + 1)) := by
    calc
      4 * (k + 1) ^ (2 * a) ≤ 2 ^ 2 * (2 ^ (m + 1)) ^ (2 * a) := by
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk1 (2 * a))
      _ = 2 ^ 2 * 2 ^ ((m + 1) * (2 * a)) := by rw [← pow_mul]
      _ = 2 ^ (2 + 2 * a * (m + 1)) := by rw [← pow_add, mul_comm (m + 1) (2 * a)]
  have hexp : 2 + 2 * a * (m + 1) ≤ k := by
    have hsq : m ^ 2 ≤ k := sq_le_two_pow hm4
    have hpoly : 2 + 2 * a * (m + 1) ≤ m ^ 2 := by
      have : m = 2 * a + 4 + gap := rfl
      nlinarith
    omega
  exact h2.trans (h3.trans (Nat.pow_le_pow_right (by norm_num) hexp))

/-- YES branch of threshold Booleanization: `r(G) ≥ u` implies `r(H_k) ≥ u^k`. -/
theorem boolBlock_root_yes (G : RatFreeGame X Y A B) {k n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {u : ℝ} (hu : 0 ≤ u) (h_yes : u ^ n₀ ≤ ratVal G n₀) :
    letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
    u ^ k ≤ boolRoot (boolBlockGame G k) := by
  letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  apply le_ratRoot_of_pow_le_ratVal (boolBlockGame G k).toRat hn₀ (pow_nonneg hu k)
  calc
    (u ^ k) ^ n₀ = (u ^ n₀) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (ratVal G n₀) ^ k := pow_le_pow_left₀ (pow_nonneg hu n₀) h_yes k
    _ ≤ ratVal G (k * n₀) := ratVal_pow_le_mul G n₀ k
    _ ≤ boolVal (boolBlockGame G k) n₀ := ratVal_mul_le_boolBlockVal G k n₀

/-- NO branch of threshold Booleanization: `v_n(G) ≤ (u/4)^n` and `B_k^2 ≤ 2^k`
imply `r(H_k) ≤ 2^{-3k/2} * u^k`. -/
theorem boolBlock_root_no (G : RatFreeGame X Y A B) {k : ℕ}
    {u : ℝ} (hu : 0 ≤ u)
    (h_no : ∀ n, 1 ≤ n → ratVal G n ≤ (u / 4) ^ n)
    (hbin : (1 + (k + 1) ^ distinctNumCount G) ^ 2 ≤ 2 ^ k) :
    letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
    boolRoot (boolBlockGame G k) ≤ (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) * u ^ k := by
  letI : Nonempty (Fin (G.denom ^ k)) := ⟨⟨0, pow_pos G.denom_pos k⟩⟩
  apply ratRoot_le_of_ratVal_le_pow (boolBlockGame G k).toRat (by positivity)
  intro j hj
  by_cases hk0 : k = 0
  · subst hk0
    have hle1 := ratVal_le_one (boolBlockGame G 0).toRat j
    simpa using hle1
  · have hkj : 1 ≤ k * j := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hj
    have hB_sq : ((blockBinCount G k : ℝ)) ^ 2 ≤ (2 : ℝ) ^ k := by
      have hnat : (blockBinCount G k) ^ 2 ≤ 2 ^ k :=
        (Nat.pow_le_pow_left (blockBinCount_le G k) 2).trans hbin
      exact_mod_cast hnat
    have hB_le : (blockBinCount G k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
      have h1 : ((blockBinCount G k : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
          ((2 : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / 2) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        simpa [Real.rpow_natCast] using hB_sq
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)] at h1
      simpa [div_eq_mul_inv] using h1
    have hbase : (blockBinCount G k : ℝ) * (u / 4) ^ k ≤
        (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) * u ^ k := by
      have h4 : (u / 4) ^ k = (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)) * u ^ k := by
        rw [div_pow]
        have hpow : (4 : ℝ) ^ k = (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [hpow, div_eq_inv_mul, ← Real.rpow_neg (by norm_num)]
        ring_nf
      rw [h4, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu k)
      calc
        (blockBinCount G k : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ))
            ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)) := by
              gcongr
        _ = (2 : ℝ) ^ ((k : ℝ) / 2 + -(2 : ℝ) * (k : ℝ)) :=
              (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by congr 1; ring
    calc
      boolVal (boolBlockGame G k) j
          ≤ (blockBinCount G k : ℝ) ^ j * ratVal G (k * j) :=
            boolBlockVal_le_mul_ratVal G k j
      _ ≤ (blockBinCount G k : ℝ) ^ j * (u / 4) ^ (k * j) := by
            gcongr
            exact h_no (k * j) hkj
      _ = ((blockBinCount G k : ℝ) * (u / 4) ^ k) ^ j := by
            rw [mul_pow, ← pow_mul]
      _ ≤ ((2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) * u ^ k) ^ j :=
            pow_le_pow_left₀ (by positivity) hbase j

/-- Reindexing invariance of `Poly.ratVal` and `Poly.ratRoot`. -/
theorem ratVal_eq_of_equiv {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [DecidableEq X₁] [DecidableEq Y₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq X₂] [DecidableEq Y₂]
    (G₁ : RatFreeGame X₁ Y₁ A₁ B₁) (G₂ : RatFreeGame X₂ Y₂ A₂ B₂)
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    (hwt : ∀ x y a b, G₁.weight x y a b = G₂.weight (eX x) (eY y) (eA a) (eB b)) (n : ℕ) :
    ratVal G₁ n = ratVal G₂ n := by
  have hcardX : Fintype.card X₁ = Fintype.card X₂ := Fintype.card_congr eX
  have hcardY : Fintype.card Y₁ = Fintype.card Y₂ := Fintype.card_congr eY
  have hle : ∀ (f₁ : (Fin n → X₁) → Fin n → A₁) (g₁ : (Fin n → Y₁) → Fin n → B₁),
      ratScore G₁ n f₁ g₁ ≤ ratVal G₂ n := by
    intro f₁ g₁
    let f₂ : (Fin n → X₂) → Fin n → A₂ := fun x i => eA (f₁ (fun j => eX.symm (x j)) i)
    let g₂ : (Fin n → Y₂) → Fin n → B₂ := fun y i => eB (g₁ (fun j => eY.symm (y j)) i)
    have hsc : ratScore G₁ n f₁ g₁ = ratScore G₂ n f₂ g₂ := by
      unfold ratScore
      rw [hcardX, hcardY]
      congr 1
      let eXn : (Fin n → X₁) ≃ (Fin n → X₂) := Equiv.piCongrRight (fun _ => eX)
      let eYn : (Fin n → Y₁) ≃ (Fin n → Y₂) := Equiv.piCongrRight (fun _ => eY)
      rw [← Equiv.sum_comp eXn]
      apply Finset.sum_congr rfl; intro x _
      rw [← Equiv.sum_comp eYn]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.prod_congr rfl; intro i _
      have hw := hwt (x i) (y i) (f₁ x i) (g₁ y i)
      simpa [f₂, g₂, eXn, eYn, Equiv.piCongrRight_apply] using hw
    rw [hsc]
    exact ratScore_le_ratVal G₂ n f₂ g₂
  have hge : ∀ (f₂ : (Fin n → X₂) → Fin n → A₂) (g₂ : (Fin n → Y₂) → Fin n → B₂),
      ratScore G₂ n f₂ g₂ ≤ ratVal G₁ n := by
    intro f₂ g₂
    let f₁ : (Fin n → X₁) → Fin n → A₁ := fun x i => eA.symm (f₂ (fun j => eX (x j)) i)
    let g₁ : (Fin n → Y₁) → Fin n → B₁ := fun y i => eB.symm (g₂ (fun j => eY (y j)) i)
    have hsc : ratScore G₂ n f₂ g₂ = ratScore G₁ n f₁ g₁ := by
      unfold ratScore
      rw [← hcardX, ← hcardY]
      congr 1
      let eXn : (Fin n → X₁) ≃ (Fin n → X₂) := Equiv.piCongrRight (fun _ => eX)
      let eYn : (Fin n → Y₁) ≃ (Fin n → Y₂) := Equiv.piCongrRight (fun _ => eY)
      rw [← Equiv.sum_comp eXn]
      apply Finset.sum_congr rfl; intro x _
      rw [← Equiv.sum_comp eYn]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.prod_congr rfl; intro i _
      have hw := hwt (x i) (y i) (f₁ x i) (g₁ y i)
      have heX : eXn x = fun j => eX (x j) := rfl
      have heY : eYn y = fun j => eY (y j) := rfl
      rw [heX, heY]
      simpa [f₁, g₁] using hw.symm
    rw [hsc]
    exact ratScore_le_ratVal G₁ n f₁ g₁
  exact le_antisymm ((ratVal_le_iff G₁ n).2 hle) ((ratVal_le_iff G₂ n).2 hge)

theorem ratRoot_eq_of_equiv {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [DecidableEq X₁] [DecidableEq Y₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq X₂] [DecidableEq Y₂]
    (G₁ : RatFreeGame X₁ Y₁ A₁ B₁) (G₂ : RatFreeGame X₂ Y₂ A₂ B₂)
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂)
    (hwt : ∀ x y a b, G₁.weight x y a b = G₂.weight (eX x) (eY y) (eA a) (eB b)) :
    ratRoot G₁ = ratRoot G₂ := by
  unfold ratRoot
  congr 1
  funext m
  rw [ratVal_eq_of_equiv G₁ G₂ eX eY eA eB hwt (m + 1)]

end ThresholdBooleanization

end Poly

/-! ### `Fin`-Indexed Free Games and Computable Threshold Booleanization Wrapper -/

/-- `Fin`-indexed finite rational free game (aligned with `K2.Defs.RatFreeGame`). -/
structure RatFreeGame where
  qA : ℕ
  qB : ℕ
  aA : ℕ
  aB : ℕ
  den : ℕ
  hqA : 0 < qA
  hqB : 0 < qB
  haA : 0 < aA
  haB : 0 < aB
  hden : 0 < den
  num : Fin qA → Fin qB → Fin aA → Fin aB → ℕ
  hnum : ∀ x y a b, num x y a b ≤ den

/-- `Fin`-indexed finite Boolean free game (aligned with `K2.Defs.BoolFreeGame`). -/
structure BoolFreeGame where
  qA : ℕ
  qB : ℕ
  aA : ℕ
  aB : ℕ
  hqA : 0 < qA
  hqB : 0 < qB
  haA : 0 < aA
  haB : 0 < aB
  pred : Fin qA → Fin qB → Fin aA → Fin aB → Bool

def RatFreeGame.toPoly (G : RatFreeGame) :
    Poly.RatFreeGame (Fin G.qA) (Fin G.qB) (Fin G.aA) (Fin G.aB) where
  denom := G.den
  denom_pos := G.hden
  num := G.num
  num_le := G.hnum

@[reducible]
def BoolFreeGame.toRatFreeGame (H : BoolFreeGame) : RatFreeGame where
  qA := H.qA
  qB := H.qB
  aA := H.aA
  aB := H.aB
  den := 1
  hqA := H.hqA
  hqB := H.hqB
  haA := H.haA
  haB := H.haB
  hden := Nat.one_pos
  num x y a b := if H.pred x y a b then 1 else 0
  hnum x y a b := by split_ifs <;> omega

def BoolFreeGame.toPoly (H : BoolFreeGame) :
    Poly.BoolFreeGame (Fin H.qA) (Fin H.qB) (Fin H.aA) (Fin H.aB) where
  pred := H.pred

def ratScore (G : RatFreeGame) (n : ℕ)
    (f : (Fin n → Fin G.qA) → Fin n → Fin G.aA)
    (g : (Fin n → Fin G.qB) → Fin n → Fin G.aB) : ℝ :=
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  Poly.ratScore G.toPoly n f g

def ratVal (G : RatFreeGame) (n : ℕ) : ℝ :=
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  Poly.ratVal G.toPoly n

def ratRoot (G : RatFreeGame) : ℝ :=
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  Poly.ratRoot G.toPoly

lemma ratScore_le_ratVal (G : RatFreeGame) (n : ℕ) (f g) :
    ratScore G n f g ≤ ratVal G n := by
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  exact Poly.ratScore_le_ratVal G.toPoly n f g

lemma exists_strat_eq_ratVal (G : RatFreeGame) (n : ℕ) :
    ∃ f g, ratScore G n f g = ratVal G n := by
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  exact Poly.ratVal_attained G.toPoly n

abbrev boolVal (H : BoolFreeGame) (n : ℕ) : ℝ := ratVal H.toRatFreeGame n
abbrev boolRoot (H : BoolFreeGame) : ℝ := ratRoot H.toRatFreeGame

lemma boolVal_le_pow_boolRoot (H : BoolFreeGame) {n : ℕ} (hn : 0 < n) :
    boolVal H n ≤ (boolRoot H) ^ n := by
  letI : Nonempty (Fin H.qA) := ⟨⟨0, H.hqA⟩⟩
  letI : Nonempty (Fin H.qB) := ⟨⟨0, H.hqB⟩⟩
  letI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  letI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  have h1 := Poly.ratVal_rpow_le_ratRoot H.toRatFreeGame.toPoly hn
  have hnn : 0 ≤ Poly.ratVal H.toRatFreeGame.toPoly n := Poly.ratVal_nonneg _ n
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h1 n
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel hne, Real.rpow_one] at hpow
  exact hpow

def distinctNumCount (G : RatFreeGame) : ℕ :=
  Poly.distinctNumCount G.toPoly

abbrev chooseBlockSize (a gap : ℕ) : ℕ := Poly.chooseBlockSize a gap
lemma chooseBlockSize_ge_four (a gap : ℕ) : 4 ≤ chooseBlockSize a gap :=
  Poly.chooseBlockSize_ge_four a gap
lemma chooseBlockSize_ge_gap (a gap : ℕ) : gap ≤ chooseBlockSize a gap :=
  Poly.chooseBlockSize_ge_gap a gap
theorem chooseBlockSize_bin_sq_le (a gap : ℕ) :
    (1 + (chooseBlockSize a gap + 1) ^ a) ^ 2 ≤ 2 ^ chooseBlockSize a gap :=
  Poly.chooseBlockSize_bin_sq_le a gap

/-- Explicit computable `Fin`-indexed threshold-Booleanized block game `H_k`. -/
def boolBlockGame (G : RatFreeGame) (k : ℕ) : BoolFreeGame where
  qA := G.qA ^ k * G.den ^ k
  qB := G.qB ^ k
  aA := G.aA ^ k
  aB := G.aB ^ k
  hqA := Nat.mul_pos (pow_pos G.hqA k) (pow_pos G.hden k)
  hqB := pow_pos G.hqB k
  haA := pow_pos G.haA k
  haB := pow_pos G.haB k
  pred xθ y a b :=
    let p := finProdFinEquiv.symm xθ
    let xv := finFunctionFinEquiv.symm p.1
    let yv := finFunctionFinEquiv.symm y
    let av := finFunctionFinEquiv.symm a
    let bv := finFunctionFinEquiv.symm b
    decide (p.2.val < ∏ i : Fin k, G.num (xv i) (yv i) (av i) (bv i))

lemma boolBlockGame_root_eq_poly (G : RatFreeGame) (k : ℕ) :
    letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
    letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
    letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
    letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
    letI : Nonempty (Fin (G.den ^ k)) := ⟨⟨0, pow_pos G.hden k⟩⟩
    boolRoot (boolBlockGame G k) = Poly.boolRoot (Poly.boolBlockGame G.toPoly k) := by
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  letI : Nonempty (Fin (G.den ^ k)) := ⟨⟨0, pow_pos G.hden k⟩⟩
  letI : Nonempty (Fin (G.toPoly.denom ^ k)) := ⟨⟨0, pow_pos G.hden k⟩⟩
  letI : Nonempty (Fin (boolBlockGame G k).qA) := ⟨⟨0, (boolBlockGame G k).hqA⟩⟩
  letI : Nonempty (Fin (boolBlockGame G k).qB) := ⟨⟨0, (boolBlockGame G k).hqB⟩⟩
  letI : Nonempty (Fin (boolBlockGame G k).aA) := ⟨⟨0, (boolBlockGame G k).haA⟩⟩
  letI : Nonempty (Fin (boolBlockGame G k).aB) := ⟨⟨0, (boolBlockGame G k).haB⟩⟩
  let eX : Fin (boolBlockGame G k).qA ≃ (Fin k → Fin G.qA) × Fin (G.den ^ k) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finFunctionFinEquiv.symm (Equiv.refl _))
  let eY : Fin (boolBlockGame G k).qB ≃ (Fin k → Fin G.qB) := finFunctionFinEquiv.symm
  let eA : Fin (boolBlockGame G k).aA ≃ (Fin k → Fin G.aA) := finFunctionFinEquiv.symm
  let eB : Fin (boolBlockGame G k).aB ≃ (Fin k → Fin G.aB) := finFunctionFinEquiv.symm
  exact Poly.ratRoot_eq_of_equiv (boolBlockGame G k).toRatFreeGame.toPoly
    (Poly.boolBlockGame G.toPoly k).toRat eX eY eA eB (fun x y a b => by
      simp only [eX, eY, eA, eB, BoolFreeGame.toRatFreeGame, RatFreeGame.toPoly,
        Poly.BoolFreeGame.toRat, Poly.RatFreeGame.weight, boolBlockGame, Poly.boolBlockGame]
      rfl)

theorem boolBlock_root_yes (G : RatFreeGame) (k : ℕ) (_hk : 1 ≤ k) {u : ℝ} (hu : 0 < u)
    (hyes : ∃ n₀ : ℕ, 0 < n₀ ∧ u ^ n₀ ≤ ratVal G n₀) :
    u ^ k ≤ boolRoot (boolBlockGame G k) := by
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  letI : Nonempty (Fin (G.den ^ k)) := ⟨⟨0, pow_pos G.hden k⟩⟩
  rcases hyes with ⟨n₀, hn₀, hle⟩
  rw [boolBlockGame_root_eq_poly]
  exact Poly.boolBlock_root_yes G.toPoly hn₀ hu.le hle

theorem boolBlock_root_no (G : RatFreeGame) (k : ℕ) (_hk : 1 ≤ k)
    (hbin : (1 + (k + 1) ^ distinctNumCount G) ^ 2 ≤ 2 ^ k)
    {u : ℝ} (hu : 0 < u) (hno : ∀ n : ℕ, 0 < n → ratVal G n ≤ (u / 4) ^ n) :
    boolRoot (boolBlockGame G k) ≤ (2 : ℝ) ^ (-((3 : ℝ) * (k : ℝ) / 2)) * u ^ k := by
  letI : Nonempty (Fin G.qA) := ⟨⟨0, G.hqA⟩⟩
  letI : Nonempty (Fin G.qB) := ⟨⟨0, G.hqB⟩⟩
  letI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  letI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  letI : Nonempty (Fin (G.den ^ k)) := ⟨⟨0, pow_pos G.hden k⟩⟩
  rw [boolBlockGame_root_eq_poly]
  have hres := Poly.boolBlock_root_no G.toPoly hu.le hno hbin
  have heq : -(3 : ℝ) * (k : ℝ) / 2 = -((3 : ℝ) * (k : ℝ) / 2) := by ring
  rw [← heq]
  exact hres


end K2.BoolAndTransfer

end
