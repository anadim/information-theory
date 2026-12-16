module

public import Relay.Defs
public import Relay.ChannelAndConverse
public import K2.ZPCtoFA
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Single Strictly Causal Relay Channel: Section 9 Amplification & Unconditional Main Theorems

This module is the top-level integration and axiom gate for the zero-axiom
Lean 4 formalization of the uncomputability of ordinary and zero-error capacity for
finite rational strictly causal discrete memoryless relay channels.

## Contents
1. **Operational properties of `RelayCode`**: strict-causality normalization
   (`sum_blockProb_eq_one`), zero-Fano cardinality bound (`card_mul_one_sub_avgError_le`),
   trailing padding (`RelayCode.pad`), block concatenation (`RelayCode.concat`,
   `RelayCode.repeatCode`), capacity bounds, and `relayZeroErrorCapacity_le_relayCapacity`.
2. **Section 9 `t`-parallel relay channel amplification (`W.parallel t`)**:
   - explicit base-`a` digit equivalence `finPowEquiv`,
   - primitive-recursive / computable construction `RationalRelayChannel.parallel`,
   - independent parallel code `RelayCode.parallel` (`1 - avgError = (1 - e)^t`),
   - strictly causal serialization `RelayCode.serialize` (`avgError` preserved identically!),
   - exact scaling identities `RelayCapacity (W.parallel t) = t * RelayCapacity W` and
     `RelayZeroErrorCapacity (W.parallel t) = t * RelayZeroErrorCapacity W` for `0 < t`.
3. **Conditional reduction framework & `Σ⁰₁` / finite-horizon structure**:
   amplifies any effective rational gap (`RelayPointwiseFAGap` / `RelayEffectiveGap`)
   into fixed-additive-error uncomputability, threshold undecidability, `Σ⁰₁`-completeness
   of `{(W, τ) : τ < C_0(W)}`, non-`REPred` upper cuts, and non-existence of computable
   zero-error blocklength horizons, alongside Section 10's toy relay benchmark (`C_0 = C = 1 + h`).
4. **Section 7 — Unconditional Main Theorem Assembly (`Relay.ChannelAndConverse`)**:
   discharges `RelayPointwiseFAGap` unconditionally via `Relay.Channel.relayChannelOfFA`,
   `Relay.Channel.yes_zero_error_capacity`, and `Relay.Channel.no_capacity_le`, exporting
   unconditional `Relay.relay_capacity_uncomputable`, `Relay.relay_zero_error_uncomputable`,
   `Relay.no_computable_relay_alphabet_family`, and all threshold / `Σ⁰₁` / horizon corollaries.
-/

@[expose] public section

namespace Relay

open scoped BigOperators Classical
open SubgroupTestValue (SubgroupTestData FiniteAction)

/-! ## Section 1: Operational Foundations of `RelayCode` -/

/-- Equivalence splitting `Fin (n + 1) → α` into prefix `Fin n → α` and last coordinate. -/
private def finSnocEquiv (n : ℕ) (α : Type*) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (by funext i; simp) (by simp)
  right_inv f := Fin.snoc_init_self f

private lemma sum_causal_prod (W : RationalRelayChannel) :
    ∀ (n : ℕ) (enc : Fin n → Fin W.a)
      (relay : (t : Fin n) → (Fin t.val → Fin W.c) → Fin W.b),
      ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
        ∏ t : Fin n,
          (W.W (enc t) (relay t (fun i => r (Fin.castLT i (lt_trans i.isLt t.isLt))))
            (r t) (y t) : ℝ) = 1
  | 0, _, _ => by simp
  | n + 1, enc, relay => by
    let enc' : Fin n → Fin W.a := fun i => enc i.castSucc
    let relay' : (i : Fin n) → (Fin i.val → Fin W.c) → Fin W.b :=
      fun i hist => relay i.castSucc hist
    rw [← Equiv.sum_comp (finSnocEquiv n (Fin W.c))]
    simp_rw [← Equiv.sum_comp (finSnocEquiv n (Fin W.d)), Fintype.sum_prod_type]
    have hterm : ∀ (r' : Fin n → Fin W.c) (rn : Fin W.c)
        (y' : Fin n → Fin W.d) (yn : Fin W.d),
        ∏ t : Fin (n + 1),
          (W.W (enc t)
            (relay t (fun i =>
              (finSnocEquiv n (Fin W.c) (r', rn)) (Fin.castLT i (lt_trans i.isLt t.isLt))))
            ((finSnocEquiv n (Fin W.c) (r', rn)) t)
            ((finSnocEquiv n (Fin W.d) (y', yn)) t) : ℝ) =
        (∏ i : Fin n,
          (W.W (enc' i)
            (relay' i (fun j => r' (Fin.castLT j (lt_trans j.isLt i.isLt))))
            (r' i) (y' i) : ℝ)) *
          (W.W (enc (Fin.last n)) (relay (Fin.last n) r') rn yn : ℝ) := by
      intro r' rn y' yn
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hhist :
            (fun j : Fin i.castSucc.val =>
              Fin.snoc (α := fun _ => Fin W.c) r' rn
                (Fin.castLT j (lt_trans j.isLt i.castSucc.isLt))) =
            (fun j : Fin i.val => r' (Fin.castLT j (lt_trans j.isLt i.isLt))) := by
          funext j
          have hj : Fin.castLT j (lt_trans j.isLt i.castSucc.isLt) =
              (Fin.castLT j (lt_trans j.isLt i.isLt)).castSucc := by
            ext; rfl
          rw [hj, Fin.snoc_castSucc]
        simp only [finSnocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, enc', relay']
        rw [hhist]
      · have hhistLast :
            (fun j : Fin (Fin.last n).val =>
              Fin.snoc (α := fun _ => Fin W.c) r' rn
                (Fin.castLT j (lt_trans j.isLt (Fin.last n).isLt))) = r' := by
          funext j
          have hj : Fin.castLT j (lt_trans j.isLt (Fin.last n).isLt) = j.castSucc := by
            ext; rfl
          rw [hj, Fin.snoc_castSucc]
        simp only [finSnocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
        rw [hhistLast]
    simp_rw [hterm]
    calc ∑ r' : Fin n → Fin W.c, ∑ rn : Fin W.c, ∑ y' : Fin n → Fin W.d, ∑ yn : Fin W.d,
            (∏ i : Fin n,
              (W.W (enc' i) (relay' i (fun j => r' (Fin.castLT j (lt_trans j.isLt i.isLt))))
                (r' i) (y' i) : ℝ)) *
            (W.W (enc (Fin.last n)) (relay (Fin.last n) r') rn yn : ℝ)
        = ∑ r' : Fin n → Fin W.c, ∑ y' : Fin n → Fin W.d,
            (∏ i : Fin n,
              (W.W (enc' i) (relay' i (fun j => r' (Fin.castLT j (lt_trans j.isLt i.isLt))))
                (r' i) (y' i) : ℝ)) *
            (∑ rn : Fin W.c, ∑ yn : Fin W.d,
              (W.W (enc (Fin.last n)) (relay (Fin.last n) r') rn yn : ℝ)) := by
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          simp_rw [← Finset.mul_sum]
      _ = ∑ r' : Fin n → Fin W.c, ∑ y' : Fin n → Fin W.d,
            ∏ i : Fin n,
              (W.W (enc' i) (relay' i (fun j => r' (Fin.castLT j (lt_trans j.isLt i.isLt))))
                (r' i) (y' i) : ℝ) := by
          refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y' _ => ?_
          have h1 : (∑ rn : Fin W.c, ∑ yn : Fin W.d,
              (W.W (enc (Fin.last n)) (relay (Fin.last n) r') rn yn : ℝ)) = 1 := by
            exact_mod_cast W.W_sum_one (enc (Fin.last n)) (relay (Fin.last n) r')
          rw [h1, mul_one]
      _ = 1 := sum_causal_prod W n enc' relay'

namespace RelayCode

variable {W : RationalRelayChannel} {n M : ℕ}

lemma blockProb_nonneg (C : RelayCode W n M) (m : Fin M)
    (r : Fin n → Fin W.c) (y : Fin n → Fin W.d) : 0 ≤ C.blockProb m r y :=
  Finset.prod_nonneg fun t _ => by exact_mod_cast W.W_nonneg _ _ _ _

lemma sum_blockProb_eq_one (C : RelayCode W n M) (m : Fin M) :
    ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d, C.blockProb m r y = 1 :=
  sum_causal_prod W n (C.enc m) C.relay

lemma avgError_nonneg (C : RelayCode W n M) : 0 ≤ C.avgError := by
  unfold avgError
  refine div_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun y _ => ?_) (Nat.cast_nonneg M)
  split_ifs
  · exact le_rfl
  · exact C.blockProb_nonneg m r y

lemma one_sub_avgError (C : RelayCode W n M) (hM : 0 < M) :
    1 - C.avgError =
      (∑ m : Fin M, ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
        if C.dec y = m then C.blockProb m r y else 0) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have htot : (∑ m : Fin M, ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
      C.blockProb m r y) = (M : ℝ) := by
    simp [C.sum_blockProb_eq_one]
  have hsplit :
      (∑ m : Fin M, ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
        if C.dec y = m then C.blockProb m r y else 0) +
      (∑ m : Fin M, ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
        if C.dec y = m then 0 else C.blockProb m r y) = (M : ℝ) := by
    rw [← htot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  unfold avgError
  rw [eq_div_iff hM0]
  field_simp [hM0]
  linarith

lemma avgError_le_one (C : RelayCode W n M) (hM : 0 < M) : C.avgError ≤ 1 := by
  have hnn : 0 ≤ 1 - C.avgError := by
    rw [C.one_sub_avgError hM]
    refine div_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun y _ => ?_) (Nat.cast_nonneg M)
    split_ifs
    · exact C.blockProb_nonneg m r y
    · exact le_rfl
  linarith

lemma zeroError_iff_avgError_eq_zero (C : RelayCode W n M) (hM : 0 < M) :
    C.ZeroError ↔ C.avgError = 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold avgError ZeroError
  rw [div_eq_zero_iff]
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  simp only [hMne, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun y _ => by split_ifs; exact le_rfl; exact C.blockProb_nonneg m r y)]
  constructor
  · intro hz m _
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne
      have hpos : 0 < C.blockProb m r y :=
        lt_of_le_of_ne (C.blockProb_nonneg m r y) (Ne.symm hne)
      exact h (hz m r y hpos)
  · intro hsum m r y hpos
    have hm := hsum m (Finset.mem_univ m)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => Finset.sum_nonneg fun y' _ => by
      split_ifs; exact le_rfl; exact C.blockProb_nonneg m r' y')] at hm
    have hr := hm r (Finset.mem_univ r)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => by
      split_ifs; exact le_rfl; exact C.blockProb_nonneg m r y')] at hr
    have hy := hr y (Finset.mem_univ y)
    by_contra hne
    simp only [hne, ↓reduceIte] at hy
    linarith

/-- Elementary zero-Fano cardinality bound: `(1 - avgError) * M ≤ d ^ n`. -/
lemma card_mul_one_sub_avgError_le (C : RelayCode W n M) (hM : 0 < M) :
    (M : ℝ) * (1 - C.avgError) ≤ (W.d : ℝ) ^ n := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [C.one_sub_avgError hM, mul_div_cancel₀ _ hM0]
  calc ∑ m : Fin M, ∑ r : Fin n → Fin W.c, ∑ y : Fin n → Fin W.d,
          (if C.dec y = m then C.blockProb m r y else 0)
      = ∑ y : Fin n → Fin W.d, ∑ m : Fin M, ∑ r : Fin n → Fin W.c,
          (if C.dec y = m then C.blockProb m r y else 0) := by
        calc ∑ m, ∑ r, ∑ y, (if C.dec y = m then C.blockProb m r y else 0)
            = ∑ m, ∑ y, ∑ r, (if C.dec y = m then C.blockProb m r y else 0) :=
              Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ y, ∑ m, ∑ r, (if C.dec y = m then C.blockProb m r y else 0) := Finset.sum_comm
    _ = ∑ y : Fin n → Fin W.d, ∑ r : Fin n → Fin W.c, C.blockProb (C.dec y) r y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp
    _ ≤ ∑ y : Fin n → Fin W.d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        calc ∑ r : Fin n → Fin W.c, C.blockProb (C.dec y) r y
            ≤ ∑ r : Fin n → Fin W.c, ∑ y' : Fin n → Fin W.d, C.blockProb (C.dec y) r y' :=
              Finset.sum_le_sum fun r _ =>
                Finset.single_le_sum (fun y' _ => C.blockProb_nonneg (C.dec y) r y')
                  (Finset.mem_univ y)
          _ = 1 := C.sum_blockProb_eq_one (C.dec y)
    _ = (W.d : ℝ) ^ n := by
        simp [Fintype.card_pi]

/-- Trivial single-message code of blocklength `n` with zero error. -/
def trivial (W : RationalRelayChannel) (n : ℕ) : RelayCode W n 1 where
  enc _ _ := ⟨0, W.a_pos⟩
  relay _ _ := ⟨0, W.b_pos⟩
  dec _ := ⟨0, Nat.one_pos⟩

lemma zeroError_trivial (W : RationalRelayChannel) (n : ℕ) : (trivial W n).ZeroError := by
  intro m r y _
  exact Subsingleton.elim _ _

lemma avgError_trivial (W : RationalRelayChannel) (n : ℕ) : (trivial W n).avgError = 0 :=
  (zeroError_iff_avgError_eq_zero _ Nat.one_pos).mp (zeroError_trivial W n)

/-- Transport a `RelayCode` along an equality of blocklengths. -/
def castLen {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : RelayCode W n₁ M) : RelayCode W n₂ M :=
  h ▸ C

lemma avgError_castLen {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : RelayCode W n₁ M) :
    (C.castLen h).avgError = C.avgError := by
  subst h; rfl

lemma zeroError_castLen {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : RelayCode W n₁ M) :
    (C.castLen h).ZeroError ↔ C.ZeroError := by
  subst h; rfl

/-- Append one dummy channel use to the end of a code without changing error probability. -/
def padOne (C : RelayCode W n M) : RelayCode W (n + 1) M where
  enc m t := if h : t.val < n then C.enc m ⟨t.val, h⟩ else ⟨0, W.a_pos⟩
  relay t hist := if h : t.val < n then C.relay ⟨t.val, h⟩ hist else ⟨0, W.b_pos⟩
  dec y := C.dec (Fin.init y)

lemma blockProb_padOne (C : RelayCode W n M) (m : Fin M)
    (r' : Fin n → Fin W.c) (rn : Fin W.c) (y' : Fin n → Fin W.d) (yn : Fin W.d) :
    C.padOne.blockProb m (Fin.snoc r' rn) (Fin.snoc y' yn) =
      C.blockProb m r' y' * (W.W ⟨0, W.a_pos⟩ ⟨0, W.b_pos⟩ rn yn : ℝ) := by
  unfold blockProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.castSucc.val < n := i.isLt
    have hhist :
        (fun j : Fin i.castSucc.val =>
          Fin.snoc (α := fun _ => Fin W.c) r' rn
            (Fin.castLT j (lt_trans j.isLt i.castSucc.isLt))) =
        (fun j : Fin i.val => r' (Fin.castLT j (lt_trans j.isLt i.isLt))) := by
      funext j
      have hj : Fin.castLT j (lt_trans j.isLt i.castSucc.isLt) =
          (Fin.castLT j (lt_trans j.isLt i.isLt)).castSucc := by
        ext; rfl
      rw [hj, Fin.snoc_castSucc]
    simp only [padOne, relayInput, hi, ↓reduceDIte, Fin.snoc_castSucc]
    rw [hhist]
    rfl
  · simp [padOne, relayInput, Fin.snoc_last]

lemma avgError_padOne (C : RelayCode W n M) : C.padOne.avgError = C.avgError := by
  unfold avgError
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Equiv.sum_comp (finSnocEquiv n (Fin W.c))]
  simp_rw [← Equiv.sum_comp (finSnocEquiv n (Fin W.d)), Fintype.sum_prod_type]
  have hdec : ∀ (y' : Fin n → Fin W.d) (yn : Fin W.d),
      C.padOne.dec (finSnocEquiv n (Fin W.d) (y', yn)) = C.dec y' := by
    intro y' yn
    simp [padOne, finSnocEquiv]
  simp_rw [hdec, finSnocEquiv, Equiv.coe_fn_mk, C.blockProb_padOne]
  calc ∑ r' : Fin n → Fin W.c, ∑ rn : Fin W.c, ∑ y' : Fin n → Fin W.d, ∑ yn : Fin W.d,
          (if C.dec y' = m then 0 else C.blockProb m r' y' * (W.W ⟨0, W.a_pos⟩ ⟨0, W.b_pos⟩ rn yn : ℝ))
      = ∑ r' : Fin n → Fin W.c, ∑ y' : Fin n → Fin W.d,
          (if C.dec y' = m then 0 else C.blockProb m r' y') *
          (∑ rn : Fin W.c, ∑ yn : Fin W.d, (W.W ⟨0, W.a_pos⟩ ⟨0, W.b_pos⟩ rn yn : ℝ)) := by
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases h : C.dec y' = m
        · simp [h]
        · simp only [h, ↓reduceIte, ← Finset.mul_sum]
    _ = ∑ r' : Fin n → Fin W.c, ∑ y' : Fin n → Fin W.d,
          if C.dec y' = m then 0 else C.blockProb m r' y' := by
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y' _ => ?_
        have h1 : (∑ rn : Fin W.c, ∑ yn : Fin W.d,
            (W.W ⟨0, W.a_pos⟩ ⟨0, W.b_pos⟩ rn yn : ℝ)) = 1 := by
          exact_mod_cast W.W_sum_one ⟨0, W.a_pos⟩ ⟨0, W.b_pos⟩
        rw [h1, mul_one]

/-- Append `r` dummy trailing channel uses without changing error probability. -/
def pad (C : RelayCode W n M) : (r : ℕ) → RelayCode W (n + r) M
  | 0 => C
  | r + 1 => (C.pad r).padOne

lemma avgError_pad (C : RelayCode W n M) (r : ℕ) : (C.pad r).avgError = C.avgError := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pad, avgError_padOne, ih]

lemma zeroError_pad (C : RelayCode W n M) (hM : 0 < M) (r : ℕ) (hz : C.ZeroError) :
    (C.pad r).ZeroError :=
  (zeroError_iff_avgError_eq_zero _ hM).mpr
    ((avgError_pad C r).trans ((zeroError_iff_avgError_eq_zero C hM).mp hz))

/-- Sequential concatenation of two strictly causal relay codes. -/
def concat {n₁ n₂ M₁ M₂ : ℕ} (C₁ : RelayCode W n₁ M₁) (C₂ : RelayCode W n₂ M₂) :
    RelayCode W (n₁ + n₂) (M₁ * M₂) where
  enc m t :=
    let p := finProdFinEquiv.symm m
    if h : t.val < n₁ then C₁.enc p.1 ⟨t.val, h⟩
    else C₂.enc p.2 ⟨t.val - n₁, by omega⟩
  relay t hist :=
    if h : t.val < n₁ then C₁.relay ⟨t.val, h⟩ hist
    else
      C₂.relay ⟨t.val - n₁, by omega⟩
        (fun i => hist ⟨n₁ + i.val, by have hi := i.isLt; dsimp at hi; omega⟩)
  dec y :=
    finProdFinEquiv
      (C₁.dec (fun i => y (Fin.castAdd n₂ i)),
       C₂.dec (fun j => y (Fin.natAdd n₁ j)))

lemma blockProb_concat {n₁ n₂ M₁ M₂ : ℕ} (C₁ : RelayCode W n₁ M₁) (C₂ : RelayCode W n₂ M₂)
    (m : Fin (M₁ * M₂)) (r : Fin (n₁ + n₂) → Fin W.c) (y : Fin (n₁ + n₂) → Fin W.d) :
    (C₁.concat C₂).blockProb m r y =
      C₁.blockProb (finProdFinEquiv.symm m).1 (fun i => r (Fin.castAdd n₂ i))
        (fun i => y (Fin.castAdd n₂ i)) *
      C₂.blockProb (finProdFinEquiv.symm m).2 (fun j => r (Fin.natAdd n₁ j))
        (fun j => y (Fin.natAdd n₁ j)) := by
  unfold blockProb
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
    simp only [concat, relayInput, hi, ↓reduceDIte]
    rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : ¬ (Fin.natAdd n₁ j).val < n₁ := by simp
    have hsub : (⟨(Fin.natAdd n₁ j).val - n₁, by simp⟩ : Fin n₂) = j := by
      ext; simp
    simp only [concat, relayInput, hnot, ↓reduceDIte]
    have hrel : ∀ (k : Fin n₂) (hk : k = j) (f : Fin k.val → Fin W.c)
        (hf : ∀ i : Fin k.val,
          f i = r (Fin.natAdd n₁ ⟨i.val, lt_trans (by rw [← hk]; exact i.isLt) j.isLt⟩)),
        C₂.relay k f =
          C₂.relay j (fun i => r (Fin.natAdd n₁ (Fin.castLT i (lt_trans i.isLt j.isLt)))) := by
      rintro k rfl f hf
      congr 1
      funext i
      exact hf i
    congr 1
    exact congr_arg₂ (fun x u => W.W x u (r (Fin.natAdd n₁ j)) (y (Fin.natAdd n₁ j)))
      (by rw [hsub])
      (hrel _ hsub _ fun _ => rfl)

lemma zeroError_concat {n₁ n₂ M₁ M₂ : ℕ} {C₁ : RelayCode W n₁ M₁} {C₂ : RelayCode W n₂ M₂}
    (h₁ : C₁.ZeroError) (h₂ : C₂.ZeroError) : (C₁.concat C₂).ZeroError := by
  intro m r y hpos
  rw [blockProb_concat] at hpos
  have hp₁ := C₁.blockProb_nonneg (finProdFinEquiv.symm m).1
    (fun i => r (Fin.castAdd n₂ i)) (fun i => y (Fin.castAdd n₂ i))
  have hp₂ := C₂.blockProb_nonneg (finProdFinEquiv.symm m).2
    (fun j => r (Fin.natAdd n₁ j)) (fun j => y (Fin.natAdd n₁ j))
  have hpos₁ : 0 < C₁.blockProb (finProdFinEquiv.symm m).1
      (fun i => r (Fin.castAdd n₂ i)) (fun i => y (Fin.castAdd n₂ i)) :=
    lt_of_le_of_ne hp₁ fun h0 => by rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hpos₂ : 0 < C₂.blockProb (finProdFinEquiv.symm m).2
      (fun j => r (Fin.natAdd n₁ j)) (fun j => y (Fin.natAdd n₁ j)) :=
    lt_of_le_of_ne hp₂ fun h0 => by rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hd₁ := h₁ _ _ _ hpos₁
  have hd₂ := h₂ _ _ _ hpos₂
  simp only [concat, hd₁, hd₂, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Repeat a code `k` times sequentially into a length-`k * n` code with `M ^ k` messages. -/
def repeatCode (C : RelayCode W n M) : (k : ℕ) → RelayCode W (k * n) (M ^ k)
  | 0 => (trivial W 0).castLen (by simp)
  | k + 1 => ((C.repeatCode k).concat C).castLen (by rw [Nat.succ_mul])

lemma zeroError_repeatCode (C : RelayCode W n M) (hz : C.ZeroError) (k : ℕ) :
    (C.repeatCode k).ZeroError := by
  induction k with
  | zero => exact (zeroError_castLen _ _).mpr (zeroError_trivial W 0)
  | succ k ih => exact (zeroError_castLen _ _).mpr (zeroError_concat ih hz)

end RelayCode

/-! ## Section 2: Capacity Bounds and `RelayZeroErrorCapacity ≤ RelayCapacity` -/

lemma relayAchievable_zero (W : RationalRelayChannel) : RelayAchievable W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ _ => ⟨1, RelayCode.trivial W n, Nat.one_pos, ?_, ?_⟩⟩⟩
  · simp; linarith
  · rw [RelayCode.avgError_trivial]; linarith

lemma relayAchievable_le_logb_d (W : RationalRelayChannel) {R : ℝ}
    (hR : RelayAchievable W R) : R ≤ Real.logb 2 (W.d : ℝ) := by
  by_contra hgt
  push Not at hgt
  set δ := min ((R - Real.logb 2 (W.d : ℝ)) / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_gap : 3 * δ ≤ R - Real.logb 2 (W.d : ℝ) := by
    have := min_le_left ((R - Real.logb 2 (W.d : ℝ)) / 3) (1 / 2)
    linarith
  obtain ⟨N, hN⟩ := hR.2 δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  let n := max (max N 1) K
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) (le_max_left _ _))
  have hnK : K ≤ n := le_max_right _ _
  obtain ⟨M, C, hM, hrate, herr⟩ := hN n hnN hn_pos
  have hcard := C.card_mul_one_sub_avgError_le hM
  have hMle : (M : ℝ) ≤ 2 * (W.d : ℝ) ^ n := by nlinarith
  have hlog : Real.logb 2 (M : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 (W.d : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdpos : (0 : ℝ) < (W.d : ℝ) := Nat.cast_pos.mpr W.d_pos
    calc Real.logb 2 (M : ℝ)
        ≤ Real.logb 2 (2 * (W.d : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hMpos hMle
      _ = Real.logb 2 2 + Real.logb 2 ((W.d : ℝ) ^ n) :=
          Real.logb_mul (by norm_num) (pow_pos hdpos n).ne'
      _ = 1 + (n : ℝ) * Real.logb 2 (W.d : ℝ) := by
          rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow]
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrate_ub : Real.logb 2 (M : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) + Real.logb 2 (W.d : ℝ) := by
    rw [div_le_iff₀ hnr]
    have : (1 / (n : ℝ) + Real.logb 2 (W.d : ℝ)) * (n : ℝ) =
        1 + (n : ℝ) * Real.logb 2 (W.d : ℝ) := by
      field_simp [hnr.ne']
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    have hK_le : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnK
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hK hK_le
    rw [div_lt_iff₀ hδ] at h1
    rw [div_le_iff₀ hnr]
    linarith
  linarith

lemma relayCapacity_nonempty (W : RationalRelayChannel) :
    {R : ℝ | RelayAchievable W R}.Nonempty :=
  ⟨0, relayAchievable_zero W⟩

lemma relayCapacity_bddAbove (W : RationalRelayChannel) :
    BddAbove {R : ℝ | RelayAchievable W R} :=
  ⟨Real.logb 2 (W.d : ℝ), fun _ hR => relayAchievable_le_logb_d W hR⟩

lemma relayCapacity_nonneg (W : RationalRelayChannel) : 0 ≤ RelayCapacity W :=
  le_csSup (relayCapacity_bddAbove W) (relayAchievable_zero W)

lemma relayCapacity_le_logb_d (W : RationalRelayChannel) :
    RelayCapacity W ≤ Real.logb 2 (W.d : ℝ) :=
  csSup_le (relayCapacity_nonempty W) (fun _ hR => relayAchievable_le_logb_d W hR)

lemma relayZeroError_nonempty (W : RationalRelayChannel) :
    {R : ℝ | ∃ (n M : ℕ) (C : RelayCode W n M),
      0 < n ∧ 0 < M ∧ C.ZeroError ∧ R = Real.logb 2 (M : ℝ) / (n : ℝ)}.Nonempty :=
  ⟨0, 1, 1, RelayCode.trivial W 1, Nat.one_pos, Nat.one_pos,
    RelayCode.zeroError_trivial W 1, by simp⟩

private lemma relayZeroError_rate_le_logb_d (W : RationalRelayChannel) :
    ∀ R ∈ {R : ℝ | ∃ (n M : ℕ) (C : RelayCode W n M),
      0 < n ∧ 0 < M ∧ C.ZeroError ∧ R = Real.logb 2 (M : ℝ) / (n : ℝ)},
      R ≤ Real.logb 2 (W.d : ℝ) := by
  rintro R ⟨n, M, C, hn, hM, hz, rfl⟩
  have hcard := C.card_mul_one_sub_avgError_le hM
  rw [(RelayCode.zeroError_iff_avgError_eq_zero C hM).mp hz, sub_zero, mul_one] at hcard
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.logb 2 (M : ℝ) ≤ (n : ℝ) * Real.logb 2 (W.d : ℝ) := by
    calc Real.logb 2 (M : ℝ)
        ≤ Real.logb 2 ((W.d : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hMpos hcard
      _ = (n : ℝ) * Real.logb 2 (W.d : ℝ) := Real.logb_pow 2 (W.d : ℝ) n
  exact (div_le_iff₀ hnr).mpr (by linarith)

lemma relayZeroError_bddAbove (W : RationalRelayChannel) :
    BddAbove {R : ℝ | ∃ (n M : ℕ) (C : RelayCode W n M),
      0 < n ∧ 0 < M ∧ C.ZeroError ∧ R = Real.logb 2 (M : ℝ) / (n : ℝ)} :=
  ⟨Real.logb 2 (W.d : ℝ), relayZeroError_rate_le_logb_d W⟩

lemma relayZeroErrorCapacity_nonneg (W : RationalRelayChannel) :
    0 ≤ RelayZeroErrorCapacity W :=
  le_csSup (relayZeroError_bddAbove W)
    ⟨1, 1, RelayCode.trivial W 1, Nat.one_pos, Nat.one_pos,
      RelayCode.zeroError_trivial W 1, by simp⟩

lemma relayZeroErrorCapacity_le_logb_d (W : RationalRelayChannel) :
    RelayZeroErrorCapacity W ≤ Real.logb 2 (W.d : ℝ) :=
  csSup_le (relayZeroError_nonempty W) (relayZeroError_rate_le_logb_d W)

/-- Every finite zero-error code rate is achievable with vanishing (in fact zero) error. -/
lemma relayAchievable_of_zeroErrorCode {W : RationalRelayChannel} {n M : ℕ}
    (C : RelayCode W n M) (hn : 0 < n) (hM : 0 < M) (hz : C.ZeroError) :
    RelayAchievable W (Real.logb 2 (M : ℝ) / (n : ℝ)) := by
  have hR_nn : 0 ≤ Real.logb 2 (M : ℝ) / (n : ℝ) := by
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  refine ⟨hR_nn, fun ε hε => ?_⟩
  set R := Real.logb 2 (M : ℝ) / (n : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) * R / ε)
  refine ⟨max n K, fun m hm _ => ?_⟩
  let k := m / n
  let r := m % n
  have hm_eq : k * n + r = m := by
    simpa [k, r, Nat.mul_comm] using Nat.div_add_mod m n
  have hr_lt : r < n := Nat.mod_lt m hn
  have hMk_pos : 0 < M ^ k := pow_pos hM k
  let C' : RelayCode W m (M ^ k) := ((C.repeatCode k).pad r).castLen hm_eq
  have hz' : C'.ZeroError :=
    (RelayCode.zeroError_castLen hm_eq _).mpr
      (RelayCode.zeroError_pad _ hMk_pos r (C.zeroError_repeatCode hz k))
  have herr' : C'.avgError = 0 := (RelayCode.zeroError_iff_avgError_eq_zero C' hMk_pos).mp hz'
  refine ⟨M ^ k, C', hMk_pos, ?_, by linarith⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := lt_of_lt_of_le hn (le_trans (le_max_left n K) hm)
    exact Nat.cast_pos.mpr this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrate : Real.logb 2 ((M ^ k : ℕ) : ℝ) / (m : ℝ) = ((k * n : ℕ) : ℝ) / (m : ℝ) * R := by
    rw [Nat.cast_pow, Real.logb_pow]
    dsimp only [R]
    push_cast
    field_simp [hm_pos.ne', hn_pos.ne']
  rw [hrate]
  have hkn_eq : ((k * n : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := by
    have : ((k * n + r : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    rw [Nat.cast_add] at this
    linarith
  have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_lt.le
  have hK_le : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right n K) hm
  have hloss : (n : ℝ) * R / (m : ℝ) ≤ ε := by
    have h1 : (n : ℝ) * R / ε < (m : ℝ) := lt_of_lt_of_le hK hK_le
    rw [div_lt_iff₀ hε] at h1
    rw [div_le_iff₀ hm_pos]
    linarith
  have hfrac : (m : ℝ) - (n : ℝ) ≤ ((k * n : ℕ) : ℝ) := by linarith
  have hdiv : 1 - (n : ℝ) / (m : ℝ) ≤ ((k * n : ℕ) : ℝ) / (m : ℝ) := by
    have h1 : 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
      rw [sub_div, div_self hm_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right hfrac hm_pos.le
  have hmul : (1 - (n : ℝ) / (m : ℝ)) * R ≤ ((k * n : ℕ) : ℝ) / (m : ℝ) * R :=
    mul_le_mul_of_nonneg_right hdiv hR_nn
  have heq : (1 - (n : ℝ) / (m : ℝ)) * R = R - (n : ℝ) * R / (m : ℝ) := by ring
  linarith

/-- Zero-error capacity never exceeds vanishing-average-error capacity. -/
theorem relayZeroErrorCapacity_le_relayCapacity (W : RationalRelayChannel) :
    RelayZeroErrorCapacity W ≤ RelayCapacity W := by
  refine csSup_le (relayZeroError_nonempty W) ?_
  rintro R ⟨n, M, C, hn, hM, hz, rfl⟩
  exact le_csSup (relayCapacity_bddAbove W) (relayAchievable_of_zeroErrorCode C hn hM hz)

/-! ## Section 3: Base-`a` Digit Equivalence & Section 9 `t`-Parallel Relay Channel -/

/-- Canonical base-`a` digit equivalence `Fin (a ^ t) ≃ (Fin t → Fin a)` for `0 < a`. -/
def finPowEquiv (a : ℕ) (ha : 0 < a) : ∀ t : ℕ, Fin (a ^ t) ≃ (Fin t → Fin a)
  | 0 =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun x => by
        ext
        exact (Nat.lt_one_iff.mp (by simpa using x.isLt)).symm
      right_inv := fun f => funext fun k => Fin.elim0 k }
  | t + 1 =>
    let e1 : Fin (a ^ (t + 1)) ≃ Fin (a ^ t) × Fin a :=
      (finCongr (pow_succ a t)).trans (finProdFinEquiv (m := a ^ t) (n := a)).symm
    let e2 : Fin (a ^ t) × Fin a ≃ (Fin t → Fin a) × Fin a :=
      (finPowEquiv a ha t).prodCongr (Equiv.refl (Fin a))
    let e3 : (Fin t → Fin a) × Fin a ≃ (Fin (t + 1) → Fin a) :=
      { toFun := fun p => Fin.cons (α := fun _ => Fin a) p.2 p.1
        invFun := fun f => (Fin.tail f, f 0)
        left_inv := fun ⟨g, r⟩ => Prod.ext (by funext i; simp) (by simp)
        right_inv := fun f => by
          funext i
          refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i }
    (e1.trans e2).trans e3

lemma finPowEquiv_apply_val (a : ℕ) (ha : 0 < a) :
    ∀ (t : ℕ) (x : Fin (a ^ t)) (k : Fin t),
      ((finPowEquiv a ha t x) k).val = (x.val / a ^ k.val) % a
  | 0, _, k => Fin.elim0 k
  | t + 1, x, k => by
    refine Fin.cases ?_ ?_ k
    · simp only [finPowEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, Equiv.coe_fn_mk, Fin.cons_zero, finProdFinEquiv_symm_apply,
        finCongr_apply, Fin.modNat, Fin.val_cast, Fin.val_zero, pow_zero, Nat.div_one]
    · intro j
      simp only [finPowEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
        Equiv.coe_fn_mk, Fin.cons_succ]
      rw [finPowEquiv_apply_val a ha t]
      simp only [finProdFinEquiv_symm_apply, finCongr_apply, Fin.divNat, Fin.val_cast,
        Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']

/-- The `t`-fold parallel product relay channel `W^{\otimes t}` (Section 9):
running `t` independent copies of `W` in parallel per time step. -/
def RationalRelayChannel.parallel (W : RationalRelayChannel) (t : ℕ) : RationalRelayChannel where
  a := W.a ^ t
  b := W.b ^ t
  c := W.c ^ t
  d := W.d ^ t
  a_pos := pow_pos W.a_pos t
  b_pos := pow_pos W.b_pos t
  c_pos := pow_pos W.c_pos t
  d_pos := pow_pos W.d_pos t
  W x u r y :=
    ∏ k : Fin t,
      W.W (finPowEquiv W.a W.a_pos t x k)
          (finPowEquiv W.b W.b_pos t u k)
          (finPowEquiv W.c W.c_pos t r k)
          (finPowEquiv W.d W.d_pos t y k)
  W_nonneg x u r y := Finset.prod_nonneg fun k _ => W.W_nonneg _ _ _ _
  W_sum_one x u := by
    rw [← Equiv.sum_comp (finPowEquiv W.c W.c_pos t).symm]
    simp_rw [← Equiv.sum_comp (finPowEquiv W.d W.d_pos t).symm, Equiv.apply_symm_apply]
    let ePair : ((Fin t → Fin W.c) × (Fin t → Fin W.d)) ≃ (Fin t → Fin W.c × Fin W.d) :=
      { toFun := fun p k => (p.1 k, p.2 k)
        invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by funext k; rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ePair.symm]
    have hrew : ∀ p : Fin t → Fin W.c × Fin W.d,
        (∏ k : Fin t,
          W.W (finPowEquiv W.a W.a_pos t x k) (finPowEquiv W.b W.b_pos t u k)
            ((ePair.symm p).1 k) ((ePair.symm p).2 k)) =
        ∏ k : Fin t,
          W.W (finPowEquiv W.a W.a_pos t x k) (finPowEquiv W.b W.b_pos t u k)
            (p k).1 (p k).2 := fun _ => rfl
    simp_rw [hrew]
    have hps := Fintype.prod_sum
      (fun (k : Fin t) (p : Fin W.c × Fin W.d) =>
        W.W (finPowEquiv W.a W.a_pos t x k) (finPowEquiv W.b W.b_pos t u k) p.1 p.2)
    rw [← hps]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact W.W_sum_one _ _

/-! ### Computability of `RationalRelayChannel.parallel` -/

private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

private def gcdFold (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  gcdStep^[k] p

private lemma gcdFold_eq_gcd : ∀ k m n : ℕ, n ≤ k → (gcdFold k (m, n)).1 = Nat.gcd m n
  | 0, m, n, hn => by
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0; simp [gcdFold]
  | k + 1, m, n, hn => by
    have hstep : gcdStep (m, n) = if n = 0 then (m, n) else (n, m % n) := rfl
    unfold gcdFold
    rw [Function.iterate_succ_apply, hstep]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte]
      have hfix : ∀ j, gcdStep^[j] (m, 0) = (m, 0) := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hfix k]; simp
    · simp only [h0, ↓reduceIte]
      have hlt : m % n < n := Nat.mod_lt m (Nat.pos_of_ne_zero h0)
      have hle : m % n ≤ k := by omega
      change (gcdFold k (n, m % n)).1 = m.gcd n
      rw [gcdFold_eq_gcd k n (m % n) hle, Nat.gcd_comm n (m % n), ← Nat.gcd_rec n m, Nat.gcd_comm]

private lemma primrec₂_nat_gcd : Primrec₂ Nat.gcd := by
  have hstep : Primrec gcdStep :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      Primrec.id
      (Primrec.snd.pair (Primrec.nat_mod.comp Primrec.fst Primrec.snd))
  have hstep2 : Primrec₂ (fun (_ : ℕ × (ℕ × ℕ)) (ih : ℕ × (ℕ × ℕ)) => gcdStep ih.2) :=
    hstep.comp (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec₂ gcdFold := by
    refine (Primrec.nat_rec' Primrec.fst Primrec.snd hstep2).of_eq fun p => ?_
    rcases p with ⟨k, q⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [gcdFold] at ih ⊢
      rw [Function.iterate_succ_apply', ← ih]
  exact (Primrec.fst.comp (hfold.comp Primrec.snd (Primrec.fst.pair Primrec.snd))).of_eq
    fun p => gcdFold_eq_gcd p.2 p.1 p.2 le_rfl

private def reducePair (p : ℕ × ℕ) : ℕ × ℕ :=
  let g := Nat.gcd p.1 p.2
  if p.2 = 0 then (0, 1) else (p.1 / g, p.2 / g)

private lemma primrec_reducePair : Primrec reducePair := by
  have hg : Primrec (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) :=
    primrec₂_nat_gcd.comp Primrec.fst Primrec.snd
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const (0, 1))
    ((Primrec.nat_div.comp Primrec.fst hg).pair (Primrec.nat_div.comp Primrec.snd hg))

private lemma reducePair_eq_ratToPair (m d : ℕ) (hd : 0 < d) :
    reducePair (m, d) = RationalRelayChannel.ratToPair ((m : ℚ) / (d : ℚ)) := by
  have hd0 : d ≠ 0 := hd.ne'
  unfold reducePair
  simp only [hd0, ↓reduceIte]
  set g := Nat.gcd m d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hd
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  have hd'_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  have hcop : Nat.Coprime (m / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have heq : ((m : ℚ) / (d : ℚ)) = RationalRelayChannel.pairToRat (m / g, d / g) := by
    unfold RationalRelayChannel.pairToRat
    have hm_eq : ((m / g * g : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgm
    have hd_eq : ((d / g * g : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgd
    have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hd'0 : ((d / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
    rw [← hm_eq, ← hd_eq]
    push_cast
    exact mul_div_mul_right _ _ hg0
  rw [heq]
  exact (RationalRelayChannel.ratToPair_pairToRat (m / g, d / g) ⟨hd'_pos, hcop⟩).symm

private def listGetPair (l : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  (l.drop i).headD (0, 1)

private lemma listGetPair_eq {l : List (ℕ × ℕ)} {i : ℕ} (hi : i < l.length) :
    listGetPair l i = l[i] := by
  unfold listGetPair
  cases h : l.drop i with
  | nil =>
    have hlen : (l.drop i).length = l.length - i := List.length_drop
    rw [h] at hlen
    simp at hlen
    omega
  | cons x xs =>
    have h0 : (l.drop i)[0]'(by rw [h]; simp) = x := by simp [h]
    have h1 : l[i] = x := by simpa [List.getElem_drop] using h0
    simpa [List.headD] using h1.symm

private lemma primrec₂_listGetPair : Primrec₂ listGetPair := by
  have hdrop : Primrec₂ (fun (l : List (ℕ × ℕ)) (i : ℕ) => l.drop i) :=
    Primrec.list_drop.comp Primrec.snd Primrec.fst
  have hhead : Primrec (fun l : List (ℕ × ℕ) => l.headD (0, 1)) :=
    (Primrec.option_casesOn Primrec.list_head? (Primrec.const (0, 1)) Primrec₂.right).of_eq fun l => by
      cases l <;> rfl
  exact hhead.comp hdrop

private lemma primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hstep : Primrec₂ (fun (a : ℕ × ℕ) (ih : ℕ × ℕ) => ih.2 * a.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const 1) hstep).of_eq fun ⟨a, k⟩ => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Nat.rec 1 (fun _ IH => IH * a) k) * a = a ^ (k + 1)
      rw [pow_succ, ih]

private def mulPair (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 * q.1, p.2 * q.2)

private lemma pairProd_spec (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.2) :
    0 < (l.foldr mulPair (1, 1)).2 ∧
      RationalRelayChannel.pairToRat (l.foldr mulPair (1, 1)) =
        (l.map RationalRelayChannel.pairToRat).prod := by
  induction l with
  | nil => simp [RationalRelayChannel.pairToRat]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨hd, he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    change 0 < p.2 * (l.foldr mulPair (1, 1)).2 ∧
      RationalRelayChannel.pairToRat (mulPair p (l.foldr mulPair (1, 1))) = _
    refine ⟨Nat.mul_pos hp hd, ?_⟩
    rw [List.map_cons, List.prod_cons, ← he]
    simp only [RationalRelayChannel.pairToRat, mulPair, Nat.cast_mul]
    rw [div_mul_div_comm]

private def parallelRawEntry (raw : RawRelayChannel) (t k : ℕ) : ℕ × ℕ :=
  let (a, b, c, d, l) := raw
  let bt_ := b ^ t
  let ct_ := c ^ t
  let dt_ := d ^ t
  let row := k / (ct_ * dt_)
  let col := k % (ct_ * dt_)
  let x := row / bt_
  let u := row % bt_
  let r := col / dt_
  let y := col % dt_
  let factors := (List.range t).map fun j =>
    let xj := (x / a ^ j) % a
    let uj := (u / b ^ j) % b
    let rj := (r / c ^ j) % c
    let yj := (y / d ^ j) % d
    let idx := (xj * b + uj) * (c * d) + (rj * d + yj)
    listGetPair l idx
  reducePair (factors.foldr mulPair (1, 1))

private def parallelRaw (raw : RawRelayChannel) (t : ℕ) : RawRelayChannel :=
  let (a, b, c, d, _) := raw
  (a ^ t, b ^ t, c ^ t, d ^ t,
    (List.range (a ^ t * b ^ t * (c ^ t * d ^ t))).map (parallelRawEntry raw t))

private lemma primrec₂_parallelRaw : Primrec₂ parallelRaw := by
  have ha : Primrec fun p : RawRelayChannel × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun p : RawRelayChannel × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun p : RawRelayChannel × ℕ => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hd : Primrec fun p : RawRelayChannel × ℕ => p.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hl : Primrec fun p : RawRelayChannel × ℕ => p.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have ht : Primrec fun p : RawRelayChannel × ℕ => p.2 := Primrec.snd
  have hat : Primrec fun p : RawRelayChannel × ℕ => p.1.1 ^ p.2 := primrec₂_nat_pow.comp ha ht
  have hbt : Primrec fun p : RawRelayChannel × ℕ => p.1.2.1 ^ p.2 := primrec₂_nat_pow.comp hb ht
  have hct : Primrec fun p : RawRelayChannel × ℕ => p.1.2.2.1 ^ p.2 := primrec₂_nat_pow.comp hc ht
  have hdt : Primrec fun p : RawRelayChannel × ℕ => p.1.2.2.2.1 ^ p.2 := primrec₂_nat_pow.comp hd ht
  have htotal : Primrec fun p : RawRelayChannel × ℕ =>
      p.1.1 ^ p.2 * p.1.2.1 ^ p.2 * (p.1.2.2.1 ^ p.2 * p.1.2.2.2.1 ^ p.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp hat hbt) (Primrec.nat_mul.comp hct hdt)
  have hmulPair : Primrec₂ mulPair :=
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec fun ls : List (ℕ × ℕ) => ls.foldr mulPair (1, 1) :=
    Primrec.list_foldr Primrec.id (Primrec.const (1, 1))
      (hmulPair.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  have hentry : Primrec (fun pk : (RawRelayChannel × ℕ) × ℕ =>
      parallelRawEntry pk.1.1 pk.1.2 pk.2) := by
    let p_a : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
      ha.comp (Primrec.fst.comp Primrec.fst)
    let p_b : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.1.1.2.1 :=
      hb.comp (Primrec.fst.comp Primrec.fst)
    let p_c : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.1 :=
      hc.comp (Primrec.fst.comp Primrec.fst)
    let p_d : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.2.1 :=
      hd.comp (Primrec.fst.comp Primrec.fst)
    let p_l : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.2.2 :=
      hl.comp (Primrec.fst.comp Primrec.fst)
    let p_bt : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.1 ^ q.1.1.2 := hbt.comp (Primrec.fst.comp Primrec.fst)
    let p_ct : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.2.1 ^ q.1.1.2 := hct.comp (Primrec.fst.comp Primrec.fst)
    let p_dt : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.2.2.1 ^ q.1.1.2 := hdt.comp (Primrec.fst.comp Primrec.fst)
    let p_k : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    let p_j : Primrec fun q : ((RawRelayChannel × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
    let p_ctdt := Primrec.nat_mul.comp p_ct p_dt
    let p_row := Primrec.nat_div.comp p_k p_ctdt
    let p_col := Primrec.nat_mod.comp p_k p_ctdt
    let p_x := Primrec.nat_div.comp p_row p_bt
    let p_u := Primrec.nat_mod.comp p_row p_bt
    let p_r := Primrec.nat_div.comp p_col p_dt
    let p_y := Primrec.nat_mod.comp p_col p_dt
    let p_xj := Primrec.nat_mod.comp (Primrec.nat_div.comp p_x (primrec₂_nat_pow.comp p_a p_j)) p_a
    let p_uj := Primrec.nat_mod.comp (Primrec.nat_div.comp p_u (primrec₂_nat_pow.comp p_b p_j)) p_b
    let p_rj := Primrec.nat_mod.comp (Primrec.nat_div.comp p_r (primrec₂_nat_pow.comp p_c p_j)) p_c
    let p_yj := Primrec.nat_mod.comp (Primrec.nat_div.comp p_y (primrec₂_nat_pow.comp p_d p_j)) p_d
    let p_idx :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp p_xj p_b) p_uj)
          (Primrec.nat_mul.comp p_c p_d))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp p_rj p_d) p_yj)
    let p_fac : Primrec fun pk : (RawRelayChannel × ℕ) × ℕ =>
        (List.range pk.1.2).map fun j =>
          let (a, b, c, d, l) := pk.1.1
          let row := pk.2 / (c ^ pk.1.2 * d ^ pk.1.2)
          let col := pk.2 % (c ^ pk.1.2 * d ^ pk.1.2)
          let x := row / b ^ pk.1.2
          let u := row % b ^ pk.1.2
          let r := col / d ^ pk.1.2
          let y := col % d ^ pk.1.2
          let xj := (x / a ^ j) % a
          let uj := (u / b ^ j) % b
          let rj := (r / c ^ j) % c
          let yj := (y / d ^ j) % d
          let idx := (xj * b + uj) * (c * d) + (rj * d + yj)
          listGetPair l idx :=
      Primrec.list_map (Primrec.list_range.comp (ht.comp .fst))
        (primrec₂_listGetPair.comp p_l p_idx)
    exact primrec_reducePair.comp (hfold.comp p_fac)
  have hlist : Primrec fun p : RawRelayChannel × ℕ =>
      (List.range (p.1.1 ^ p.2 * p.1.2.1 ^ p.2 * (p.1.2.2.1 ^ p.2 * p.1.2.2.2.1 ^ p.2))).map
        (parallelRawEntry p.1 p.2) :=
    Primrec.list_map (Primrec.list_range.comp htotal) hentry
  exact (hat.pair (hbt.pair (hct.pair (hdt.pair hlist)))).of_eq fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl

private lemma parallel_toRaw (W : RationalRelayChannel) (t : ℕ) :
    (W.parallel t).toRaw = parallelRaw W.toRaw t := by
  dsimp only [RationalRelayChannel.toRaw, RationalRelayChannel.parallel, parallelRaw]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    let kf : Fin (W.a ^ t * W.b ^ t * (W.c ^ t * W.d ^ t)) := ⟨k, by simpa using hk1⟩
    let ij := finProdFinEquiv.symm kf
    let xu := finProdFinEquiv.symm ij.1
    let ry := finProdFinEquiv.symm ij.2
    let fFin : Fin t → ℕ × ℕ := fun j =>
      RationalRelayChannel.ratToPair
        (W.W (finPowEquiv W.a W.a_pos t xu.1 j)
             (finPowEquiv W.b W.b_pos t xu.2 j)
             (finPowEquiv W.c W.c_pos t ry.1 j)
             (finPowEquiv W.d W.d_pos t ry.2 j))
    have hfac_eq :
        ((List.range t).map fun j =>
          let row := k / (W.c ^ t * W.d ^ t)
          let col := k % (W.c ^ t * W.d ^ t)
          let x := row / W.b ^ t
          let u := row % W.b ^ t
          let r := col / W.d ^ t
          let y := col % W.d ^ t
          let xj := (x / W.a ^ j) % W.a
          let uj := (u / W.b ^ j) % W.b
          let rj := (r / W.c ^ j) % W.c
          let yj := (y / W.d ^ j) % W.d
          let idx := (xj * W.b + uj) * (W.c * W.d) + (rj * W.d + yj)
          listGetPair W.toRaw.2.2.2.2 idx) = List.ofFn fFin := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        have hjt : j < t := by simpa using hj1
        let jf : Fin t := ⟨j, hjt⟩
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hx : (k / (W.c ^ t * W.d ^ t)) / W.b ^ t = xu.1.val := by
          simp [xu, ij, kf, finProdFinEquiv_symm_apply]
        have hu : (k / (W.c ^ t * W.d ^ t)) % W.b ^ t = xu.2.val := by
          simp [xu, ij, kf, finProdFinEquiv_symm_apply]
        have hr : (k % (W.c ^ t * W.d ^ t)) / W.d ^ t = ry.1.val := by
          simp [ry, ij, kf, finProdFinEquiv_symm_apply]
        have hy : (k % (W.c ^ t * W.d ^ t)) % W.d ^ t = ry.2.val := by
          simp [ry, ij, kf, finProdFinEquiv_symm_apply]
        have hxj : (xu.1.val / W.a ^ j) % W.a = (finPowEquiv W.a W.a_pos t xu.1 jf).val :=
          (finPowEquiv_apply_val W.a W.a_pos t xu.1 jf).symm
        have huj : (xu.2.val / W.b ^ j) % W.b = (finPowEquiv W.b W.b_pos t xu.2 jf).val :=
          (finPowEquiv_apply_val W.b W.b_pos t xu.2 jf).symm
        have hrj : (ry.1.val / W.c ^ j) % W.c = (finPowEquiv W.c W.c_pos t ry.1 jf).val :=
          (finPowEquiv_apply_val W.c W.c_pos t ry.1 jf).symm
        have hyj : (ry.2.val / W.d ^ j) % W.d = (finPowEquiv W.d W.d_pos t ry.2 jf).val :=
          (finPowEquiv_apply_val W.d W.d_pos t ry.2 jf).symm
        let idxFin : Fin (W.a * W.b * (W.c * W.d)) :=
          finProdFinEquiv
            (finProdFinEquiv (finPowEquiv W.a W.a_pos t xu.1 jf, finPowEquiv W.b W.b_pos t xu.2 jf),
             finProdFinEquiv (finPowEquiv W.c W.c_pos t ry.1 jf, finPowEquiv W.d W.d_pos t ry.2 jf))
        have hidx :
            (((k / (W.c ^ t * W.d ^ t) / W.b ^ t / W.a ^ j) % W.a * W.b +
              (k / (W.c ^ t * W.d ^ t) % W.b ^ t / W.b ^ j) % W.b) * (W.c * W.d) +
             ((k % (W.c ^ t * W.d ^ t) / W.d ^ t / W.c ^ j) % W.c * W.d +
              (k % (W.c ^ t * W.d ^ t) % W.d ^ t / W.d ^ j) % W.d)) = idxFin.val := by
          rw [hx, hu, hr, hy, hxj, huj, hrj, hyj]
          simp only [idxFin, finProdFinEquiv_apply_val]
          ring
        rw [hidx, listGetPair_eq (by simp [RationalRelayChannel.toRaw])]
        simp only [RationalRelayChannel.toRaw, List.getElem_ofFn, Fin.eta]
        simp only [idxFin, Equiv.symm_apply_apply, fFin, jf]
    change RationalRelayChannel.ratToPair (∏ j : Fin t,
        W.W (finPowEquiv W.a W.a_pos t xu.1 j)
            (finPowEquiv W.b W.b_pos t xu.2 j)
            (finPowEquiv W.c W.c_pos t ry.1 j)
            (finPowEquiv W.d W.d_pos t ry.2 j)) =
      parallelRawEntry W.toRaw t k
    unfold parallelRawEntry
    dsimp only [RationalRelayChannel.toRaw]
    have hfac_eq' :
        ((List.range t).map fun j =>
          let row := k / (W.c ^ t * W.d ^ t)
          let col := k % (W.c ^ t * W.d ^ t)
          let x := row / W.b ^ t
          let u := row % W.b ^ t
          let r := col / W.d ^ t
          let y := col % W.d ^ t
          let xj := (x / W.a ^ j) % W.a
          let uj := (u / W.b ^ j) % W.b
          let rj := (r / W.c ^ j) % W.c
          let yj := (y / W.d ^ j) % W.d
          let idx := (xj * W.b + uj) * (W.c * W.d) + (rj * W.d + yj)
          listGetPair (List.ofFn fun k_1 : Fin (W.a * W.b * (W.c * W.d)) =>
            let ij_1 := finProdFinEquiv.symm k_1
            let xu_1 := finProdFinEquiv.symm ij_1.1
            let ry_1 := finProdFinEquiv.symm ij_1.2
            RationalRelayChannel.ratToPair (W.W xu_1.1 xu_1.2 ry_1.1 ry_1.2)) idx) =
        List.ofFn fFin := hfac_eq
    rw [hfac_eq']
    have hlpos : ∀ p ∈ List.ofFn fFin, 0 < p.2 := by
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact Rat.den_pos _
    obtain ⟨hd_pos, hprod_eq⟩ := pairProd_spec (List.ofFn fFin) hlpos
    rw [List.map_ofFn, List.prod_ofFn] at hprod_eq
    have hprod_rat :
        (∏ j : Fin t,
          W.W (finPowEquiv W.a W.a_pos t xu.1 j)
              (finPowEquiv W.b W.b_pos t xu.2 j)
              (finPowEquiv W.c W.c_pos t ry.1 j)
              (finPowEquiv W.d W.d_pos t ry.2 j)) =
        RationalRelayChannel.pairToRat ((List.ofFn fFin).foldr mulPair (1, 1)) := by
      rw [hprod_eq]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact (RationalRelayChannel.pairToRat_ratToPair _ (W.W_nonneg ..)).symm
    rw [hprod_rat]
    exact (reducePair_eq_ratToPair _ _ hd_pos).symm

/-- Forming the `t`-fold parallel relay channel `W^{\otimes t}` is primitive recursive in `(W, t)`. -/
theorem RationalRelayChannel.primrec₂_parallel :
    Primrec₂ RationalRelayChannel.parallel := by
  change Primrec (fun p : RationalRelayChannel × ℕ => p.1.parallel p.2)
  rw [RationalRelayChannel.primrec_iff]
  have hprim : Primrec (fun p : RationalRelayChannel × ℕ => parallelRaw p.1.toRaw p.2) :=
    primrec₂_parallelRaw.comp (RationalRelayChannel.primrec_toRaw.comp Primrec.fst) Primrec.snd
  exact hprim.of_eq fun p => (parallel_toRaw p.1 p.2).symm

/-- Forming the `t`-fold parallel relay channel `W^{\otimes t}` is computable in `(W, t)`. -/
theorem RationalRelayChannel.computable_parallel :
    Computable₂ RationalRelayChannel.parallel :=
  RationalRelayChannel.primrec₂_parallel.to_comp

/-! ## Section 4: Parallel Codes & Strictly Causal Serialization (`C(W^{\otimes t}) = t C(W)`) -/

namespace RelayCode

variable {W : RationalRelayChannel} {n M : ℕ}

/-- Run `t` independent copies of `C` in parallel on `W.parallel t`, splitting the message
into `t` independent sub-messages in `Fin (M ^ t) ≃ (Fin t → Fin M)`. -/
def parallel (C : RelayCode W n M) (hM : 0 < M) (t : ℕ) :
    RelayCode (W.parallel t) n (M ^ t) where
  enc m i := (finPowEquiv W.a W.a_pos t).symm fun k =>
    C.enc (finPowEquiv M hM t m k) i
  relay i hist := (finPowEquiv W.b W.b_pos t).symm fun k =>
    C.relay i fun j => finPowEquiv W.c W.c_pos t (hist j) k
  dec y := (finPowEquiv M hM t).symm fun k =>
    C.dec fun i => finPowEquiv W.d W.d_pos t (y i) k

lemma blockProb_parallel (C : RelayCode W n M) (hM : 0 < M) (t : ℕ)
    (m : Fin (M ^ t)) (r : Fin n → Fin (W.parallel t).c) (y : Fin n → Fin (W.parallel t).d) :
    (C.parallel hM t).blockProb m r y =
      ∏ k : Fin t,
        C.blockProb (finPowEquiv M hM t m k)
          (fun i => finPowEquiv W.c W.c_pos t (r i) k)
          (fun i => finPowEquiv W.d W.d_pos t (y i) k) := by
  unfold blockProb
  simp only [RationalRelayChannel.parallel, parallel, relayInput,
    Equiv.apply_symm_apply, Rat.cast_prod]
  exact Finset.prod_comm

lemma one_sub_avgError_parallel (C : RelayCode W n M) (hM : 0 < M) (t : ℕ) :
    1 - (C.parallel hM t).avgError = (1 - C.avgError) ^ t := by
  have hMt : 0 < M ^ t := pow_pos hM t
  rw [(C.parallel hM t).one_sub_avgError hMt, C.one_sub_avgError hM, div_pow, Nat.cast_pow]
  congr 1
  let eM : (Fin t → Fin M) ≃ Fin (M ^ t) := (finPowEquiv M hM t).symm
  let eC : (Fin t → Fin n → Fin W.c) ≃ (Fin n → Fin (W.parallel t).c) :=
    { toFun := fun f i => (finPowEquiv W.c W.c_pos t).symm fun k => f k i
      invFun := fun r k i => finPowEquiv W.c W.c_pos t (r i) k
      left_inv := fun f => by funext k i; simp
      right_inv := fun r => by funext i; exact (finPowEquiv W.c W.c_pos t).symm_apply_apply (r i) }
  let eD : (Fin t → Fin n → Fin W.d) ≃ (Fin n → Fin (W.parallel t).d) :=
    { toFun := fun f i => (finPowEquiv W.d W.d_pos t).symm fun k => f k i
      invFun := fun y k i => finPowEquiv W.d W.d_pos t (y i) k
      left_inv := fun f => by funext k i; simp
      right_inv := fun y => by funext i; exact (finPowEquiv W.d W.d_pos t).symm_apply_apply (y i) }
  rw [← Equiv.sum_comp eM]
  simp_rw [← Equiv.sum_comp eC, ← Equiv.sum_comp eD]
  have hterm : ∀ (m : Fin t → Fin M) (r : Fin t → Fin n → Fin W.c)
      (y : Fin t → Fin n → Fin W.d),
      (if (C.parallel hM t).dec (eD y) = eM m
        then (C.parallel hM t).blockProb (eM m) (eC r) (eD y) else 0) =
      ∏ k : Fin t, if C.dec (y k) = m k then C.blockProb (m k) (r k) (y k) else 0 := by
    intro m r y
    have heC : ∀ (k : Fin t) (i : Fin n),
        finPowEquiv W.c W.c_pos t (eC r i) k = r k i := fun k i => by
      change finPowEquiv W.c W.c_pos t ((finPowEquiv W.c W.c_pos t).symm fun k' => r k' i) k = r k i
      rw [Equiv.apply_symm_apply]
    have heD : ∀ (k : Fin t) (i : Fin n),
        finPowEquiv W.d W.d_pos t (eD y i) k = y k i := fun k i => by
      change finPowEquiv W.d W.d_pos t ((finPowEquiv W.d W.d_pos t).symm fun k' => y k' i) k = y k i
      rw [Equiv.apply_symm_apply]
    have hbp : (C.parallel hM t).blockProb (eM m) (eC r) (eD y) =
        ∏ k : Fin t, C.blockProb (m k) (r k) (y k) := by
      rw [blockProb_parallel]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [eM, Equiv.apply_symm_apply, heC, heD]
    have hdec_iff : (C.parallel hM t).dec (eD y) = eM m ↔ ∀ k : Fin t, C.dec (y k) = m k := by
      dsimp only [parallel, eM]
      simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff, heD]
    rw [hbp]
    by_cases h : ∀ k : Fin t, C.dec (y k) = m k
    · have h' : (C.parallel hM t).dec (eD y) = eM m := hdec_iff.mpr h
      simp only [h', ↓reduceIte]
      exact Finset.prod_congr rfl fun k _ => by simp [h k]
    · have h' : (C.parallel hM t).dec (eD y) ≠ eM m := fun heq => h (hdec_iff.mp heq)
      simp only [h', ↓reduceIte]
      push Not at h
      obtain ⟨k0, hk0⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
  simp_rw [hterm]
  let eTriple :
      (((Fin t → Fin M) × (Fin t → Fin n → Fin W.c)) × (Fin t → Fin n → Fin W.d)) ≃
      (Fin t → (Fin M × (Fin n → Fin W.c)) × (Fin n → Fin W.d)) :=
    { toFun := fun p k => ((p.1.1 k, p.1.2 k), p.2 k)
      invFun := fun f => ((fun k => (f k).1.1, fun k => (f k).1.2), fun k => (f k).2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun f => by funext k; rfl }
  have hL :
      (∑ m : Fin t → Fin M, ∑ r : Fin t → Fin n → Fin W.c, ∑ y : Fin t → Fin n → Fin W.d,
        ∏ k : Fin t, if C.dec (y k) = m k then C.blockProb (m k) (r k) (y k) else 0) =
      ∑ f : Fin t → (Fin M × (Fin n → Fin W.c)) × (Fin n → Fin W.d),
        ∏ k : Fin t,
          if C.dec (f k).2 = (f k).1.1 then C.blockProb (f k).1.1 (f k).1.2 (f k).2 else 0 := by
    rw [← Equiv.sum_comp eTriple]
    simp only [Fintype.sum_prod_type, eTriple, Equiv.coe_fn_mk]
  have hps := Fintype.prod_sum
    (fun (_ : Fin t) (p : (Fin M × (Fin n → Fin W.c)) × (Fin n → Fin W.d)) =>
      if C.dec p.2 = p.1.1 then C.blockProb p.1.1 p.1.2 p.2 else 0)
  rw [hL, ← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [Fintype.sum_prod_type]

lemma avgError_parallel_le (C : RelayCode W n M) (hM : 0 < M) (t : ℕ) :
    (C.parallel hM t).avgError ≤ (t : ℝ) * C.avgError := by
  have h1 := one_sub_avgError_parallel C hM t
  have he0 : 0 ≤ C.avgError := C.avgError_nonneg
  have he1 : C.avgError ≤ 1 := C.avgError_le_one hM
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * C.avgError ≤ (1 - C.avgError) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hsub : 0 ≤ 1 - C.avgError := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih hsub
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg C.avgError)]
  linarith [hbern t]

lemma zeroError_parallel (C : RelayCode W n M) (hM : 0 < M) (t : ℕ) (hz : C.ZeroError) :
    (C.parallel hM t).ZeroError := by
  have hMt : 0 < M ^ t := pow_pos hM t
  rw [zeroError_iff_avgError_eq_zero _ hMt]
  have h0 : C.avgError = 0 := (zeroError_iff_avgError_eq_zero C hM).mp hz
  have h1 := one_sub_avgError_parallel C hM t
  rw [h0, sub_zero, one_pow] at h1
  linarith

/-- **Strictly causal serialization (Section 9)**:
Serialize any length-`n` vector code `C` on `W.parallel t` into a length-`(n * t)`
strictly causal code on `W` with the **exact same** error probability.
Before each group `i : Fin n` of `t` uses, the relay computes the entire vector
relay input `C.relay i` from observations in strictly earlier groups `j < i`
(at indices `j * t + l < i * t ≤ i * t + k`), ignoring within-group observations. -/
def serialize {t : ℕ} (C : RelayCode (W.parallel t) n M) : RelayCode W (n * t) M where
  enc m s :=
    let ik := finProdFinEquiv.symm s
    finPowEquiv W.a W.a_pos t (C.enc m ik.1) ik.2
  relay s hist :=
    let ik := finProdFinEquiv.symm s
    have hs_eq : s.val = ik.1.val * t + ik.2.val := by
      have h := Nat.div_add_mod s.val t
      have h1 : ik.1.val = s.val / t := by simp [ik, finProdFinEquiv_symm_apply, Fin.divNat]
      have h2 : ik.2.val = s.val % t := by simp [ik, finProdFinEquiv_symm_apply, Fin.modNat]
      rw [h1, h2, Nat.mul_comm (s.val / t) t]
      exact h.symm
    let packHist : Fin ik.1.val → Fin (W.c ^ t) := fun j =>
      (finPowEquiv W.c W.c_pos t).symm fun l =>
        hist ⟨j.val * t + l.val, by
          have h1 : (j.val + 1) * t ≤ ik.1.val * t := Nat.mul_le_mul_right t j.isLt
          have h2 : j.val * t + l.val < (j.val + 1) * t := by
            rw [Nat.succ_mul]
            exact Nat.add_lt_add_left l.isLt _
          omega⟩
    finPowEquiv W.b W.b_pos t (C.relay ik.1 packHist) ik.2
  dec y :=
    C.dec fun i => (finPowEquiv W.d W.d_pos t).symm fun k => y (finProdFinEquiv (i, k))

/-- Packing equivalence `(Fin (n * t) → Fin α) ≃ (Fin n → Fin (α ^ t))`. -/
def packWordEquiv (a : ℕ) (ha : 0 < a) (n t : ℕ) :
    (Fin (n * t) → Fin a) ≃ (Fin n → Fin (a ^ t)) where
  toFun r i := (finPowEquiv a ha t).symm fun k => r (finProdFinEquiv (i, k))
  invFun R s :=
    let ik := finProdFinEquiv.symm s
    finPowEquiv a ha t (R ik.1) ik.2
  left_inv r := by
    funext s
    dsimp only
    rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv R := by
    funext i
    apply (finPowEquiv a ha t).injective
    funext k
    simp

lemma blockProb_serialize {t : ℕ} (C : RelayCode (W.parallel t) n M)
    (m : Fin M) (r : Fin (n * t) → Fin W.c) (y : Fin (n * t) → Fin W.d) :
    C.serialize.blockProb m r y =
      C.blockProb m (packWordEquiv W.c W.c_pos n t r) (packWordEquiv W.d W.d_pos n t y) := by
  unfold blockProb
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := t)), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (∏ k : Fin t, (W.W _ _ _ _ : ℝ)) =
    ((∏ k : Fin t, W.W _ _ _ _ : ℚ) : ℝ)
  rw [Rat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have henc : C.serialize.enc m (finProdFinEquiv (i, k)) =
      finPowEquiv W.a W.a_pos t (C.enc m i) k := by
    dsimp only [serialize]
    rw [Equiv.symm_apply_apply]
  have hrel : C.serialize.relayInput r (finProdFinEquiv (i, k)) =
      finPowEquiv W.b W.b_pos t (C.relayInput (packWordEquiv W.c W.c_pos n t r) i) k := by
    dsimp only [serialize, relayInput]
    have haux : ∀ (p : Fin n × Fin t) (hp : p = (i, k))
        (f : Fin p.1.val → Fin (W.parallel t).c)
        (hf : ∀ j : Fin p.1.val,
          f j = packWordEquiv W.c W.c_pos n t r
            ⟨j.val, lt_trans (by have h1 : p.1 = i := congrArg Prod.fst hp; rw [← h1]; exact j.isLt) i.isLt⟩),
        finPowEquiv W.b W.b_pos t (C.relay p.1 f) p.2 =
        finPowEquiv W.b W.b_pos t
          (C.relay i (fun j => packWordEquiv W.c W.c_pos n t r
            (Fin.castLT j (lt_trans j.isLt i.isLt)))) k := by
      rintro p rfl f hf
      exact congrArg (fun x => finPowEquiv W.b W.b_pos t (C.relay i x) k) (funext hf)
    refine haux _ (Equiv.symm_apply_apply _ _) _ fun j => ?_
    dsimp only [packWordEquiv, Equiv.coe_fn_mk]
    congr 1
    funext l
    congr 1
    ext
    simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  have hr : r (finProdFinEquiv (i, k)) =
      finPowEquiv W.c W.c_pos t (packWordEquiv W.c W.c_pos n t r i) k := by
    simp [packWordEquiv]
  have hy : y (finProdFinEquiv (i, k)) =
      finPowEquiv W.d W.d_pos t (packWordEquiv W.d W.d_pos n t y i) k := by
    simp [packWordEquiv]
  rw [henc, hrel, hr, hy]

lemma avgError_serialize {t : ℕ} (C : RelayCode (W.parallel t) n M) :
    C.serialize.avgError = C.avgError := by
  unfold avgError
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  let eC := packWordEquiv W.c W.c_pos n t
  let eD := packWordEquiv W.d W.d_pos n t
  have hdec : ∀ y, C.serialize.dec y = C.dec (eD y) := fun _ => rfl
  simp_rw [hdec, C.blockProb_serialize]
  rw [← Equiv.sum_comp eC.symm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Equiv.sum_comp eD.symm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp [eC, eD]

lemma zeroError_serialize {t : ℕ} (C : RelayCode (W.parallel t) n M) (hz : C.ZeroError) :
    C.serialize.ZeroError := by
  intro m r y hpos
  rw [C.blockProb_serialize] at hpos
  exact hz m _ _ hpos

end RelayCode

/-! ### Exact Scaling of Ordinary & Zero-Error Relay Capacity under `W.parallel t` -/

lemma relayAchievable_parallel_of_achievable {W : RationalRelayChannel} {R : ℝ} {t : ℕ}
    (ht : 0 < t) (hR : RelayAchievable W R) :
    RelayAchievable (W.parallel t) ((t : ℝ) * R) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine ⟨mul_nonneg ht_pos.le hR.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hR.2 (ε / (t : ℝ)) (div_pos hε ht_pos)
  refine ⟨N, fun n hn hn_pos => ?_⟩
  obtain ⟨M, C, hM, hrate, herr⟩ := hN n hn hn_pos
  refine ⟨M ^ t, C.parallel hM t, pow_pos hM t, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.logb_pow, mul_div_assoc]
    have hmul : (t : ℝ) * (R - ε / (t : ℝ)) ≤ (t : ℝ) * (Real.logb 2 (M : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hrate ht_pos.le
    have hsimp : (t : ℝ) * (R - ε / (t : ℝ)) = (t : ℝ) * R - ε := by
      field_simp [ht_pos.ne']
    linarith
  · calc (C.parallel hM t).avgError
        ≤ (t : ℝ) * C.avgError := C.avgError_parallel_le hM t
      _ ≤ (t : ℝ) * (ε / (t : ℝ)) := mul_le_mul_of_nonneg_left herr ht_pos.le
      _ = ε := mul_div_cancel₀ ε ht_pos.ne'

lemma relayAchievable_of_parallel {W : RationalRelayChannel} {R : ℝ} {t : ℕ}
    (ht : 0 < t) (hR : RelayAchievable (W.parallel t) R) :
    RelayAchievable W (R / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨div_nonneg hR.1 ht_pos.le, fun ε hε => ?_⟩
  by_cases hsmall : R / (t : ℝ) ≤ ε
  · refine ⟨1, fun m _ hm_pos => ⟨1, RelayCode.trivial W m, Nat.one_pos, ?_, ?_⟩⟩
    · simp; linarith
    · rw [RelayCode.avgError_trivial]; linarith
  · push Not at hsmall
    obtain ⟨N, hN⟩ := hR.2 (ε / 2) (by linarith)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * R / ε)
    refine ⟨max (max (N * t) t) K, fun m hm hm_pos => ?_⟩
    let n := m / t
    let r := m % t
    have hm_eq : n * t + r = m := by
      simpa [n, r, Nat.mul_comm] using Nat.div_add_mod m t
    have hr_lt : r < t := Nat.mod_lt m ht
    have hn_ge_N : N ≤ n := by
      have hm1 : N * t ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
      exact (Nat.le_div_iff_mul_le ht).mpr hm1
    have hn_pos : 0 < n := by
      have hm2 : t ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
      have : 1 ≤ n := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hm2)
      omega
    obtain ⟨M, C, hM, hrate, herr⟩ := hN n hn_ge_N hn_pos
    let C' : RelayCode W m M := (C.serialize.pad r).castLen hm_eq
    have herr' : C'.avgError = C.avgError := by
      rw [RelayCode.avgError_castLen, RelayCode.avgError_pad, RelayCode.avgError_serialize]
    refine ⟨M, C', hM, ?_, by linarith⟩
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hRpos : 0 ≤ R - ε / 2 := by
      have h1 : ε * (t : ℝ) < R := (lt_div_iff₀ ht_pos).mp hsmall
      have h2 : ε ≤ ε * (t : ℝ) := le_mul_of_one_le_right hε.le ht_ge1
      linarith
    have hnt_eq : ((n * t : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := by
      have : ((n * t + r : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      rw [Nat.cast_add] at this
      linarith
    have hr_le : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_lt.le
    have hrate_m :
        Real.logb 2 (M : ℝ) / (m : ℝ) ≥ ((n : ℝ) / (m : ℝ)) * (R - ε / 2) := by
      have hlog : (n : ℝ) * (R - ε / 2) ≤ Real.logb 2 (M : ℝ) := by
        simpa [mul_comm] using (le_div_iff₀ hn_r).mp hrate
      rw [ge_iff_le, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog hm_r.le
    have hn_div : ((m : ℝ) - (t : ℝ)) / ((t : ℝ) * (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) := by
      have hnt_ge : (m : ℝ) - (t : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
        have h' : ((n * t : ℕ) : ℝ) = (n : ℝ) * (t : ℝ) := by push_cast; rfl
        linarith
      rw [div_le_div_iff₀ (mul_pos ht_pos hm_r) hm_r]
      nlinarith
    have h1 : ((m : ℝ) - (t : ℝ)) / ((t : ℝ) * (m : ℝ)) * (R - ε / 2) =
        (R - ε / 2) / (t : ℝ) - (R - ε / 2) / (m : ℝ) := by
      field_simp [ht_pos.ne', hm_r.ne']
    have h2 : (R - ε / 2) / (t : ℝ) ≥ R / (t : ℝ) - ε / 2 := by
      rw [ge_iff_le, sub_div]
      have : ε / 2 / (t : ℝ) ≤ ε / 2 := div_le_self (by linarith) ht_ge1
      linarith
    have h3 : (R - ε / 2) / (m : ℝ) ≤ ε / 2 := by
      have hKm : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
      have hlt : 2 * R / ε < (m : ℝ) := lt_of_lt_of_le hK hKm
      rw [div_lt_iff₀ hε] at hlt
      rw [div_le_iff₀ hm_r]
      nlinarith
    have hstep := mul_le_mul_of_nonneg_right hn_div hRpos
    linarith

/-- **Section 9 Theorem (Ordinary Capacity Amplification)**:
Running `t > 0` independent copies of `W` in parallel multiplies ordinary relay capacity by `t`. -/
theorem relayCapacity_parallel (W : RationalRelayChannel) {t : ℕ} (ht : 0 < t) :
    RelayCapacity (W.parallel t) = (t : ℝ) * RelayCapacity W := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  apply le_antisymm
  · refine csSup_le (relayCapacity_nonempty (W.parallel t)) fun R hR => ?_
    have hdiv : R / (t : ℝ) ≤ RelayCapacity W :=
      le_csSup (relayCapacity_bddAbove W) (relayAchievable_of_parallel ht hR)
    have := mul_le_mul_of_nonneg_left hdiv ht_pos.le
    rwa [mul_div_cancel₀ R ht_pos.ne'] at this
  · rw [← le_div_iff₀' ht_pos]
    refine csSup_le (relayCapacity_nonempty W) fun R hR => ?_
    rw [le_div_iff₀' ht_pos]
    exact le_csSup (relayCapacity_bddAbove (W.parallel t))
      (relayAchievable_parallel_of_achievable ht hR)

/-- **Section 9 Theorem (Zero-Error Capacity Amplification)**:
Running `t > 0` independent copies of `W` in parallel multiplies zero-error capacity by `t`. -/
theorem relayZeroErrorCapacity_parallel (W : RationalRelayChannel) {t : ℕ} (ht : 0 < t) :
    RelayZeroErrorCapacity (W.parallel t) = (t : ℝ) * RelayZeroErrorCapacity W := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  apply le_antisymm
  · refine csSup_le (relayZeroError_nonempty (W.parallel t)) ?_
    rintro R ⟨n, M, C, hn, hM, hz, rfl⟩
    have hmem : Real.logb 2 (M : ℝ) / ((n * t : ℕ) : ℝ) ≤ RelayZeroErrorCapacity W :=
      le_csSup (relayZeroError_bddAbove W)
        ⟨n * t, M, C.serialize, Nat.mul_pos hn ht, hM, C.zeroError_serialize hz, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hmem ht_pos.le
    have heq : (t : ℝ) * (Real.logb 2 (M : ℝ) / ((n * t : ℕ) : ℝ)) =
        Real.logb 2 (M : ℝ) / (n : ℝ) := by
      push_cast
      field_simp [ht_pos.ne', (Nat.cast_pos.mpr hn).ne']
    linarith
  · rw [← le_div_iff₀' ht_pos]
    refine csSup_le (relayZeroError_nonempty W) ?_
    rintro R ⟨n, M, C, hn, hM, hz, rfl⟩
    rw [le_div_iff₀' ht_pos]
    have hmem : Real.logb 2 ((M ^ t : ℕ) : ℝ) / (n : ℝ) ≤
        RelayZeroErrorCapacity (W.parallel t) :=
      le_csSup (relayZeroError_bddAbove (W.parallel t))
        ⟨n, M ^ t, C.parallel hM t, hn, pow_pos hM t, C.zeroError_parallel hM t hz, rfl⟩
    have heq : Real.logb 2 ((M ^ t : ℕ) : ℝ) / (n : ℝ) =
        (t : ℝ) * (Real.logb 2 (M : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_pow, Real.logb_pow, mul_div_assoc]
    linarith

/-! ## Section 5: Computable Threshold Test & Halting-Reduction Assembly -/

/-- Decidable primitive-recursive test for `q.toReal + m ≥ B - 1 / 2`. -/
def RatRep.geSubHalf (q : RatRep) (B m : ℕ) : Bool :=
  if q.neg then
    decide (2 * B * q.den + 2 * q.num ≤ (2 * m + 1) * q.den)
  else
    decide (2 * B * q.den ≤ 2 * q.num + (2 * m + 1) * q.den)

lemma RatRep.geSubHalf_eq_true_iff (q : RatRep) (B m : ℕ) :
    q.geSubHalf B m = true ↔ (B : ℝ) - 1 / 2 ≤ q.toReal + (m : ℝ) := by
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold geSubHalf toReal toRat
  cases hneg : q.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    push_cast
    constructor
    · intro h
      have hr : (2 * (B : ℝ) * (q.den : ℝ)) ≤
          2 * (q.num : ℝ) + (2 * (m : ℝ) + 1) * (q.den : ℝ) := by exact_mod_cast h
      have hdiv : (2 * (B : ℝ) - (2 * (m : ℝ) + 1)) * (q.den : ℝ) ≤ 2 * (q.num : ℝ) := by linarith
      have h2 := (le_div_iff₀ hd).mpr hdiv
      rw [mul_div_assoc] at h2
      linarith
    · intro h
      have h1 : (2 * (B : ℝ) - (2 * (m : ℝ) + 1)) ≤ 2 * ((q.num : ℝ) / (q.den : ℝ)) := by linarith
      have h2 : (2 * (B : ℝ) - (2 * (m : ℝ) + 1)) * (q.den : ℝ) ≤ 2 * (q.num : ℝ) := by
        have := mul_le_mul_of_nonneg_right h1 hd.le
        field_simp [hd.ne'] at this
        linarith
      have h3 : (2 * (B : ℝ) * (q.den : ℝ)) ≤
          2 * (q.num : ℝ) + (2 * (m : ℝ) + 1) * (q.den : ℝ) := by linarith
      exact_mod_cast h3
  · simp only [↓reduceIte, decide_eq_true_eq]
    push_cast
    constructor
    · intro h
      have hr : 2 * (B : ℝ) * (q.den : ℝ) + 2 * (q.num : ℝ) ≤
          (2 * (m : ℝ) + 1) * (q.den : ℝ) := by exact_mod_cast h
      have hdiv : 2 * (q.num : ℝ) ≤ ((2 * (m : ℝ) + 1) - 2 * (B : ℝ)) * (q.den : ℝ) := by linarith
      have h2 := (div_le_iff₀ hd).mpr hdiv
      rw [mul_div_assoc] at h2
      linarith
    · intro h
      have h1 : 2 * ((q.num : ℝ) / (q.den : ℝ)) ≤ (2 * (m : ℝ) + 1) - 2 * (B : ℝ) := by linarith
      have h2 : 2 * (q.num : ℝ) ≤ ((2 * (m : ℝ) + 1) - 2 * (B : ℝ)) * (q.den : ℝ) := by
        have := mul_le_mul_of_nonneg_right h1 hd.le
        field_simp [hd.ne'] at this
        linarith
      have h3 : 2 * (B : ℝ) * (q.den : ℝ) + 2 * (q.num : ℝ) ≤
          (2 * (m : ℝ) + 1) * (q.den : ℝ) := by linarith
      exact_mod_cast h3

lemma RatRep.primrec_geSubHalf :
    Primrec (fun t : RatRep × ℕ × ℕ => t.1.geSubHalf t.2.1 t.2.2) := by
  have hneg : Primrec fun t : RatRep × ℕ × ℕ => t.1.neg := RatRep.primrec_neg.comp Primrec.fst
  have hnum : Primrec fun t : RatRep × ℕ × ℕ => t.1.num := RatRep.primrec_num.comp Primrec.fst
  have hden : Primrec fun t : RatRep × ℕ × ℕ => t.1.den := RatRep.primrec_den.comp Primrec.fst
  have hB : Primrec fun t : RatRep × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun t : RatRep × ℕ × ℕ => t.2.2 := Primrec.snd.comp Primrec.snd
  have h2Bd := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hB) hden
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) hnum
  have h2m1d := Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 1)) hden
  have hdec : ∀ (p : RatRep × ℕ × ℕ → Prop) [DecidablePred p],
      PrimrecPred p → Primrec (fun t => decide (p t)) := fun p _ hp =>
    (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun t => by
      by_cases h : p t <;> simp [h]
  exact Primrec.ite (Primrec.eq.comp hneg (Primrec.const true))
    (hdec _ (Primrec.nat_le.comp (Primrec.nat_add.comp h2Bd h2n) h2m1d))
    (hdec _ (Primrec.nat_le.comp h2Bd (Primrec.nat_add.comp h2n h2m1d)))

/-- Halting on empty input `0` for `Nat.Partrec.Code`. -/
def HaltsOnEmptyInput (c : Nat.Partrec.Code) : Prop :=
  (c.eval 0).Dom

/-- Effective rational gap reduction from halting to a single strictly causal relay channel
(equation (1) of `single-relay-gap.md`): `YES: C_0 = C ≥ B`, `NO: C_0 ≤ C ≤ B - epsNum / epsDen`. -/
def RelayEffectiveGap : Prop :=
  ∃ (chan : Nat.Partrec.Code → RationalRelayChannel)
    (bench epsNum epsDen : Nat.Partrec.Code → ℕ),
    Computable chan ∧ Computable bench ∧ Computable epsNum ∧ Computable epsDen ∧
    ∀ c : Nat.Partrec.Code,
      0 < epsNum c ∧ 0 < epsDen c ∧
      (HaltsOnEmptyInput c →
        (bench c : ℝ) ≤ RelayZeroErrorCapacity (chan c) ∧
        (bench c : ℝ) ≤ RelayCapacity (chan c)) ∧
      (¬ HaltsOnEmptyInput c →
        RelayCapacity (chan c) ≤ (bench c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ) ∧
        RelayZeroErrorCapacity (chan c) ≤ (bench c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ))

/-- Pointwise finite-action to relay-channel gap contract (`Relay.ChannelAndConverse`):
maps any well-formed `SubgroupTestData` to a rational relay channel with benchmark `bench T`
and positive rational gap `epsNum T / epsDen T`. -/
def RelayPointwiseFAGap : Prop :=
  ∃ (chan : SubgroupTestData → RationalRelayChannel)
    (bench epsNum epsDen : SubgroupTestData → ℕ),
    Computable chan ∧ Computable bench ∧ Computable epsNum ∧ Computable epsDen ∧
    ∀ T : SubgroupTestData, K2.FA.WellFormed T →
      0 < epsNum T ∧ 0 < epsDen T ∧
      ((∃ σ, K2.FA.Perfect T σ) → (bench T : ℝ) ≤ RelayZeroErrorCapacity (chan T)) ∧
      ((∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) →
        RelayCapacity (chan T) ≤ (bench T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ))

/-- Composing `RelayPointwiseFAGap` with `K2.FA.of_tailored_wellFormed` and
`relayZeroErrorCapacity_le_relayCapacity` yields `RelayEffectiveGap`. -/
theorem relayEffectiveGap_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    RelayEffectiveGap := by
  obtain ⟨chan, bench, epsNum, epsDen, hchan, hbench, heN, heD, hspec⟩ := hpt
  obtain ⟨compile, hcomp, hred⟩ :=
    K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨fun c => chan (compile c), fun c => bench (compile c),
    fun c => epsNum (compile c), fun c => epsDen (compile c),
    hchan.comp hcomp, hbench.comp hcomp, heN.comp hcomp, heD.comp hcomp, fun c => ?_⟩
  obtain ⟨hwf, hyes, hno⟩ := hred c
  obtain ⟨hNpos, hDpos, hCyes, hCno⟩ := hspec (compile c) hwf
  refine ⟨hNpos, hDpos, fun hh => ?_, fun hnh => ?_⟩
  · have h0 := hCyes (hyes hh)
    exact ⟨h0, le_trans h0 (relayZeroErrorCapacity_le_relayCapacity _)⟩
  · have hc := hCno (hno hnh)
    exact ⟨hc, le_trans (relayZeroErrorCapacity_le_relayCapacity _) hc⟩

/-- **Section 9 Amplified Halting Gap**: from any effective rational gap, `t`-parallel
amplification produces an arbitrarily large integer gap `k ≥ 1` simultaneously for both
ordinary capacity `RelayCapacity` and zero-error capacity `RelayZeroErrorCapacity`. -/
theorem relayAmplifiedGap_of_effectiveGap (hgap : RelayEffectiveGap) :
    ∃ (chanAmp : Nat.Partrec.Code → ℕ → RationalRelayChannel)
      (benchAmp : Nat.Partrec.Code → ℕ → ℕ),
      Computable₂ chanAmp ∧ Computable₂ benchAmp ∧
      ∀ (c : Nat.Partrec.Code) (k : ℕ), 0 < k →
        (HaltsOnEmptyInput c →
          (benchAmp c k : ℝ) ≤ RelayZeroErrorCapacity (chanAmp c k) ∧
          (benchAmp c k : ℝ) ≤ RelayCapacity (chanAmp c k)) ∧
        (¬ HaltsOnEmptyInput c →
          RelayCapacity (chanAmp c k) ≤ (benchAmp c k : ℝ) - (k : ℝ) ∧
          RelayZeroErrorCapacity (chanAmp c k) ≤ (benchAmp c k : ℝ) - (k : ℝ)) := by
  obtain ⟨chan, bench, epsNum, epsDen, hchan, hbench, _, heD, hspec⟩ := hgap
  let t : Nat.Partrec.Code → ℕ → ℕ := fun c k => k * epsDen c
  have ht_comp : Computable₂ t :=
    Primrec.nat_mul.to_comp.comp Computable.snd (heD.comp Computable.fst)
  refine ⟨fun c k => (chan c).parallel (t c k), fun c k => t c k * bench c, ?_, ?_, ?_⟩
  · exact RationalRelayChannel.computable_parallel.comp
      (hchan.comp Computable.fst) ht_comp
  · exact Primrec.nat_mul.to_comp.comp ht_comp (hbench.comp Computable.fst)
  · intro c k hk
    obtain ⟨hNpos, hDpos, hyes, hno⟩ := hspec c
    have ht_pos : 0 < t c k := Nat.mul_pos hk hDpos
    have hC_eq := relayCapacity_parallel (chan c) ht_pos
    have hC0_eq := relayZeroErrorCapacity_parallel (chan c) ht_pos
    have htr_pos : (0 : ℝ) < (t c k : ℝ) := Nat.cast_pos.mpr ht_pos
    have hNge1 : (1 : ℝ) ≤ (epsNum c : ℝ) := by exact_mod_cast hNpos
    have hDne : (epsDen c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDpos).ne'
    have hamp : (k : ℝ) ≤ (t c k : ℝ) * ((epsNum c : ℝ) / (epsDen c : ℝ)) := by
      have heq : (t c k : ℝ) * ((epsNum c : ℝ) / (epsDen c : ℝ)) = (k : ℝ) * (epsNum c : ℝ) := by
        dsimp only [t]
        push_cast
        field_simp [hDne]
      rw [heq]
      nlinarith
    refine ⟨fun hh => ?_, fun hnh => ?_⟩
    · obtain ⟨h0, hc⟩ := hyes hh
      rw [hC0_eq, hC_eq, Nat.cast_mul]
      exact ⟨mul_le_mul_of_nonneg_left h0 htr_pos.le,
             mul_le_mul_of_nonneg_left hc htr_pos.le⟩
    · obtain ⟨hc, h0⟩ := hno hnh
      have htb : (((t c k * bench c : ℕ) : ℝ)) = (t c k : ℝ) * (bench c : ℝ) := Nat.cast_mul _ _
      rw [hC_eq, hC0_eq]
      change (t c k : ℝ) * RelayCapacity (chan c) ≤ ((t c k * bench c : ℕ) : ℝ) - (k : ℝ) ∧
        (t c k : ℝ) * RelayZeroErrorCapacity (chan c) ≤ ((t c k * bench c : ℕ) : ℝ) - (k : ℝ)
      rw [htb]
      have hc' := mul_le_mul_of_nonneg_left hc htr_pos.le
      have h0' := mul_le_mul_of_nonneg_left h0 htr_pos.le
      rw [mul_sub] at hc' h0'
      exact ⟨by linarith, by linarith⟩

/-- Any effective gap implies `RelayCapacityUncomputable` via Section 9 amplification. -/
theorem relay_capacity_uncomputable_of_effectiveGap (hgap : RelayEffectiveGap) :
    RelayCapacityUncomputable := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  intro ε hε ⟨f, hf, happrox⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set k : ℕ := 2 * m + 2
  have hk : 0 < k := by omega
  let decideHalt : Nat.Partrec.Code → Bool := fun c =>
    (f (chanAmp c k)).geSubHalf (benchAmp c k) m
  have hdec : Computable decideHalt := by
    have hc : Computable (fun c => chanAmp c k) := hchan.comp Computable.id (Computable.const k)
    have hb : Computable (fun c => benchAmp c k) := hbench.comp Computable.id (Computable.const k)
    exact RatRep.primrec_geSubHalf.to_comp.comp
      ((hf.comp hc).pair (hb.pair (Computable.const m)))
  have hiff : ∀ c : Nat.Partrec.Code, decideHalt c = true ↔ HaltsOnEmptyInput c := by
    intro c
    simp only [decideHalt, RatRep.geSubHalf_eq_true_iff]
    obtain ⟨hyes, hno⟩ := hspec c k hk
    have ha := happrox (chanAmp c k)
    have hlo : RelayCapacity (chanAmp c k) - ε ≤ (f (chanAmp c k)).toReal := by
      linarith [(abs_le.mp ha).1]
    have hhi : (f (chanAmp c k)).toReal ≤ RelayCapacity (chanAmp c k) + ε := by
      linarith [(abs_le.mp ha).2]
    constructor
    · intro hge
      by_contra hnh
      have hcap := (hno hnh).1
      have hkr : (k : ℝ) = 2 * (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
      linarith
    · intro hh
      have hcap := (hyes hh).2
      linarith
  have hpred : ComputablePred HaltsOnEmptyInput :=
    (Computable.computablePred (p := fun c => decideHalt c = true)
      (hdec.of_eq fun c => by cases decideHalt c <;> rfl)).of_eq hiff
  exact ComputablePred.halting_problem 0 hpred

/-- Any effective gap implies `RelayZeroErrorUncomputable` via Section 9 amplification. -/
theorem relay_zero_error_uncomputable_of_effectiveGap (hgap : RelayEffectiveGap) :
    RelayZeroErrorUncomputable := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  intro ε hε ⟨f, hf, happrox⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set k : ℕ := 2 * m + 2
  have hk : 0 < k := by omega
  let decideHalt : Nat.Partrec.Code → Bool := fun c =>
    (f (chanAmp c k)).geSubHalf (benchAmp c k) m
  have hdec : Computable decideHalt := by
    have hc : Computable (fun c => chanAmp c k) := hchan.comp Computable.id (Computable.const k)
    have hb : Computable (fun c => benchAmp c k) := hbench.comp Computable.id (Computable.const k)
    exact RatRep.primrec_geSubHalf.to_comp.comp
      ((hf.comp hc).pair (hb.pair (Computable.const m)))
  have hiff : ∀ c : Nat.Partrec.Code, decideHalt c = true ↔ HaltsOnEmptyInput c := by
    intro c
    simp only [decideHalt, RatRep.geSubHalf_eq_true_iff]
    obtain ⟨hyes, hno⟩ := hspec c k hk
    have ha := happrox (chanAmp c k)
    have hlo : RelayZeroErrorCapacity (chanAmp c k) - ε ≤ (f (chanAmp c k)).toReal := by
      linarith [(abs_le.mp ha).1]
    have hhi : (f (chanAmp c k)).toReal ≤ RelayZeroErrorCapacity (chanAmp c k) + ε := by
      linarith [(abs_le.mp ha).2]
    constructor
    · intro hge
      by_contra hnh
      have hcap := (hno hnh).2
      have hkr : (k : ℝ) = 2 * (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
      linarith
    · intro hh
      have hcap := (hyes hh).1
      linarith
  have hpred : ComputablePred HaltsOnEmptyInput :=
    (Computable.computablePred (p := fun c => decideHalt c = true)
      (hdec.of_eq fun c => by cases decideHalt c <;> rfl)).of_eq hiff
  exact ComputablePred.halting_problem 0 hpred

/-- Uncomputability of `RelayCapacity` rules out any computable alphabet-indexed family
of capacity-approximation algorithms as `(a, b, c, d)` grow. -/
theorem no_computable_relay_alphabet_family_of_uncomputable
    (huncomp : RelayCapacityUncomputable) : NoComputableRelayAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let f : RationalRelayChannel → RatRep := fun W => Classical.choose (hspec W)
  have hf_spec : ∀ W : RationalRelayChannel,
      Encodable.encode (f W) ∈ (gen (W.a, W.b, W.c, W.d)).eval (Encodable.encode W) ∧
      |(f W).toReal - RelayCapacity W| ≤ ε :=
    fun W => Classical.choose_spec (hspec W)
  have hpart : Partrec (fun W : RationalRelayChannel =>
      (gen (W.a, W.b, W.c, W.d)).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp
      (hgen.comp RationalRelayChannel.computable_dims) Computable.encode
  have hf_enc : Computable (fun W : RationalRelayChannel => Encodable.encode (f W)) :=
    Partrec.of_eq_tot hpart (fun W => (hf_spec W).1)
  have hf_comp : Computable f := Computable.encode_iff.mp hf_enc
  exact huncomp ε hε ⟨f, hf_comp, fun W => (hf_spec W).2⟩

theorem no_computable_relay_alphabet_family_of_effectiveGap (hgap : RelayEffectiveGap) :
    NoComputableRelayAlphabetFamily :=
  no_computable_relay_alphabet_family_of_uncomputable
    (relay_capacity_uncomputable_of_effectiveGap hgap)

/-- Helper for rational strict-threshold undecidability: from `RelayEffectiveGap`, no computable
Boolean decider separates `cap W > τ` from `cap W < τ` for any capacity functional `cap`
satisfying the YES/NO effective gap bounds. -/
private theorem strict_threshold_undecidable_of_amplified
    {cap : RationalRelayChannel → ℝ}
    {chanAmp : Nat.Partrec.Code → ℕ → RationalRelayChannel}
    {benchAmp : Nat.Partrec.Code → ℕ → ℕ}
    (hchan : Computable₂ chanAmp) (hbench : Computable₂ benchAmp)
    (hspec : ∀ (c : Nat.Partrec.Code) (k : ℕ), 0 < k →
      (HaltsOnEmptyInput c → (benchAmp c k : ℝ) ≤ cap (chanAmp c k)) ∧
      (¬ HaltsOnEmptyInput c → cap (chanAmp c k) ≤ (benchAmp c k : ℝ) - (k : ℝ))) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < cap W → dec W τ = true) ∧
        (cap W < τ.toReal → dec W τ = false) := by
  rintro ⟨dec, hdec, hdecSpec⟩
  let tauOfNat : ℕ → RatRep := fun B =>
    if B = 0 then ⟨true, 1, 1⟩ else ⟨false, 2 * B - 1, 1⟩
  let tau : Nat.Partrec.Code → RatRep := fun c => tauOfNat (benchAmp c 2)
  have htau : Computable tau := by
    have hB : Computable (fun c => benchAmp c 2) :=
      hbench.comp Computable.id (Computable.const 2)
    have hmk : Primrec (fun t : Bool × ℕ × ℕ => RatRep.mk t.1 t.2.1 t.2.2) :=
      Primrec.of_equiv_symm
    have hpos : Primrec (fun B : ℕ => RatRep.mk false (2 * B - 1) 1) :=
      hmk.comp
        ((Primrec.const false).pair
          ((Primrec.nat_sub.comp
              (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
              (Primrec.const 1)).pair
            (Primrec.const 1)))
    have htauNat : Primrec tauOfNat :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const (RatRep.mk true 1 1)) hpos
    exact htauNat.to_comp.comp hB
  let decideHalt : Nat.Partrec.Code → Bool := fun c => dec (chanAmp c 2) (tau c)
  have hdecH : Computable decideHalt :=
    hdec.comp (hchan.comp Computable.id (Computable.const 2)) htau
  have hiff : ∀ c : Nat.Partrec.Code, decideHalt c = true ↔ HaltsOnEmptyInput c := by
    intro c
    obtain ⟨hyes, hno⟩ := hspec c 2 (by decide)
    have htau_val : (tau c).toReal = (benchAmp c 2 : ℝ) - 1 / 2 := by
      dsimp only [tau, tauOfNat, RatRep.toReal, RatRep.toRat, RatRep.den]
      by_cases h0 : benchAmp c 2 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have h1 : 1 ≤ 2 * benchAmp c 2 := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
    constructor
    · intro htrue
      by_contra hnh
      have hcap := hno hnh
      norm_num at hcap
      have hlt : cap (chanAmp c 2) < (tau c).toReal := by linarith
      have hfalse := (hdecSpec (chanAmp c 2) (tau c)).2 hlt
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    · intro hh
      have hcap := hyes hh
      have hgt : (tau c).toReal < cap (chanAmp c 2) := by linarith
      exact (hdecSpec (chanAmp c 2) (tau c)).1 hgt
  have hpred : ComputablePred HaltsOnEmptyInput :=
    (Computable.computablePred (p := fun c => decideHalt c = true)
      (hdecH.of_eq fun c => by cases decideHalt c <;> rfl)).of_eq hiff
  exact ComputablePred.halting_problem 0 hpred

/-- Rational strict-threshold undecidability for ordinary capacity (Section 9):
no computable Boolean decider separates `RelayCapacity W > τ` from `RelayCapacity W < τ`. -/
theorem relay_strict_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayCapacity W → dec W τ = true) ∧
        (RelayCapacity W < τ.toReal → dec W τ = false) := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  exact strict_threshold_undecidable_of_amplified hchan hbench
    (fun c k hk => ⟨fun h => ((hspec c k hk).1 h).2, fun h => ((hspec c k hk).2 h).1⟩)

/-- Rational strict-threshold undecidability for zero-error capacity (Section 9):
no computable Boolean decider separates `RelayZeroErrorCapacity W > τ` from
`RelayZeroErrorCapacity W < τ`. -/
theorem relay_zero_error_strict_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayZeroErrorCapacity W → dec W τ = true) ∧
        (RelayZeroErrorCapacity W < τ.toReal → dec W τ = false) := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  exact strict_threshold_undecidable_of_amplified hchan hbench
    (fun c k hk => ⟨fun h => ((hspec c k hk).1 h).1, fun h => ((hspec c k hk).2 h).2⟩)

/-- Deciding `τ < RelayCapacity W` is undecidable. -/
theorem relay_gt_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal < RelayCapacity W := by
  rintro ⟨dec, hdec, hiff⟩
  refine relay_strict_threshold_undecidable_of_effectiveGap hgap ⟨dec, hdec, fun W τ => ?_⟩
  refine ⟨fun hlt => (hiff W τ).mpr hlt, fun hgt => ?_⟩
  cases hd : dec W τ with
  | false => rfl
  | true => exact absurd ((hiff W τ).mp hd) (not_lt.mpr hgt.le)

/-- Deciding `τ ≤ RelayCapacity W` is undecidable. -/
theorem relay_ge_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal ≤ RelayCapacity W := by
  rintro ⟨dec, hdec, hiff⟩
  refine relay_strict_threshold_undecidable_of_effectiveGap hgap ⟨dec, hdec, fun W τ => ?_⟩
  refine ⟨fun hlt => (hiff W τ).mpr hlt.le, fun hgt => ?_⟩
  cases hd : dec W τ with
  | false => rfl
  | true => exact absurd ((hiff W τ).mp hd) (not_le.mpr hgt)

/-- Deciding `τ < RelayZeroErrorCapacity W` is undecidable. -/
theorem relay_zero_error_gt_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal < RelayZeroErrorCapacity W := by
  rintro ⟨dec, hdec, hiff⟩
  refine relay_zero_error_strict_threshold_undecidable_of_effectiveGap hgap ⟨dec, hdec, fun W τ => ?_⟩
  refine ⟨fun hlt => (hiff W τ).mpr hlt, fun hgt => ?_⟩
  cases hd : dec W τ with
  | false => rfl
  | true => exact absurd ((hiff W τ).mp hd) (not_lt.mpr hgt.le)

/-- Deciding `τ ≤ RelayZeroErrorCapacity W` is undecidable. -/
theorem relay_zero_error_ge_threshold_undecidable_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal ≤ RelayZeroErrorCapacity W := by
  rintro ⟨dec, hdec, hiff⟩
  refine relay_zero_error_strict_threshold_undecidable_of_effectiveGap hgap ⟨dec, hdec, fun W τ => ?_⟩
  refine ⟨fun hlt => (hiff W τ).mpr hlt.le, fun hgt => ?_⟩
  cases hd : dec W τ with
  | false => rfl
  | true => exact absurd ((hiff W τ).mp hd) (not_le.mpr hgt)

/-- Master reduction from pointwise FA-to-relay gap (`Relay.ChannelAndConverse`):
ordinary capacity uncomputability. -/
theorem relay_capacity_uncomputable_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    RelayCapacityUncomputable :=
  relay_capacity_uncomputable_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- Master reduction from pointwise FA-to-relay gap (`Relay.ChannelAndConverse`):
zero-error capacity uncomputability. -/
theorem relay_zero_error_uncomputable_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    RelayZeroErrorUncomputable :=
  relay_zero_error_uncomputable_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- Master reduction from pointwise FA-to-relay gap (`Relay.ChannelAndConverse`):
no computable alphabet-indexed capacity algorithm family. -/
theorem no_computable_relay_alphabet_family_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    NoComputableRelayAlphabetFamily :=
  no_computable_relay_alphabet_family_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- Master reduction from pointwise FA-to-relay gap (`Relay.ChannelAndConverse`):
ordinary rational strict-threshold undecidability. -/
theorem relay_strict_threshold_undecidable_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayCapacity W → dec W τ = true) ∧
        (RelayCapacity W < τ.toReal → dec W τ = false) :=
  relay_strict_threshold_undecidable_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- Master reduction from pointwise FA-to-relay gap (`Relay.ChannelAndConverse`):
zero-error rational strict-threshold undecidability. -/
theorem relay_zero_error_strict_threshold_undecidable_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayZeroErrorCapacity W → dec W τ = true) ∧
        (RelayZeroErrorCapacity W < τ.toReal → dec W τ = false) :=
  relay_zero_error_strict_threshold_undecidable_of_effectiveGap
    (relayEffectiveGap_of_pointwiseFAGap hpt)

/-! ## Section 5b: Zero-Error Families, Approximation Schemes, `Σ⁰₁`-Completeness & Blocklength Horizon -/

/-- No computable generator produces, for each alphabet-size tuple `(a, b, c, d)`, a program
approximating `RelayZeroErrorCapacity` on all rational relay channels of those sizes within `ε`. -/
def NoComputableRelayZeroErrorAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧ ∀ W : RationalRelayChannel,
        ∃ q : RatRep,
          Encodable.encode q ∈ (gen (W.a, W.b, W.c, W.d)).eval (Encodable.encode W) ∧
          |q.toReal - RelayZeroErrorCapacity W| ≤ ε

/-- Equivalence between uniform zero-error uncomputability and non-existence of a computable
alphabet-indexed zero-error approximation family. -/
theorem noComputableRelayZeroErrorAlphabetFamily_iff :
    NoComputableRelayZeroErrorAlphabetFamily ↔ RelayZeroErrorUncomputable := by
  constructor
  · rintro h ε hε ⟨f, hf, hspec⟩
    obtain ⟨c, hc⟩ := (RationalRelayChannel.computable_iff_program f).mp hf
    exact h ε hε ⟨fun _ => c, Computable.const c, fun W => ⟨f W, hc W, hspec W⟩⟩
  · rintro h ε hε ⟨gen, hgen, hspec⟩
    choose f hf herr using hspec
    have hp := Nat.Partrec.Code.eval_part.comp
      (hgen.comp RationalRelayChannel.computable_dims) Computable.encode
    exact h ε hε ⟨f, Computable.encode_iff.mp (hp.of_eq_tot hf), herr⟩

theorem no_computable_relay_zero_error_alphabet_family_of_effectiveGap (hgap : RelayEffectiveGap) :
    NoComputableRelayZeroErrorAlphabetFamily :=
  noComputableRelayZeroErrorAlphabetFamily_iff.mpr
    (relay_zero_error_uncomputable_of_effectiveGap hgap)

theorem no_computable_relay_zero_error_alphabet_family_of_pointwiseFAGap
    (hpt : RelayPointwiseFAGap) : NoComputableRelayZeroErrorAlphabetFamily :=
  no_computable_relay_zero_error_alphabet_family_of_effectiveGap
    (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- No computable precision-indexed approximation scheme computes `RelayCapacity W` to
arbitrary rational accuracy `1 / (k + 1)`. -/
def NoRelayCapacityApproximationScheme : Prop :=
  ¬ ∃ f : RationalRelayChannel → ℕ → RatRep,
    Computable₂ f ∧ ∀ (W : RationalRelayChannel) (k : ℕ),
      |(f W k).toReal - RelayCapacity W| ≤ 1 / ((k : ℝ) + 1)

/-- No computable precision-indexed approximation scheme computes `RelayZeroErrorCapacity W` to
arbitrary rational accuracy `1 / (k + 1)`. -/
def NoRelayZeroErrorApproximationScheme : Prop :=
  ¬ ∃ f : RationalRelayChannel → ℕ → RatRep,
    Computable₂ f ∧ ∀ (W : RationalRelayChannel) (k : ℕ),
      |(f W k).toReal - RelayZeroErrorCapacity W| ≤ 1 / ((k : ℝ) + 1)

theorem no_relay_capacity_approx_scheme_of_uncomputable (h : RelayCapacityUncomputable) :
    NoRelayCapacityApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  refine h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0), fun W => ?_⟩
  simpa using hspec W 0

theorem no_relay_zero_error_approx_scheme_of_uncomputable (h : RelayZeroErrorUncomputable) :
    NoRelayZeroErrorApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  refine h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0), fun W => ?_⟩
  simpa using hspec W 0

theorem no_relay_capacity_approx_scheme_of_effectiveGap (hgap : RelayEffectiveGap) :
    NoRelayCapacityApproximationScheme :=
  no_relay_capacity_approx_scheme_of_uncomputable (relay_capacity_uncomputable_of_effectiveGap hgap)

theorem no_relay_zero_error_approx_scheme_of_effectiveGap (hgap : RelayEffectiveGap) :
    NoRelayZeroErrorApproximationScheme :=
  no_relay_zero_error_approx_scheme_of_uncomputable
    (relay_zero_error_uncomputable_of_effectiveGap hgap)

theorem no_relay_capacity_approx_scheme_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    NoRelayCapacityApproximationScheme :=
  no_relay_capacity_approx_scheme_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

theorem no_relay_zero_error_approx_scheme_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    NoRelayZeroErrorApproximationScheme :=
  no_relay_zero_error_approx_scheme_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-- `ComputablePred` formulation: `{(W, τ) : τ < C(W)}` is not computable. -/
theorem relay_gt_threshold_not_computablePred_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ComputablePred (fun p : RationalRelayChannel × RatRep => p.2.toReal < RelayCapacity p.1) := by
  intro hp
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp hp
  refine relay_gt_threshold_undecidable_of_effectiveGap hgap ⟨fun W τ => f (W, τ), hf, fun W τ => ?_⟩
  have h := congrFun heq (W, τ)
  exact (eq_iff_iff.mp h).symm

/-- `ComputablePred` formulation: `{(W, τ) : τ ≤ C(W)}` is not computable. -/
theorem relay_ge_threshold_not_computablePred_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ComputablePred (fun p : RationalRelayChannel × RatRep => p.2.toReal ≤ RelayCapacity p.1) := by
  intro hp
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp hp
  refine relay_ge_threshold_undecidable_of_effectiveGap hgap ⟨fun W τ => f (W, τ), hf, fun W τ => ?_⟩
  have h := congrFun heq (W, τ)
  exact (eq_iff_iff.mp h).symm

/-- `ComputablePred` formulation: `{(W, τ) : τ < C_0(W)}` is not computable. -/
theorem relay_zero_error_gt_threshold_not_computablePred_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ComputablePred
      (fun p : RationalRelayChannel × RatRep => p.2.toReal < RelayZeroErrorCapacity p.1) := by
  intro hp
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp hp
  refine relay_zero_error_gt_threshold_undecidable_of_effectiveGap hgap
    ⟨fun W τ => f (W, τ), hf, fun W τ => ?_⟩
  have h := congrFun heq (W, τ)
  exact (eq_iff_iff.mp h).symm

/-- `ComputablePred` formulation: `{(W, τ) : τ ≤ C_0(W)}` is not computable. -/
theorem relay_zero_error_ge_threshold_not_computablePred_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ ComputablePred
      (fun p : RationalRelayChannel × RatRep => p.2.toReal ≤ RelayZeroErrorCapacity p.1) := by
  intro hp
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp hp
  refine relay_zero_error_ge_threshold_undecidable_of_effectiveGap hgap
    ⟨fun W τ => f (W, τ), hf, fun W τ => ?_⟩
  have h := congrFun heq (W, τ)
  exact (eq_iff_iff.mp h).symm

/-- Exact primitive-recursive Boolean test for `τ.toReal < Real.logb 2 M / n` (valid for
`0 < n` and `0 < M`), avoiding real arithmetic via `2^(n * num) < M^den`. -/
def RatRep.rateGt (n M : ℕ) (τ : RatRep) : Bool :=
  if τ.neg then decide (0 < τ.num ∨ 1 < M)
  else decide (2 ^ (n * τ.num) < M ^ τ.den)

lemma RatRep.rateGt_eq_true_iff {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (τ : RatRep) :
    τ.rateGt n M = true ↔ τ.toReal < Real.logb 2 (M : ℝ) / (n : ℝ) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_nonneg : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg (by norm_num) hM1
  have hden_pos : 0 < τ.den := Nat.succ_pos _
  have hdenr : (0 : ℝ) < (τ.den : ℝ) := Nat.cast_pos.mpr hden_pos
  unfold rateGt toReal toRat
  cases hneg : τ.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    push_cast
    rw [div_lt_div_iff₀ hdenr hnr]
    have hlog_lhs : Real.logb 2 ((2 ^ (n * τ.num) : ℕ) : ℝ) = (τ.num : ℝ) * (n : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul, mul_comm]
    have hlog_rhs : Real.logb 2 ((M ^ τ.den : ℕ) : ℝ) = Real.logb 2 (M : ℝ) * (τ.den : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow, mul_comm]
    rw [← hlog_lhs, ← hlog_rhs,
      Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  · simp only [↓reduceIte, decide_eq_true_eq]
    push_cast
    by_cases hnum : 0 < τ.num
    · have hneg_lt : -((τ.num : ℝ) / (τ.den : ℝ)) < 0 := by
        have hpos : (0 : ℝ) < (τ.num : ℝ) / (τ.den : ℝ) :=
          div_pos (Nat.cast_pos.mpr hnum) hdenr
        linarith
      have hdiv_nonneg : 0 ≤ Real.logb 2 (M : ℝ) / (n : ℝ) := div_nonneg hlog_nonneg hnr.le
      exact ⟨fun _ => lt_of_lt_of_le hneg_lt hdiv_nonneg, fun _ => Or.inl hnum⟩
    · have hnum0 : τ.num = 0 := Nat.eq_zero_of_not_pos hnum
      simp only [hnum0, Nat.cast_zero, zero_div, neg_zero, lt_self_iff_false, false_or]
      rw [div_pos_iff_of_pos_right hnr, Real.logb_pos_iff (by norm_num) hMr]
      exact_mod_cast Iff.rfl

lemma RatRep.primrec_rateGt :
    Primrec (fun t : (ℕ × ℕ) × RatRep => t.2.rateGt t.1.1 t.1.2) := by
  have hn : Primrec fun t : (ℕ × ℕ) × RatRep => t.1.1 := Primrec.fst.comp Primrec.fst
  have hM : Primrec fun t : (ℕ × ℕ) × RatRep => t.1.2 := Primrec.snd.comp Primrec.fst
  have hneg : Primrec fun t : (ℕ × ℕ) × RatRep => t.2.neg := RatRep.primrec_neg.comp Primrec.snd
  have hnum : Primrec fun t : (ℕ × ℕ) × RatRep => t.2.num := RatRep.primrec_num.comp Primrec.snd
  have hden : Primrec fun t : (ℕ × ℕ) × RatRep => t.2.den := RatRep.primrec_den.comp Primrec.snd
  have hdec : ∀ (p : (ℕ × ℕ) × RatRep → Prop) [DecidablePred p],
      PrimrecPred p → Primrec (fun t => decide (p t)) := fun p _ hp =>
    (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun t => by
      by_cases h : p t <;> simp [h]
  have hbranchT : PrimrecPred fun t : (ℕ × ℕ) × RatRep => 0 < t.2.num ∨ 1 < t.1.2 :=
    (Primrec.nat_lt.comp (Primrec.const 0) hnum).or
      (Primrec.nat_lt.comp (Primrec.const 1) hM)
  have hbranchF : PrimrecPred fun t : (ℕ × ℕ) × RatRep =>
      2 ^ (t.1.1 * t.2.num) < t.1.2 ^ t.2.den :=
    Primrec.nat_lt.comp
      (primrec₂_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp hn hnum))
      (primrec₂_nat_pow.comp hM hden)
  exact Primrec.ite (Primrec.eq.comp hneg (Primrec.const true))
    (hdec _ hbranchT) (hdec _ hbranchF)

/-- Characterization of strict lower rational thresholds for `RelayZeroErrorCapacity` as a
single existential witness over `RelayCode.Packed`. -/
theorem lt_relayZeroErrorCapacity_iff (W : RationalRelayChannel) (τ : RatRep) :
    τ.toReal < RelayZeroErrorCapacity W ↔
      ∃ B : RelayCode.Packed,
        B.W = W ∧ 0 < B.n ∧ B.code.ZeroError ∧ τ.rateGt B.n B.M = true := by
  unfold RelayZeroErrorCapacity
  rw [lt_csSup_iff (relayZeroErrorRates_bddAbove W) ⟨0, zero_mem_relayZeroErrorRates W⟩]
  constructor
  · rintro ⟨_, ⟨n, M, C, hn, hM, hZE, rfl⟩, hlt⟩
    exact ⟨⟨W, n, M, C⟩, rfl, hn, hZE, (τ.rateGt_eq_true_iff hn hM).mpr hlt⟩
  · rintro ⟨⟨W', n, M, C⟩, rfl, hn, hZE, hrate⟩
    have hM : 0 < M := C.message_pos
    exact ⟨Real.logb 2 (M : ℝ) / (n : ℝ), ⟨n, M, C, hn, hM, hZE, rfl⟩,
      (τ.rateGt_eq_true_iff hn hM).mp hrate⟩

/-- Helper: `f a = true` is a `PrimrecPred` whenever `f : α → Bool` is `Primrec`. -/
private lemma primrecPred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Primrec f) : PrimrecPred (fun a => f a = true) :=
  ⟨fun a => instDecidableEqBool (f a) true, hf.of_eq fun a => by cases h : f a <;> simp [h]⟩

/-- Any primitive-recursive relation projected existentially over a `Primcodable` witness type
is recursively enumerable (`REPred`). -/
private lemma rePred_of_primrec_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} [DecidableRel R] (hR : PrimrecRel R) :
    REPred (fun a => ∃ b : β, R a b) := by
  let check : α → ℕ → Bool := fun a k =>
    match Encodable.decode₂ β k with
    | none => false
    | some b => decide (R a b)
  have hdec : Primrec₂ (fun (p : α × ℕ) (b : β) => decide (R p.1 b)) :=
    hR.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hcheck : Primrec₂ check :=
    (Primrec.option_casesOn
      (Primrec.decode₂.comp Primrec.snd)
      (Primrec.const false)
      hdec).of_eq fun p => by
        dsimp only [check]
        cases Encodable.decode₂ β p.2 <;> rfl
  have hfind : Partrec (fun a : α => Nat.rfind (fun k => Part.some (check a k))) :=
    Partrec.rfind hcheck.to_comp.partrec
  have hunit : Partrec (fun a : α =>
      Part.map (fun _ => ()) (Nat.rfind (fun k => Part.some (check a k)))) :=
    Partrec.map hfind (Computable.const ()).to₂
  refine hunit.of_eq fun a => ?_
  refine Part.ext' ?_ (fun _ _ => rfl)
  have hdom : (Nat.rfind (p := fun k => Part.some (check a k))).Dom ↔ ∃ k, check a k = true := by
    rw [@Nat.rfind_dom (fun k => Part.some (check a k))]
    simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  rw [Part.map_Dom, hdom]
  change (∃ k, check a k = true) ↔ ∃ (_ : ∃ b, R a b), True
  simp only [exists_prop, and_true]
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [check] at hk
    cases hdec : Encodable.decode₂ β k with
    | none => simp [hdec] at hk
    | some b =>
      simp only [hdec, decide_eq_true_eq] at hk
      exact ⟨b, hk⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, ?_⟩
    simp [check, Encodable.decode₂_encode, hb]

/-- **Unconditional `Σ⁰₁` Upper Bound (`REPred`)**: the strict lower rational threshold language
`{(W, τ) : τ < RelayZeroErrorCapacity W}` is recursively enumerable for all finite rational
strictly causal relay channels. -/
theorem relayZeroErrorCapacity_gt_re :
    REPred (fun p : RationalRelayChannel × RatRep => p.2.toReal < RelayZeroErrorCapacity p.1) := by
  let X := (RationalRelayChannel × RatRep) × RelayCode.Packed
  let R : (RationalRelayChannel × RatRep) → RelayCode.Packed → Prop :=
    fun p B => B.W = p.1 ∧ 0 < B.n ∧ B.code.ZeroError ∧ p.2.rateGt B.n B.M = true
  have hR : PrimrecRel R := by
    have hpW : Primrec fun x : X => x.1.1 := Primrec.fst.comp Primrec.fst
    have hptau : Primrec fun x : X => x.1.2 := Primrec.snd.comp Primrec.fst
    have hBW : Primrec fun x : X => x.2.W := RelayCode.Packed.primrec_W.comp Primrec.snd
    have hBn : Primrec fun x : X => x.2.n := RelayCode.Packed.primrec_n.comp Primrec.snd
    have hBM : Primrec fun x : X => x.2.M := RelayCode.Packed.primrec_M.comp Primrec.snd
    have hW : PrimrecPred fun x : X => x.2.W = x.1.1 :=
      (Primrec.eq.comp (Primrec.encode.comp hBW) (Primrec.encode.comp hpW)).of_eq fun x =>
        Encodable.encode_injective.eq_iff
    have hn : PrimrecPred fun x : X => 0 < x.2.n :=
      Primrec.nat_lt.comp (Primrec.const 0) hBn
    have hZE : PrimrecPred fun x : X => x.2.code.ZeroError :=
      RelayCode.Packed.primrec_zeroError.comp Primrec.snd
    have hrateFn : Primrec fun x : X => x.1.2.rateGt x.2.n x.2.M :=
      (RatRep.primrec_rateGt.comp ((hBn.pair hBM).pair hptau)).of_eq fun _ => rfl
    have hrate : PrimrecPred fun x : X => x.1.2.rateGt x.2.n x.2.M = true :=
      primrecPred_eq_true hrateFn
    exact hW.and (hn.and (hZE.and hrate))
  exact (rePred_of_primrec_exists hR).of_eq fun p => (lt_relayZeroErrorCapacity_iff p.1 p.2).symm

/-- Helper constructing the computable half-integer threshold `B - 1 / 2` as a `RatRep`. -/
private def ratHalfBelow (B : ℕ) : RatRep :=
  if B = 0 then ⟨true, 1, 1⟩ else ⟨false, 2 * B - 1, 1⟩

private lemma primrec_ratHalfBelow : Primrec ratHalfBelow := by
  have hpos : Primrec (fun B : ℕ => RatRep.mk false (2 * B - 1) 1) :=
    RatRep.primrec_mk.comp
      ((Primrec.const false).pair
        ((Primrec.nat_sub.comp
            (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
            (Primrec.const 1)).pair
          (Primrec.const 1)))
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const (RatRep.mk true 1 1)) hpos

private lemma ratHalfBelow_toReal (B : ℕ) : (ratHalfBelow B).toReal = (B : ℝ) - 1 / 2 := by
  dsimp only [ratHalfBelow, RatRep.toReal, RatRep.toRat, RatRep.den]
  by_cases h0 : B = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : 1 ≤ 2 * B := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring

/-- Computable many-one reduction from `HaltsOnEmptyInput` to `{(W, τ) : τ < C_0(W)}`
(`Σ⁰₁`-hardness, completing `Σ⁰₁`-completeness together with `relayZeroErrorCapacity_gt_re`). -/
theorem haltsOnEmptyInput_manyOne_relayZeroError_gt_of_effectiveGap (hgap : RelayEffectiveGap) :
    ∃ f : Nat.Partrec.Code → RationalRelayChannel × RatRep,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        HaltsOnEmptyInput c ↔ (f c).2.toReal < RelayZeroErrorCapacity (f c).1 := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  let f : Nat.Partrec.Code → RationalRelayChannel × RatRep :=
    fun c => (chanAmp c 2, ratHalfBelow (benchAmp c 2))
  refine ⟨f, (hchan.comp Computable.id (Computable.const 2)).pair
    (primrec_ratHalfBelow.to_comp.comp (hbench.comp Computable.id (Computable.const 2))), fun c => ?_⟩
  obtain ⟨hyes, hno⟩ := hspec c 2 (by decide)
  dsimp only [f]
  rw [ratHalfBelow_toReal]
  constructor
  · intro hh
    linarith [(hyes hh).1]
  · intro hlt
    by_contra hnh
    have hcap := (hno hnh).2
    norm_num at hcap
    linarith

/-- Computable many-one reduction from `HaltsOnEmptyInput` to `{(W, τ) : τ < C(W)}`. -/
theorem haltsOnEmptyInput_manyOne_relayCapacity_gt_of_effectiveGap (hgap : RelayEffectiveGap) :
    ∃ f : Nat.Partrec.Code → RationalRelayChannel × RatRep,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        HaltsOnEmptyInput c ↔ (f c).2.toReal < RelayCapacity (f c).1 := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  let f : Nat.Partrec.Code → RationalRelayChannel × RatRep :=
    fun c => (chanAmp c 2, ratHalfBelow (benchAmp c 2))
  refine ⟨f, (hchan.comp Computable.id (Computable.const 2)).pair
    (primrec_ratHalfBelow.to_comp.comp (hbench.comp Computable.id (Computable.const 2))), fun c => ?_⟩
  obtain ⟨hyes, hno⟩ := hspec c 2 (by decide)
  dsimp only [f]
  rw [ratHalfBelow_toReal]
  constructor
  · intro hh
    linarith [(hyes hh).2]
  · intro hlt
    by_contra hnh
    have hcap := (hno hnh).1
    norm_num at hcap
    linarith

/-- Pullback of `REPred` along a computable map. -/
private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun a => p (f a)) :=
  Partrec.comp hp hf

/-- `RelayZeroErrorCapacity` is not upper-semicomputable: `{(W, τ) : C_0(W) ≤ τ}` is not `REPred`. -/
theorem relayZeroErrorCapacity_le_not_re_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 ≤ p.2.toReal) := by
  intro hre
  obtain ⟨f, hf, hiff⟩ := haltsOnEmptyInput_manyOne_relayZeroError_gt_of_effectiveGap hgap
  have hcomp : REPred (fun c => ¬ HaltsOnEmptyInput c) :=
    (rePred_comp hre hf).of_eq fun c => by rw [hiff c, not_lt]
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- Strict upper threshold `{(W, τ) : C_0(W) < τ}` is not `REPred` (no computable upper
semidecision procedure for zero-error capacity). -/
theorem relayZeroErrorCapacity_lt_not_re_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 < p.2.toReal) := by
  intro hre
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  let f : Nat.Partrec.Code → RationalRelayChannel × RatRep :=
    fun c => (chanAmp c 2, ratHalfBelow (benchAmp c 2))
  have hf : Computable f :=
    (hchan.comp Computable.id (Computable.const 2)).pair
      (primrec_ratHalfBelow.to_comp.comp (hbench.comp Computable.id (Computable.const 2)))
  have hcomp : REPred (fun c => ¬ HaltsOnEmptyInput c) :=
    (rePred_comp hre hf).of_eq fun c => by
      obtain ⟨hyes, hno⟩ := hspec c 2 (by decide)
      dsimp only [f]
      rw [ratHalfBelow_toReal]
      constructor
      · intro hlt hh
        linarith [(hyes hh).1]
      · intro hnh
        have hcap := (hno hnh).2
        norm_num at hcap
        linarith
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- `RelayCapacity` is not upper-semicomputable: `{(W, τ) : C(W) ≤ τ}` is not `REPred`. -/
theorem relayCapacity_le_not_re_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 ≤ p.2.toReal) := by
  intro hre
  obtain ⟨f, hf, hiff⟩ := haltsOnEmptyInput_manyOne_relayCapacity_gt_of_effectiveGap hgap
  have hcomp : REPred (fun c => ¬ HaltsOnEmptyInput c) :=
    (rePred_comp hre hf).of_eq fun c => by rw [hiff c, not_lt]
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- Strict upper threshold `{(W, τ) : C(W) < τ}` is not `REPred` (no computable converging
sequence of outer bounds for ordinary relay capacity). -/
theorem relayCapacity_lt_not_re_of_effectiveGap (hgap : RelayEffectiveGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 < p.2.toReal) := by
  intro hre
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  let f : Nat.Partrec.Code → RationalRelayChannel × RatRep :=
    fun c => (chanAmp c 2, ratHalfBelow (benchAmp c 2))
  have hf : Computable f :=
    (hchan.comp Computable.id (Computable.const 2)).pair
      (primrec_ratHalfBelow.to_comp.comp (hbench.comp Computable.id (Computable.const 2)))
  have hcomp : REPred (fun c => ¬ HaltsOnEmptyInput c) :=
    (rePred_comp hre hf).of_eq fun c => by
      obtain ⟨hyes, hno⟩ := hspec c 2 (by decide)
      dsimp only [f]
      rw [ratHalfBelow_toReal]
      constructor
      · intro hlt hh
        linarith [(hyes hh).2]
      · intro hnh
        have hcap := (hno hnh).1
        norm_num at hcap
        linarith
  exact ComputablePred.halting_problem_not_re 0 hcomp

theorem relayZeroErrorCapacity_le_not_re_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 ≤ p.2.toReal) :=
  relayZeroErrorCapacity_le_not_re_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

theorem relayZeroErrorCapacity_lt_not_re_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 < p.2.toReal) :=
  relayZeroErrorCapacity_lt_not_re_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

theorem relayCapacity_le_not_re_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 ≤ p.2.toReal) :=
  relayCapacity_le_not_re_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

theorem relayCapacity_lt_not_re_of_pointwiseFAGap (hpt : RelayPointwiseFAGap) :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 < p.2.toReal) :=
  relayCapacity_lt_not_re_of_effectiveGap (relayEffectiveGap_of_pointwiseFAGap hpt)

/-! ### Bounded-Blocklength Decidability vs. No Computable Zero-Error Blocklength Horizon -/

/-- All length-`k` lists with elements drawn from `alph`. -/
private def allWords {α : Type*} (alph : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => (allWords alph k).foldl (fun acc w => acc ++ alph.map (fun x => x :: w)) []

private lemma mem_foldl_append_map {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (init : List β) (y : β),
      y ∈ l.foldl (fun acc a => acc ++ f a) init ↔ y ∈ init ∨ ∃ a ∈ l, y ∈ f a
  | [], init, y => by simp
  | a :: l, init, y => by
    simp only [List.foldl_cons, mem_foldl_append_map f l, List.mem_append, List.mem_cons]
    constructor
    · rintro ((hy | hy) | ⟨b, hb, hy⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨a, Or.inl rfl, hy⟩
      · exact Or.inr ⟨b, Or.inr hb, hy⟩
    · rintro (hy | ⟨b, rfl | hb, hy⟩)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨b, hb, hy⟩

private lemma mem_allWords {α : Type*} (alph : List α) :
    ∀ (k : ℕ) (w : List α), w ∈ allWords alph k ↔ w.length = k ∧ ∀ x ∈ w, x ∈ alph
  | 0, w => by
    cases w with
    | nil => simp [allWords]
    | cons _ _ => simp [allWords]
  | k + 1, w => by
    simp only [allWords, mem_foldl_append_map, List.not_mem_nil, false_or, List.mem_map]
    constructor
    · rintro ⟨w', hw', x, hx, rfl⟩
      obtain ⟨hlen, hall⟩ := (mem_allWords alph k w').mp hw'
      exact ⟨by simp [hlen], fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hall y hy'⟩
    · cases w with
      | nil => simp
      | cons x w' =>
        rintro ⟨hlen, hall⟩
        refine ⟨w', (mem_allWords alph k w').mpr ⟨by simpa using hlen,
          fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩,
          x, hall x List.mem_cons_self, rfl⟩

private lemma primrec₂_allWords {α : Type*} [Primcodable α] :
    Primrec₂ (allWords (α := α)) := by
  have hstep : Primrec₂ (fun (alph : List α) (s : ℕ × List (List α)) =>
      s.2.foldl (fun acc w => acc ++ alph.map (fun x => x :: w)) []) := by
    have hfold : Primrec₂ (fun (p : List α × ℕ × List (List α))
        (q : List (List α) × List α) =>
        q.1 ++ p.1.map (fun x => x :: q.2)) := by
      have hcons : Primrec₂ (fun (r : (List α × ℕ × List (List α)) × (List (List α) × List α))
          (x : α) => x :: r.2.2) :=
        Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      have hmap : Primrec (fun r : (List α × ℕ × List (List α)) × (List (List α) × List α) =>
          r.1.1.map (fun x => x :: r.2.2)) :=
        Primrec.list_map (Primrec.fst.comp Primrec.fst) hcons
      exact Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) hmap
    exact Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const []) hfold
  refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun alph k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Nat.rec (motive := fun _ => List (List α)) [[]]
      (fun _ IH => IH.foldl (fun acc w => acc ++ alph.map (fun x => x :: w)) []) k).foldl
      (fun acc w => acc ++ alph.map (fun x => x :: w)) [] = allWords alph (k + 1)
    rw [ih]
    rfl

/-- Exact number of strict relay history prefixes up to time `n`: `∑ i : Fin n, c ^ i`. -/
private def prefixCount (c n : ℕ) : ℕ :=
  ∑ i : Fin n, c ^ i.val

private lemma primrec₂_prefixCount : Primrec₂ prefixCount := by
  have hstep : Primrec₂ fun (c : ℕ) (p : ℕ × ℕ) => p.2 + c ^ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec₂_nat_pow.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  refine (Primrec.nat_rec (Primrec.const 0) hstep).of_eq fun c n => ?_
  induction n with
  | zero => simp [prefixCount]
  | succ n ih =>
    change Nat.rec 0 (fun k IH => IH + c ^ k) n + c ^ n = prefixCount c (n + 1)
    rw [ih]
    unfold prefixCount
    rw [Fin.sum_univ_castSucc]
    rfl

/-- Predicate: channel `W` admits a zero-error strictly causal block code at `(n, M)`. -/
def HasZeroErrorCode (W : RationalRelayChannel) (n M : ℕ) : Prop :=
  ∃ C : RelayCode W n M, C.ZeroError

private lemma hasZeroErrorCode_iff_lists (W : RationalRelayChannel) (n M : ℕ) :
    HasZeroErrorCode W n M ↔
      ∃ e ∈ allWords (allWords (List.range W.a) n) M,
      ∃ r ∈ allWords (List.range W.b) (prefixCount W.c n),
      ∃ d ∈ allWords (List.range M) (W.d ^ n),
        match RelayCode.Packed.ofRaw? (W.toRaw, n, M, (e, r, d)) with
        | some B => B.code.ZeroError
        | none => False := by
  constructor
  · rintro ⟨C, hZE⟩
    have hv := C.valid_toRaw
    refine ⟨C.toRaw.1, ?_, C.toRaw.2.1, ?_, C.toRaw.2.2, ?_, ?_⟩
    · rw [mem_allWords]
      exact ⟨hv.1.1, fun w hw => (mem_allWords _ _ _).mpr
        ⟨(hv.1.2 w hw).1, fun x hx => List.mem_range.mpr ((hv.1.2 w hw).2 x hx)⟩⟩
    · rw [mem_allWords]
      exact ⟨hv.2.1.1, fun u hu => List.mem_range.mpr (hv.2.1.2 u hu)⟩
    · rw [mem_allWords]
      exact ⟨hv.2.2.1, fun m hm => List.mem_range.mpr (hv.2.2.2 m hm)⟩
    · let B : RelayCode.Packed := ⟨W, n, M, C⟩
      have hraw : (W.toRaw, n, M, (C.toRaw.1, C.toRaw.2.1, C.toRaw.2.2)) = B.toRaw := rfl
      rw [hraw, RelayCode.Packed.ofRaw?_toRaw]
      exact hZE
  · rintro ⟨e, _, r, _, d, _, hmatch⟩
    cases hopt : RelayCode.Packed.ofRaw? (W.toRaw, n, M, (e, r, d)) with
    | none => simp [hopt] at hmatch
    | some B =>
      simp only [hopt] at hmatch
      have hraw := RelayCode.Packed.ofRaw?_eq_some_iff.mp hopt
      rcases B with ⟨W', n', M', C'⟩
      dsimp only [RelayCode.Packed.toRaw] at hraw
      rcases Prod.mk.inj hraw with ⟨hWraw, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hn', hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨hM', _⟩
      have hW : W' = W := by
        have h1 := RationalRelayChannel.ofRaw?_toRaw W'
        rw [hWraw, RationalRelayChannel.ofRaw?_toRaw] at h1
        exact Option.some.inj h1.symm
      subst hW; subst hn'; subst hM'
      exact ⟨C', hmatch⟩

lemma primrecPred_hasZeroErrorCode :
    PrimrecPred (fun p : RationalRelayChannel × ℕ × ℕ => HasZeroErrorCode p.1 p.2.1 p.2.2) := by
  let P := RationalRelayChannel × ℕ × ℕ
  let check : P × (List (List ℕ) × List ℕ × List ℕ) → Prop := fun q =>
    match RelayCode.Packed.ofRaw? (q.1.1.toRaw, q.1.2.1, q.1.2.2, q.2) with
    | some B => B.code.ZeroError
    | none => False
  have hcheck : PrimrecPred check := by
    have havg : Primrec fun q : P × (List (List ℕ) × List ℕ × List ℕ) =>
        RelayCode.Packed.avgErrorRat? (q.1.1.toRaw, q.1.2.1, q.1.2.2, q.2) :=
      RelayCode.Packed.primrec_avgErrorRat?.comp
        ((RationalRelayChannel.primrec_toRaw.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
    refine (Primrec.eq.comp (Primrec.encode.comp havg)
      (Primrec.const (Encodable.encode (some (RatRep.ofRat 0))))).of_eq fun q => ?_
    rw [Encodable.encode_injective.eq_iff]
    dsimp only [check, RelayCode.Packed.avgErrorRat?]
    cases RelayCode.Packed.ofRaw? (q.1.1.toRaw, q.1.2.1, q.1.2.2, q.2) with
    | none => simp
    | some B =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro heq
        have hrat : B.code.avgErrorRat = 0 := by
          have := congrArg RatRep.toRat heq
          simpa [RatRep.toRat_ofRat] using this
        exact B.code.zeroError_iff_avgErrorRat_zero.mpr hrat
      · intro hZE
        rw [B.code.zeroError_iff_avgErrorRat_zero.mp hZE]
  have hcheckD : PrimrecRel (fun (d : List ℕ) (q : P × List (List ℕ) × List ℕ) =>
      check (q.1, (q.2.1, q.2.2, d))) :=
    hcheck.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst)))
  have hexD : PrimrecRel (fun (r : List ℕ) (q : P × List (List ℕ)) =>
      ∃ d ∈ allWords (List.range q.1.2.2) (q.1.1.d ^ q.1.2.1),
        check (q.1, (q.2, r, d))) := by
    let D := List ℕ × (P × List (List ℕ))
    have hW : Primrec fun q : D => q.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hWdims : Primrec fun q : D => q.2.1.1.dims :=
      RationalRelayChannel.primrec_dims.comp hW
    have hd : Primrec fun q : D => q.2.1.1.d :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hWdims))
    have hn : Primrec fun q : D => q.2.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hM : Primrec fun q : D => q.2.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hdList : Primrec fun q : D => allWords (List.range q.2.1.2.2) (q.2.1.1.d ^ q.2.1.2.1) :=
      primrec₂_allWords.comp (Primrec.list_range.comp hM) (primrec₂_nat_pow.comp hd hn)
    have harg : Primrec fun q : D => (q.2.1, (q.2.2, q.1)) :=
      (Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair Primrec.fst)
    exact (PrimrecRel.exists_mem_list hcheckD).comp hdList harg
  have hexR : PrimrecRel (fun (e : List (List ℕ)) (p : P) =>
      ∃ r ∈ allWords (List.range p.1.b) (prefixCount p.1.c p.2.1),
      ∃ d ∈ allWords (List.range p.2.2) (p.1.d ^ p.2.1),
        check (p, (e, r, d))) := by
    let E := List (List ℕ) × P
    have hW : Primrec fun q : E => q.2.1 := Primrec.fst.comp Primrec.snd
    have hWdims : Primrec fun q : E => q.2.1.dims :=
      RationalRelayChannel.primrec_dims.comp hW
    have hb : Primrec fun q : E => q.2.1.b := Primrec.fst.comp (Primrec.snd.comp hWdims)
    have hc : Primrec fun q : E => q.2.1.c :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hWdims))
    have hn : Primrec fun q : E => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hrList : Primrec fun q : E => allWords (List.range q.2.1.b) (prefixCount q.2.1.c q.2.2.1) :=
      primrec₂_allWords.comp (Primrec.list_range.comp hb) (primrec₂_prefixCount.comp hc hn)
    exact (PrimrecRel.exists_mem_list hexD).comp hrList (Primrec.snd.pair Primrec.fst)
  have hexE : PrimrecPred (fun p : P =>
      ∃ e ∈ allWords (allWords (List.range p.1.a) p.2.1) p.2.2,
      ∃ r ∈ allWords (List.range p.1.b) (prefixCount p.1.c p.2.1),
      ∃ d ∈ allWords (List.range p.2.2) (p.1.d ^ p.2.1),
        check (p, (e, r, d))) := by
    have ha : Primrec fun p : P => p.1.a :=
      Primrec.fst.comp (RationalRelayChannel.primrec_dims.comp Primrec.fst)
    have hn : Primrec fun p : P => p.2.1 := Primrec.fst.comp Primrec.snd
    have hM : Primrec fun p : P => p.2.2 := Primrec.snd.comp Primrec.snd
    have heList := primrec₂_allWords.comp
      (primrec₂_allWords.comp (Primrec.list_range.comp ha) hn) hM
    exact (PrimrecRel.exists_mem_list hexR).comp heList Primrec.id
  exact hexE.of_eq fun p => (hasZeroErrorCode_iff_lists p.1 p.2.1 p.2.2).symm

/-- Predicate: channel `W` admits a zero-error code of blocklength `1 ≤ n ≤ H` with rate `> τ`. -/
def HasZeroErrorCodeWithin (W : RationalRelayChannel) (H : ℕ) (τ : RatRep) : Prop :=
  ∃ (n M : ℕ) (C : RelayCode W n M),
    0 < n ∧ n ≤ H ∧ 0 < M ∧ C.ZeroError ∧ τ.toReal < Real.logb 2 (M : ℝ) / (n : ℝ)

private lemma hasZeroErrorCodeWithin_iff (W : RationalRelayChannel) (H : ℕ) (τ : RatRep) :
    HasZeroErrorCodeWithin W H τ ↔
      ∃ n ∈ List.range (H + 1), 0 < n ∧
      ∃ M ∈ List.range (W.d ^ n + 1), 0 < M ∧
        τ.rateGt n M = true ∧ HasZeroErrorCode W n M := by
  constructor
  · rintro ⟨n, M, C, hn, hnH, hM, hZE, hrate⟩
    have hMle : M ≤ W.d ^ n := by
      have hcard := C.success_mass_le
      rw [C.zeroError_iff_avgError_zero.mp hZE, sub_zero, one_mul] at hcard
      exact_mod_cast hcard
    refine ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hnH), hn,
      M, List.mem_range.mpr (Nat.lt_succ_of_le hMle), hM,
      (τ.rateGt_eq_true_iff hn hM).mpr hrate, C, hZE⟩
  · rintro ⟨n, hnMem, hn, M, _, hM, hrate, C, hZE⟩
    exact ⟨n, M, C, hn, Nat.lt_succ_iff.mp (List.mem_range.mp hnMem), hM, hZE,
      (τ.rateGt_eq_true_iff hn hM).mp hrate⟩

private lemma primrec_channel_d : Primrec RationalRelayChannel.d :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp RationalRelayChannel.primrec_dims))

/-- **Unconditional Finite-Horizon Decidability**: testing whether channel `W` admits a
zero-error code of blocklength `≤ H` with rate `> τ` is primitive recursive (`PrimrecPred`). -/
theorem primrecPred_hasZeroErrorCodeWithin :
    PrimrecPred (fun q : RationalRelayChannel × ℕ × RatRep =>
      HasZeroErrorCodeWithin q.1 q.2.1 q.2.2) := by
  let Q := RationalRelayChannel × ℕ × RatRep
  have hMbody : PrimrecRel (fun (M : ℕ) (p : Q × ℕ) =>
      0 < M ∧ p.1.2.2.rateGt p.2 M = true ∧ HasZeroErrorCode p.1.1 p.2 M) := by
    let T := ℕ × (Q × ℕ)
    have hM : Primrec fun x : T => x.1 := Primrec.fst
    have hW : Primrec fun x : T => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have htau : Primrec fun x : T => x.2.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hn : Primrec fun x : T => x.2.2 := Primrec.snd.comp Primrec.snd
    have hMpos : PrimrecPred fun x : T => 0 < x.1 :=
      Primrec.nat_lt.comp (Primrec.const 0) hM
    have hrate : PrimrecPred fun x : T => x.2.1.2.2.rateGt x.2.2 x.1 = true :=
      primrecPred_eq_true ((RatRep.primrec_rateGt.comp ((hn.pair hM).pair htau)).of_eq fun _ => rfl)
    have hze : PrimrecPred fun x : T => HasZeroErrorCode x.2.1.1 x.2.2 x.1 :=
      primrecPred_hasZeroErrorCode.comp (hW.pair (hn.pair hM))
    exact hMpos.and (hrate.and hze)
  have hNbody : PrimrecRel (fun (n : ℕ) (q : Q) =>
      0 < n ∧ ∃ M ∈ List.range (q.1.d ^ n + 1),
        0 < M ∧ q.2.2.rateGt n M = true ∧ HasZeroErrorCode q.1 n M) := by
    let S := ℕ × Q
    have hn : Primrec fun x : S => x.1 := Primrec.fst
    have hW : Primrec fun x : S => x.2.1 := Primrec.fst.comp Primrec.snd
    have hd : Primrec fun x : S => x.2.1.d := primrec_channel_d.comp hW
    have hMlist : Primrec fun x : S => List.range (x.2.1.d ^ x.1 + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp (primrec₂_nat_pow.comp hd hn))
    have hnPos : PrimrecPred fun x : S => 0 < x.1 :=
      Primrec.nat_lt.comp (Primrec.const 0) hn
    have hexM : PrimrecPred fun x : S =>
        ∃ M ∈ List.range (x.2.1.d ^ x.1 + 1),
          0 < M ∧ x.2.2.2.rateGt x.1 M = true ∧ HasZeroErrorCode x.2.1 x.1 M :=
      (PrimrecRel.exists_mem_list hMbody).comp hMlist (Primrec.snd.pair Primrec.fst)
    exact hnPos.and hexM
  have hNlist : Primrec fun q : Q => List.range (q.2.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have hexN : PrimrecPred fun q : Q =>
      ∃ n ∈ List.range (q.2.1 + 1), 0 < n ∧
      ∃ M ∈ List.range (q.1.d ^ n + 1),
        0 < M ∧ q.2.2.rateGt n M = true ∧ HasZeroErrorCode q.1 n M :=
    (PrimrecRel.exists_mem_list hNbody).comp hNlist Primrec.id
  exact hexN.of_eq fun q => (hasZeroErrorCodeWithin_iff q.1 q.2.1 q.2.2).symm

/-- For any computable blocklength horizon `H`, deciding whether `W` achieves zero-error rate
strictly above `τ` within blocklength `≤ H W` is computable. -/
theorem relayZeroError_bounded_blocklength_decidable
    {H : RationalRelayChannel → ℕ} (hH : Computable H) :
    ComputablePred (fun p : RationalRelayChannel × RatRep =>
      HasZeroErrorCodeWithin p.1 (H p.1) p.2) := by
  obtain ⟨inst, hprim⟩ := primrecPred_hasZeroErrorCodeWithin
  exact ⟨fun p => inst (p.1, H p.1, p.2),
    hprim.to_comp.comp (Computable.fst.pair ((hH.comp Computable.fst).pair Computable.snd))⟩

/-- No computable blocklength horizon `H(W)` suffices to approximate `RelayZeroErrorCapacity W`
within any fixed additive error `ε > 0`. -/
def NoComputableRelayZeroErrorBlockHorizon : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ H : RationalRelayChannel → ℕ,
      Computable H ∧ ∀ W : RationalRelayChannel,
        ∃ (n M : ℕ) (C : RelayCode W n M),
          0 < n ∧ n ≤ H W ∧ 0 < M ∧ C.ZeroError ∧
          RelayZeroErrorCapacity W - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ)

/-- Effective gap rules out any computable zero-error blocklength horizon: no computable
function `H(W)` can bound the blocklength needed to get within `ε` of `C_0(W)`. -/
theorem no_computable_relay_zero_error_blockHorizon_of_effectiveGap (hgap : RelayEffectiveGap) :
    NoComputableRelayZeroErrorBlockHorizon := by
  obtain ⟨chanAmp, benchAmp, hchan, hbench, hspec⟩ := relayAmplifiedGap_of_effectiveGap hgap
  intro ε hε ⟨H, hH, hHspec⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set k : ℕ := m + 2
  have hk : 0 < k := by omega
  let tauOf : ℕ → RatRep := fun B =>
    if B ≤ m then ⟨true, 2 * (m - B) + 1, 1⟩ else ⟨false, 2 * (B - m) - 1, 1⟩
  have htauOf : Primrec tauOf := by
    have hbrT : Primrec fun B : ℕ => RatRep.mk true (2 * (m - B) + 1) 1 :=
      RatRep.primrec_mk.comp
        ((Primrec.const true).pair
          ((Primrec.nat_add.comp
              (Primrec.nat_mul.comp (Primrec.const 2)
                (Primrec.nat_sub.comp (Primrec.const m) Primrec.id))
              (Primrec.const 1)).pair
            (Primrec.const 1)))
    have hbrF : Primrec fun B : ℕ => RatRep.mk false (2 * (B - m) - 1) 1 :=
      RatRep.primrec_mk.comp
        ((Primrec.const false).pair
          ((Primrec.nat_sub.comp
              (Primrec.nat_mul.comp (Primrec.const 2)
                (Primrec.nat_sub.comp Primrec.id (Primrec.const m)))
              (Primrec.const 1)).pair
            (Primrec.const 1)))
    exact Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const m)) hbrT hbrF
  have htauOf_val : ∀ B : ℕ, (tauOf B).toReal = (B : ℝ) - (m : ℝ) - 1 / 2 := by
    intro B
    dsimp only [tauOf, RatRep.toReal, RatRep.toRat, RatRep.den]
    by_cases hle : B ≤ m
    · simp only [hle, ↓reduceIte]
      have hsub : ((m - B : ℕ) : ℝ) = (m : ℝ) - (B : ℝ) := Nat.cast_sub hle
      push_cast
      rw [hsub]
      ring
    · simp only [hle, ↓reduceIte]
      have hlt : m < B := Nat.lt_of_not_le hle
      have h1 : 1 ≤ 2 * (B - m) := by omega
      have hsub : ((B - m : ℕ) : ℝ) = (B : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
      rw [Nat.cast_sub h1]
      push_cast
      rw [hsub]
      ring
  obtain ⟨instWithin, hdecWithin⟩ := relayZeroError_bounded_blocklength_decidable hH
  let g : Nat.Partrec.Code → RationalRelayChannel × RatRep :=
    fun c => (chanAmp c k, tauOf (benchAmp c k))
  have hg : Computable g :=
    (hchan.comp Computable.id (Computable.const k)).pair
      (htauOf.to_comp.comp (hbench.comp Computable.id (Computable.const k)))
  have hpred : ComputablePred HaltsOnEmptyInput :=
    ComputablePred.of_eq
      (show ComputablePred (fun c => HasZeroErrorCodeWithin (g c).1 (H (g c).1) (g c).2) from
        ⟨fun c => instWithin (g c), hdecWithin.comp hg⟩)
      fun c => by
      obtain ⟨hyes, hno⟩ := hspec c k hk
      dsimp only [g]
      constructor
      · rintro ⟨n, M, C, hn, _, hM, hZE, hrate⟩
        by_contra hnh
        have hcap := (hno hnh).2
        have hmem : Real.logb 2 (M : ℝ) / (n : ℝ) ≤ RelayZeroErrorCapacity (chanAmp c k) :=
          le_csSup (relayZeroErrorRates_bddAbove _) ⟨n, M, C, hn, hM, hZE, rfl⟩
        rw [htauOf_val] at hrate
        have hkr : (k : ℝ) = (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
        linarith
      · intro hh
        obtain ⟨n, M, C, hn, hnH, hM, hZE, hrate⟩ := hHspec (chanAmp c k)
        refine ⟨n, M, C, hn, hnH, hM, hZE, ?_⟩
        rw [htauOf_val]
        linarith [(hyes hh).1]
  exact ComputablePred.halting_problem 0 hpred

theorem no_computable_relay_zero_error_blockHorizon_of_pointwiseFAGap
    (hpt : RelayPointwiseFAGap) : NoComputableRelayZeroErrorBlockHorizon :=
  no_computable_relay_zero_error_blockHorizon_of_effectiveGap
    (relayEffectiveGap_of_pointwiseFAGap hpt)

/-! ## Section 6: Exact Benchmark Verification of Section 10 Toy Relay Channel (`C_0 = C = 1 + h`)

Independent of FA, we verify Section 10 of `single-relay-gap.md`: for every `h : ℕ`,
the strictly causal delay-1 toy relay channel where the relay observes two independent
uniform `h`-bit strings `(X_0, X_1)`, inputs a pair `(T_0, T_1)`, the source sends
`(s, r, u)`, and the destination sees `(s, T_r, u ⊕ X_s)` has exact ordinary and
zero-error capacity `1 + h` (in particular, `C_0 = C = 3` at `h = 2`). -/

section ToyRelayChannel

def bitXor (x y : Fin 2) : Fin 2 :=
  ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by decide)⟩

private lemma bitXor_cancel (u x : Fin 2) : bitXor (bitXor u x) x = u := by
  fin_cases u <;> fin_cases x <;> decide

private lemma bitXor_left_cancel (u x : Fin 2) : bitXor u (bitXor u x) = x := by
  fin_cases u <;> fin_cases x <;> decide

def vecXor (h : ℕ) (u x : Fin (2 ^ h)) : Fin (2 ^ h) :=
  (finPowEquiv 2 (by decide) h).symm fun i =>
    bitXor (finPowEquiv 2 (by decide) h u i) (finPowEquiv 2 (by decide) h x i)

private lemma vecXor_cancel (h : ℕ) (u x : Fin (2 ^ h)) :
    vecXor h (vecXor h u x) x = u := by
  apply (finPowEquiv 2 (by decide) h).injective
  funext i
  simp [vecXor, bitXor_cancel]

private lemma vecXor_left_cancel (h : ℕ) (u x : Fin (2 ^ h)) :
    vecXor h u (vecXor h u x) = x := by
  apply (finPowEquiv 2 (by decide) h).injective
  funext i
  simp [vecXor, bitXor_left_cancel]

private lemma vecXor_right_injective (h : ℕ) (u : Fin (2 ^ h)) :
    Function.Injective (vecXor h u) := by
  intro x₁ x₂ hx
  have h1 := congrArg (vecXor h u) hx
  rwa [vecXor_left_cancel, vecXor_left_cancel] at h1

def toySrcEquiv (h : ℕ) :
    Fin 2 × (Fin 2 × Fin (2 ^ h)) ≃ Fin (2 * (2 * 2 ^ h)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def toyDestEquiv (h : ℕ) :
    Fin 2 × (Fin (2 ^ h) × Fin (2 ^ h)) ≃ Fin (2 * (2 ^ h * 2 ^ h)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def toyDestOut (h : ℕ)
    (x : Fin (2 * (2 * 2 ^ h)))
    (u : Fin (2 ^ h * 2 ^ h))
    (r : Fin (2 ^ h * 2 ^ h)) : Fin (2 * (2 ^ h * 2 ^ h)) :=
  let src := (toySrcEquiv h).symm x
  let s := src.1
  let rBit := src.2.1
  let msgU := src.2.2
  let T := finProdFinEquiv.symm u
  let X := finProdFinEquiv.symm r
  toyDestEquiv h
    (s, if rBit = 0 then T.1 else T.2, vecXor h msgU (if s = 0 then X.1 else X.2))

/-- Section 10 strictly causal toy relay channel with `h`-bit masks:
source sends `(s, r, u)`, relay observes uniform `(X_0, X_1)` and sends `(T_0, T_1)`,
destination receives `(s, T_r, u ⊕ X_s)`. -/
def toyRelayChannel (h : ℕ) : RationalRelayChannel where
  a := 2 * (2 * 2 ^ h)
  b := 2 ^ h * 2 ^ h
  c := 2 ^ h * 2 ^ h
  d := 2 * (2 ^ h * 2 ^ h)
  a_pos := by positivity
  b_pos := by positivity
  c_pos := by positivity
  d_pos := by positivity
  W x u r y := if y = toyDestOut h x u r then (1 : ℚ) / ((2 ^ h * 2 ^ h : ℕ) : ℚ) else 0
  W_nonneg x u r y := by
    split_ifs
    · positivity
    · exact le_rfl
  W_sum_one x u := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((2 ^ h * 2 ^ h : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hpos]

private lemma toyRelayChannel_blockProb_eq (h n M : ℕ)
    (C : RelayCode (toyRelayChannel h) n M) (m : Fin M)
    (r : Fin n → Fin (toyRelayChannel h).c) (y : Fin n → Fin (toyRelayChannel h).d) :
    C.blockProb m r y =
      if ∀ t : Fin n, y t = toyDestOut h (C.enc m t) (C.relayInput r t) (r t) then
        ((1 : ℝ) / ((2 ^ h * 2 ^ h : ℕ) : ℝ)) ^ n
      else 0 := by
  unfold RelayCode.blockProb
  split_ifs with hall
  · calc ∏ t : Fin n, ((toyRelayChannel h).W (C.enc m t) (C.relayInput r t) (r t) (y t) : ℝ)
        = ∏ _t : Fin n, ((1 : ℝ) / ((2 ^ h * 2 ^ h : ℕ) : ℝ)) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          dsimp [toyRelayChannel]
          split_ifs with h'
          · push_cast; rfl
          · exact absurd (hall t) h'
      _ = ((1 : ℝ) / ((2 ^ h * 2 ^ h : ℕ) : ℝ)) ^ n := by simp
  · push Not at hall
    obtain ⟨t0, ht0⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
    dsimp [toyRelayChannel]
    split_ifs with h'
    · exact absurd h' ht0
    · norm_num

/-- Counting upper bound for `toyRelayChannel h`: every strictly causal code satisfies
`M * (1 - avgError) ≤ (2 ^ (1 + h)) ^ n`. -/
theorem toyRelayChannel_card_bound (h n M : ℕ)
    (C : RelayCode (toyRelayChannel h) n M) (hM : 0 < M) :
    (M : ℝ) * (1 - C.avgError) ≤ ((2 ^ (1 + h) : ℕ) : ℝ) ^ n := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [C.one_sub_avgError hM, mul_div_cancel₀ _ hM0]
  have hsum_eq :
      (∑ m : Fin M, ∑ r : Fin n → Fin (toyRelayChannel h).c,
        ∑ y : Fin n → Fin (toyRelayChannel h).d,
        if C.dec y = m then C.blockProb m r y else 0) =
      ∑ y : Fin n → Fin (toyRelayChannel h).d,
        ∑ r : Fin n → Fin (toyRelayChannel h).c, C.blockProb (C.dec y) r y := by
    calc ∑ m, ∑ r, ∑ y, (if C.dec y = m then C.blockProb m r y else 0)
        = ∑ m, ∑ y, ∑ r, (if C.dec y = m then C.blockProb m r y else 0) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ y, ∑ m, ∑ r, (if C.dec y = m then C.blockProb m r y else 0) := Finset.sum_comm
      _ = ∑ y, ∑ r, ∑ m, (if C.dec y = m then C.blockProb m r y else 0) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ r, C.blockProb (C.dec y) r y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
          simp
  rw [hsum_eq]
  have hrow : ∀ (m : Fin M) (y : Fin n → Fin (toyRelayChannel h).d),
      ∑ r : Fin n → Fin (toyRelayChannel h).c, C.blockProb m r y ≤
        ((1 : ℝ) / ((2 ^ h : ℕ) : ℝ)) ^ n := by
    intro m y
    simp_rw [toyRelayChannel_blockProb_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set S := Finset.univ.filter
      (fun r : Fin n → Fin (toyRelayChannel h).c =>
        ∀ t : Fin n, y t = toyDestOut h (C.enc m t) (C.relayInput r t) (r t))
    let other : (Fin n → Fin (toyRelayChannel h).c) → (Fin n → Fin (2 ^ h)) := fun r t =>
      let s := ((toySrcEquiv h).symm (C.enc m t)).1
      let X := finProdFinEquiv.symm (r t)
      if s = 0 then X.2 else X.1
    have hinj : Set.InjOn other (S : Set (Fin n → Fin (toyRelayChannel h).c)) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : ∀ t, y t = toyDestOut h (C.enc m t) (C.relayInput r₁ t) (r₁ t) :=
        (Finset.mem_filter.mp hr₁).2
      have h2 : ∀ t, y t = toyDestOut h (C.enc m t) (C.relayInput r₂ t) (r₂ t) :=
        (Finset.mem_filter.mp hr₂).2
      funext t
      have hyt := (h1 t).symm.trans (h2 t)
      have hpair := (toyDestEquiv h).injective hyt
      have hmask_xor :
          vecXor h ((toySrcEquiv h).symm (C.enc m t)).2.2
            (if ((toySrcEquiv h).symm (C.enc m t)).1 = 0
              then (finProdFinEquiv.symm (r₁ t)).1
              else (finProdFinEquiv.symm (r₁ t)).2) =
          vecXor h ((toySrcEquiv h).symm (C.enc m t)).2.2
            (if ((toySrcEquiv h).symm (C.enc m t)).1 = 0
              then (finProdFinEquiv.symm (r₂ t)).1
              else (finProdFinEquiv.symm (r₂ t)).2) :=
        congrArg (fun p => p.2.2) hpair
      have hmask := vecXor_right_injective h _ hmask_xor
      have hoth : other r₁ t = other r₂ t := congrFun heq t
      dsimp only [other] at hoth
      apply finProdFinEquiv.symm.injective
      by_cases hs : ((toySrcEquiv h).symm (C.enc m t)).1 = 0
      · simp only [hs, ↓reduceIte] at hmask hoth
        exact Prod.ext hmask hoth
      · simp only [hs, ↓reduceIte] at hmask hoth
        exact Prod.ext hoth hmask
    have hcard_nat : S.card ≤ (2 ^ h) ^ n := by
      calc S.card
          = (S.image other).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = (2 ^ h) ^ n := by simp [Fintype.card_pi]
    have hcard_real : (S.card : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) ^ n := by exact_mod_cast hcard_nat
    have h2pos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := by positivity
    calc (S.card : ℝ) * ((1 : ℝ) / ((2 ^ h * 2 ^ h : ℕ) : ℝ)) ^ n
        ≤ ((2 ^ h : ℕ) : ℝ) ^ n * ((1 : ℝ) / ((2 ^ h * 2 ^ h : ℕ) : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = ((1 : ℝ) / ((2 ^ h : ℕ) : ℝ)) ^ n := by
          rw [← mul_pow]
          congr 1
          push_cast
          field_simp [h2pos.ne']
  calc ∑ y : Fin n → Fin (toyRelayChannel h).d,
          ∑ r : Fin n → Fin (toyRelayChannel h).c, C.blockProb (C.dec y) r y
      ≤ ∑ _y : Fin n → Fin (toyRelayChannel h).d, ((1 : ℝ) / ((2 ^ h : ℕ) : ℝ)) ^ n :=
        Finset.sum_le_sum fun y _ => hrow (C.dec y) y
    _ = ((2 * (2 ^ h * 2 ^ h) : ℕ) : ℝ) ^ n * ((1 : ℝ) / ((2 ^ h : ℕ) : ℝ)) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        simp [toyRelayChannel]
    _ = ((2 ^ (1 + h) : ℕ) : ℝ) ^ n := by
        rw [← mul_pow]
        congr 1
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
        push_cast
        rw [pow_add, pow_one]
        field_simp [h2pos.ne']

/-- Upper bound `RelayCapacity (toyRelayChannel h) ≤ 1 + h`. -/
theorem toyRelayChannel_capacity_le (h : ℕ) :
    RelayCapacity (toyRelayChannel h) ≤ 1 + (h : ℝ) := by
  refine csSup_le (relayCapacity_nonempty _) fun R hR => ?_
  by_contra hgt
  push Not at hgt
  set δ := min ((R - (1 + (h : ℝ))) / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_gap : 3 * δ ≤ R - (1 + (h : ℝ)) := by
    have := min_le_left ((R - (1 + (h : ℝ))) / 3) (1 / 2)
    linarith
  obtain ⟨N, hN⟩ := hR.2 δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  let n := max (max N 1) K
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) (le_max_left _ _))
  have hnK : K ≤ n := le_max_right _ _
  obtain ⟨M, C, hM, hrate, herr⟩ := hN n hnN hn_pos
  have hcard := toyRelayChannel_card_bound h n M C hM
  have hMle : (M : ℝ) ≤ 2 * ((2 ^ (1 + h) : ℕ) : ℝ) ^ n := by nlinarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog : Real.logb 2 (M : ℝ) ≤ 1 + (n : ℝ) * (1 + (h : ℝ)) := by
    calc Real.logb 2 (M : ℝ)
        ≤ Real.logb 2 (2 * ((2 ^ (1 + h) : ℕ) : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hMpos hMle
      _ = Real.logb 2 2 + Real.logb 2 (((2 ^ (1 + h) : ℕ) : ℝ) ^ n) :=
          Real.logb_mul (by norm_num) (by positivity)
      _ = 1 + (n : ℝ) * (1 + (h : ℝ)) := by
          rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow]
          push_cast
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          push_cast
          ring
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrate_ub : Real.logb 2 (M : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) + (1 + (h : ℝ)) := by
    rw [div_le_iff₀ hnr]
    have : (1 / (n : ℝ) + (1 + (h : ℝ))) * (n : ℝ) = 1 + (n : ℝ) * (1 + (h : ℝ)) := by
      field_simp [hnr.ne']
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    have hK_le : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnK
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hK hK_le
    rw [div_lt_iff₀ hδ] at h1
    rw [div_le_iff₀ hnr]
    linarith
  linarith

/-- Explicit strictly causal delay-1 zero-error code of blocklength `n ≥ 1` on
`toyRelayChannel h`, achieving rate `1 + h - h / n`. -/
theorem toyRelayChannel_zeroError_code (h n : ℕ) (hn : 0 < n) :
    ∃ (M : ℕ) (C : RelayCode (toyRelayChannel h) n M),
      0 < M ∧ C.ZeroError ∧
      Real.logb 2 (M : ℝ) / (n : ℝ) = 1 + (h : ℝ) - (h : ℝ) / (n : ℝ) := by
  let M := 2 ^ n * (2 ^ h) ^ (n - 1)
  have hM_pos : 0 < M := by positivity
  let msgEquiv : (Fin n → Fin 2) × (Fin (n - 1) → Fin (2 ^ h)) ≃ Fin M :=
    ((finPowEquiv 2 (by decide) n).symm.prodCongr
      (finPowEquiv (2 ^ h) (by positivity) (n - 1)).symm).trans finProdFinEquiv
  let C : RelayCode (toyRelayChannel h) n M :=
    { enc := fun m t =>
        let msg := msgEquiv.symm m
        let s := msg.1 t
        let rBit := if ht : 0 < t.val then msg.1 ⟨t.val - 1, by omega⟩ else 0
        let msgU := if ht : t.val < n - 1 then msg.2 ⟨t.val, ht⟩ else ⟨0, by positivity⟩
        toySrcEquiv h (s, rBit, msgU)
      relay := fun t past =>
        if ht : 0 < t.val then past ⟨t.val - 1, by omega⟩ else ⟨0, (toyRelayChannel h).b_pos⟩
      dec := fun y =>
        let sOut : Fin n → Fin 2 := fun t => ((toyDestEquiv h).symm (y t)).1
        let uOut : Fin (n - 1) → Fin (2 ^ h) := fun t =>
          let t0 : Fin n := ⟨t.val, by omega⟩
          let t1 : Fin n := ⟨t.val + 1, by omega⟩
          vecXor h ((toyDestEquiv h).symm (y t0)).2.2 ((toyDestEquiv h).symm (y t1)).2.1
        msgEquiv (sOut, uOut) }
  have hZE : C.ZeroError := by
    intro m r y hpos
    rw [toyRelayChannel_blockProb_eq] at hpos
    have hall : ∀ t : Fin n, y t = toyDestOut h (C.enc m t) (C.relayInput r t) (r t) := by
      by_contra hnot
      simp [hnot] at hpos
    change msgEquiv _ = m
    rw [← msgEquiv.apply_symm_apply m]
    congr 1
    refine Prod.ext ?_ ?_
    · funext t
      change ((toyDestEquiv h).symm (y t)).1 = (msgEquiv.symm m).1 t
      rw [hall t]
      simp [toyDestOut, C]
    · funext t
      let t0 : Fin n := ⟨t.val, by omega⟩
      let t1 : Fin n := ⟨t.val + 1, by omega⟩
      have ht0_lt : t0.val < n - 1 := t.isLt
      have ht1_pos : 0 < t1.val := by dsimp [t1]; omega
      have hrel : C.relayInput r t1 = r t0 := by
        dsimp [RelayCode.relayInput, C]
        rfl
      have ht1_sub : (⟨t1.val - 1, by omega⟩ : Fin n) = t0 := by
        ext
        dsimp [t0, t1]
      have ht0_eq : (⟨t0.val, ht0_lt⟩ : Fin (n - 1)) = t := rfl
      have hy0 : ((toyDestEquiv h).symm (y t0)).2.2 =
          vecXor h ((msgEquiv.symm m).2 t)
            (if (msgEquiv.symm m).1 t0 = 0
              then (finProdFinEquiv.symm (r t0)).1
              else (finProdFinEquiv.symm (r t0)).2) := by
        rw [hall t0]
        simp only [toyDestOut, Equiv.symm_apply_apply, C, ht0_lt, ↓reduceDIte, ht0_eq]
      have hy1 : ((toyDestEquiv h).symm (y t1)).2.1 =
          if (msgEquiv.symm m).1 t0 = 0
            then (finProdFinEquiv.symm (r t0)).1
            else (finProdFinEquiv.symm (r t0)).2 := by
        rw [hall t1, hrel]
        simp only [toyDestOut, Equiv.symm_apply_apply, C, ht1_pos, ↓reduceDIte, ht1_sub]
      change vecXor h ((toyDestEquiv h).symm (y t0)).2.2 ((toyDestEquiv h).symm (y t1)).2.1 = _
      rw [hy0, hy1, vecXor_cancel]
  refine ⟨M, C, hM_pos, hZE, ?_⟩
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hn
  have hlog : Real.logb 2 (M : ℝ) = (n : ℝ) + ((n : ℝ) - 1) * (h : ℝ) := by
    dsimp only [M]
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, mul_one, hsub]
  rw [hlog]
  field_simp [hnr.ne']
  ring

/-- Lower bound `1 + h ≤ RelayZeroErrorCapacity (toyRelayChannel h)`. -/
theorem toyRelayChannel_zeroErrorCapacity_ge (h : ℕ) :
    1 + (h : ℝ) ≤ RelayZeroErrorCapacity (toyRelayChannel h) := by
  by_contra hlt
  push Not at hlt
  set δ := (1 + (h : ℝ)) - RelayZeroErrorCapacity (toyRelayChannel h)
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((h : ℝ) / δ)
  let n := max 1 n0
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_left 1 n0)
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨M, C, hM, hZE, hrate⟩ := toyRelayChannel_zeroError_code h n hn_pos
  have hmem : 1 + (h : ℝ) - (h : ℝ) / (n : ℝ) ≤ RelayZeroErrorCapacity (toyRelayChannel h) :=
    le_csSup (relayZeroError_bddAbove _) ⟨n, M, C, hn_pos, hM, hZE, hrate.symm⟩
  have hsmall : (h : ℝ) / (n : ℝ) < δ := by
    have hn_gt : (h : ℝ) / δ < (n : ℝ) :=
      lt_of_lt_of_le hn0 (by exact_mod_cast le_max_right 1 n0)
    rw [div_lt_iff₀ hδ] at hn_gt
    rw [div_lt_iff₀ hnr]
    linarith
  linarith

/-- Exact zero-error capacity of Section 10's toy strictly causal relay channel: `C_0 = 1 + h`. -/
theorem toyRelayChannel_zeroErrorCapacity (h : ℕ) :
    RelayZeroErrorCapacity (toyRelayChannel h) = 1 + (h : ℝ) :=
  le_antisymm
    (le_trans (relayZeroErrorCapacity_le_relayCapacity _) (toyRelayChannel_capacity_le h))
    (toyRelayChannel_zeroErrorCapacity_ge h)

/-- Exact ordinary capacity of Section 10's toy strictly causal relay channel: `C = 1 + h`. -/
theorem toyRelayChannel_capacity (h : ℕ) :
    RelayCapacity (toyRelayChannel h) = 1 + (h : ℝ) :=
  le_antisymm
    (toyRelayChannel_capacity_le h)
    (le_trans (toyRelayChannel_zeroErrorCapacity_ge h) (relayZeroErrorCapacity_le_relayCapacity _))

/-- Section 10 concrete benchmark (`h = 2`): `C_0 = C = 3` bits/use. -/
theorem toyRelayChannel_two_capacities :
    RelayZeroErrorCapacity (toyRelayChannel 2) = 3 ∧
    RelayCapacity (toyRelayChannel 2) = 3 := by
  rw [toyRelayChannel_zeroErrorCapacity, toyRelayChannel_capacity]
  norm_num

/-- Binary entropy in bits: `h_2(p) = -(p log p + (1 - p) log (1 - p)) / log 2`. -/
noncomputable def toyBinEnt (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Section 10 analytic maximum: `h_2(p) + 1 + p ≤ log_2 6` for all `p ∈ [0, 1]`,
achieved with equality at `p = 2 / 3`. -/
theorem toyBinEnt_add_one_add_le_logb_six {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyBinEnt p + 1 + p ≤ Real.logb 2 6 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : p = 0
  · subst h0
    simp only [toyBinEnt, zero_mul, sub_zero, Real.log_one, mul_zero, add_zero, neg_zero, zero_div,
      zero_add]
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : p = 1
  · subst h1
    simp only [toyBinEnt, Real.log_one, mul_zero, sub_self, zero_mul, add_zero, neg_zero, zero_div]
    have h2 : (2 : ℝ) = Real.logb 2 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (4 : ℝ) ≤ 6)]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hb1 : Real.log (2 / (3 * p)) ≤ 2 / (3 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hb2 : Real.log (1 / (3 * (1 - p))) ≤ 1 / (3 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : p * Real.log (2 / (3 * p)) ≤ 2 / 3 - p := by
    have := mul_le_mul_of_nonneg_left hb1 hp_pos.le
    have heq : p * (2 / (3 * p) - 1) = 2 / 3 - p := by field_simp [hp_pos.ne']
    linarith
  have hm2 : (1 - p) * Real.log (1 / (3 * (1 - p))) ≤ 1 / 3 - (1 - p) := by
    have := mul_le_mul_of_nonneg_left hb2 h1p_pos.le
    have heq : (1 - p) * (1 / (3 * (1 - p)) - 1) = 1 / 3 - (1 - p) := by
      field_simp [h1p_pos.ne']
    linarith
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_lhs1 : Real.log (2 / (3 * p)) = Real.log 2 - (Real.log 3 + Real.log p) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hp_pos.ne']
  have hlog_lhs2 : Real.log (1 / (3 * (1 - p))) = -(Real.log 3 + Real.log (1 - p)) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) h1p_pos.ne']
  have hnum : -(p * Real.log p + (1 - p) * Real.log (1 - p)) + (1 + p) * Real.log 2 ≤ Real.log 6 := by
    rw [hlog_lhs1] at hm1
    rw [hlog_lhs2] at hm2
    rw [hlog6]
    linarith
  rw [toyBinEnt, Real.logb]
  have hcomb : -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 + 1 + p =
      (-(p * Real.log p + (1 - p) * Real.log (1 - p)) + (1 + p) * Real.log 2) / Real.log 2 := by
    field_simp [hlog2.ne']
    ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right hnum hlog2.le

/-- Tightness of the Section 10 single-letter bound at `p = 2 / 3`. -/
theorem toyBinEnt_add_one_add_eq_logb_six :
    toyBinEnt (2 / 3) + 1 + (2 / 3) = Real.logb 2 6 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  rw [toyBinEnt, h1, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, Real.logb, hlog6]
  field_simp [hlog2.ne']
  ring

/-- Strict numerical separation `log_2 6 < 3`. -/
theorem logb_six_lt_three : Real.logb 2 6 < 3 := by
  have h3 : (3 : ℝ) = Real.logb 2 8 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h3]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Arithmetic verification of Section 10's single-letter uncoordinated compress-forward
upper-bound expression against the operational capacity of `toyRelayChannel 2`: for any
switch marginal `(p₀, p₁)` with `p = max p₀ p₁`, any scalar `d ≤ 1`, and any `i₀, i₁ ≥ 0`
obeying `i₀ + i₁ ≤ 2 - d`, the algebraic bound `h_2(p) + d + p₀ i₀ + p₁ i₁` is at most
`log_2 6 < 3 = C_0 = C`. (This verifies the real-analytic bound and compares it with the
formally proved `C_0 = C = 3`; it does not define a single-letter compress-forward region
in Lean.) -/
theorem toyRelayChannel_two_compressForward_lt_zeroErrorCapacity
    {p₀ p₁ d i₀ i₁ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1)
    (hd1 : d ≤ 1) (hi₀ : 0 ≤ i₀) (hi₁ : 0 ≤ i₁) (hmut : i₀ + i₁ ≤ 2 - d) :
    toyBinEnt (max p₀ p₁) + d + (p₀ * i₀ + p₁ * i₁) ≤ Real.logb 2 6 ∧
    Real.logb 2 6 < RelayZeroErrorCapacity (toyRelayChannel 2) ∧
    Real.logb 2 6 < RelayCapacity (toyRelayChannel 2) := by
  set p := max p₀ p₁
  have hp0 : 0 ≤ p := le_trans hp₀ (le_max_left p₀ p₁)
  have hp1 : p ≤ 1 := max_le (by linarith) (by linarith)
  have hbranch : p₀ * i₀ + p₁ * i₁ ≤ p * (2 - d) := by
    have h1 : p₀ * i₀ ≤ p * i₀ := mul_le_mul_of_nonneg_right (le_max_left p₀ p₁) hi₀
    have h2 : p₁ * i₁ ≤ p * i₁ := mul_le_mul_of_nonneg_right (le_max_right p₀ p₁) hi₁
    have h3 : p * (i₀ + i₁) ≤ p * (2 - d) := mul_le_mul_of_nonneg_left hmut hp0
    linarith
  have hd_elim : d + p * (2 - d) ≤ 1 + p := by
    have : (1 - p) * d ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left hd1 (by linarith)
    linarith
  have hcf : toyBinEnt p + d + (p₀ * i₀ + p₁ * i₁) ≤ Real.logb 2 6 := by
    have hmax := toyBinEnt_add_one_add_le_logb_six hp0 hp1
    linarith
  obtain ⟨hC0, hC⟩ := toyRelayChannel_two_capacities
  exact ⟨hcf, hC0 ▸ logb_six_lt_three, hC ▸ logb_six_lt_three⟩

end ToyRelayChannel

/-! ## Section 7: Max-Alphabet Families, Raw-Table `ℚ`-Programs & Unconditional Assembly

We discharge `RelayPointwiseFAGap` unconditionally via `Relay.Channel`
(`Relay/ChannelAndConverse.lean`), assembling all headline uncomputability,
alphabet-family, approximation-scheme, threshold-undecidability, `Σ⁰₁`-completeness,
and blocklength-horizon theorems without extra hypotheses or axioms. -/

private lemma primrec₂_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun p => by
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · have h' : p.2 ≤ p.1 := Nat.le_of_not_le h
        simp [h, max_eq_left h']

private lemma primrec_max4 :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ => max (max t.1 t.2.1) (max t.2.2.1 t.2.2.2)) :=
  primrec₂_nat_max.comp
    (primrec₂_nat_max.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (primrec₂_nat_max.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-- No computable generator indexed by the single maximum alphabet size
`max (max W.a W.b) (max W.c W.d)` produces capacity-approximation programs. -/
def NoComputableRelayMaxAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ → Nat.Partrec.Code,
      Computable gen ∧ ∀ W : RationalRelayChannel,
        ∃ q : RatRep,
          Encodable.encode q ∈
            (gen (max (max W.a W.b) (max W.c W.d))).eval (Encodable.encode W) ∧
          |q.toReal - RelayCapacity W| ≤ ε

/-- No computable generator indexed by `max (max W.a W.b) (max W.c W.d)` produces
zero-error capacity-approximation programs. -/
def NoComputableRelayZeroErrorMaxAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ → Nat.Partrec.Code,
      Computable gen ∧ ∀ W : RationalRelayChannel,
        ∃ q : RatRep,
          Encodable.encode q ∈
            (gen (max (max W.a W.b) (max W.c W.d))).eval (Encodable.encode W) ∧
          |q.toReal - RelayZeroErrorCapacity W| ≤ ε

theorem no_computable_relay_max_alphabet_family_of_alphabet_family
    (h : NoComputableRelayAlphabetFamily) : NoComputableRelayMaxAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  exact h ε hε ⟨fun t => gen (max (max t.1 t.2.1) (max t.2.2.1 t.2.2.2)),
    hgen.comp primrec_max4.to_comp, hspec⟩

theorem no_computable_relay_zero_error_max_alphabet_family_of_alphabet_family
    (h : NoComputableRelayZeroErrorAlphabetFamily) :
    NoComputableRelayZeroErrorMaxAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  exact h ε hε ⟨fun t => gen (max (max t.1 t.2.1) (max t.2.2.1 t.2.2.2)),
    hgen.comp primrec_max4.to_comp, hspec⟩

/-- Raw printed-table (`W.toRaw`) / ordinary `ℚ`-output formulation of ordinary capacity
uncomputability. -/
theorem relay_capacity_uncomputable_rat_program_of_uncomputable
    (h : RelayCapacityUncomputable) :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalRelayChannel, ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
        |(q : ℝ) - RelayCapacity W| ≤ ε :=
  fun ε hε hex => h ε hε ((exists_approximation_iff_rat_program RelayCapacity ε).mpr hex)

/-- Raw printed-table (`W.toRaw`) / ordinary `ℚ`-output formulation of zero-error capacity
uncomputability. -/
theorem relay_zero_error_uncomputable_rat_program_of_uncomputable
    (h : RelayZeroErrorUncomputable) :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalRelayChannel, ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
        |(q : ℝ) - RelayZeroErrorCapacity W| ≤ ε :=
  fun ε hε hex =>
    h ε hε ((exists_approximation_iff_rat_program RelayZeroErrorCapacity ε).mpr hex)

/-- **Unconditional Pointwise FA-to-Relay Gap** (`Relay.ChannelAndConverse`):
maps every well-formed `SubgroupTestData` to a rational strictly causal relay channel
with YES zero-error attainment `≥ benchB T` and NO ordinary capacity `≤ benchB T - epsNum T / epsDen T`. -/
theorem relayPointwiseFAGap : RelayPointwiseFAGap :=
  ⟨Relay.Channel.relayChannelOfFA, Relay.Channel.benchB,
    Relay.Channel.epsNum, Relay.Channel.epsDen,
    Relay.Channel.computable_relayChannelOfFA, Relay.Channel.computable_benchB,
    Relay.Channel.computable_epsNum, Relay.Channel.computable_epsDen,
    fun T hwf =>
      ⟨Relay.Channel.epsNum_pos T, Relay.Channel.epsDen_pos T,
        Relay.Channel.yes_zero_error_capacity,
        Relay.Channel.no_capacity_le hwf⟩⟩

/-- **Unconditional Effective Halting Gap**: computable map from `Nat.Partrec.Code` to
rational strictly causal relay channels with YES/NO rational capacity separation. -/
theorem relayEffectiveGap : RelayEffectiveGap :=
  relayEffectiveGap_of_pointwiseFAGap relayPointwiseFAGap

/-- **Unconditional Amplified Halting Gap (Section 9)**: computable `t`-parallel family
achieving an arbitrarily large integer separation `k ≥ 1` simultaneously for both
ordinary capacity `RelayCapacity` and zero-error capacity `RelayZeroErrorCapacity`. -/
theorem relayAmplifiedGap :
    ∃ (chanAmp : Nat.Partrec.Code → ℕ → RationalRelayChannel)
      (benchAmp : Nat.Partrec.Code → ℕ → ℕ),
      Computable₂ chanAmp ∧ Computable₂ benchAmp ∧
      ∀ (c : Nat.Partrec.Code) (k : ℕ), 0 < k →
        (HaltsOnEmptyInput c →
          (benchAmp c k : ℝ) ≤ RelayZeroErrorCapacity (chanAmp c k) ∧
          (benchAmp c k : ℝ) ≤ RelayCapacity (chanAmp c k)) ∧
        (¬ HaltsOnEmptyInput c →
          RelayCapacity (chanAmp c k) ≤ (benchAmp c k : ℝ) - (k : ℝ) ∧
          RelayZeroErrorCapacity (chanAmp c k) ≤ (benchAmp c k : ℝ) - (k : ℝ)) :=
  relayAmplifiedGap_of_effectiveGap relayEffectiveGap

/-- **Main Theorem 1 (Unconditional)**: Ordinary average-error capacity of finite rational
strictly causal discrete memoryless relay channels is uncomputable to within any fixed
additive error `ε > 0`. -/
theorem relay_capacity_uncomputable : RelayCapacityUncomputable :=
  relay_capacity_uncomputable_of_effectiveGap relayEffectiveGap

/-- **Main Theorem 2 (Unconditional)**: Zero-error capacity of finite rational strictly
causal discrete memoryless relay channels is uncomputable to within any fixed additive
error `ε > 0`. -/
theorem relay_zero_error_uncomputable : RelayZeroErrorUncomputable :=
  relay_zero_error_uncomputable_of_effectiveGap relayEffectiveGap

/-- **Main Theorem 3 (Unconditional)**: No computable generator produces capacity
approximation programs indexed by the four alphabet sizes `(a, b, c, d)`. -/
theorem no_computable_relay_alphabet_family : NoComputableRelayAlphabetFamily :=
  no_computable_relay_alphabet_family_of_effectiveGap relayEffectiveGap

/-- Unconditional non-existence of a computable alphabet-indexed zero-error capacity family. -/
theorem no_computable_relay_zero_error_alphabet_family :
    NoComputableRelayZeroErrorAlphabetFamily :=
  no_computable_relay_zero_error_alphabet_family_of_effectiveGap relayEffectiveGap

/-- Unconditional non-existence of a computable max-alphabet-indexed capacity family. -/
theorem no_computable_relay_max_alphabet_family : NoComputableRelayMaxAlphabetFamily :=
  no_computable_relay_max_alphabet_family_of_alphabet_family no_computable_relay_alphabet_family

/-- Unconditional non-existence of a computable max-alphabet-indexed zero-error capacity family. -/
theorem no_computable_relay_zero_error_max_alphabet_family :
    NoComputableRelayZeroErrorMaxAlphabetFamily :=
  no_computable_relay_zero_error_max_alphabet_family_of_alphabet_family
    no_computable_relay_zero_error_alphabet_family

/-- Unconditional raw-table (`W.toRaw`) / ordinary `ℚ`-output capacity uncomputability. -/
theorem relay_capacity_uncomputable_rat_program :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalRelayChannel, ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
        |(q : ℝ) - RelayCapacity W| ≤ ε :=
  relay_capacity_uncomputable_rat_program_of_uncomputable relay_capacity_uncomputable

/-- Unconditional raw-table (`W.toRaw`) / ordinary `ℚ`-output zero-error capacity uncomputability. -/
theorem relay_zero_error_uncomputable_rat_program :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalRelayChannel, ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
        |(q : ℝ) - RelayZeroErrorCapacity W| ≤ ε :=
  relay_zero_error_uncomputable_rat_program_of_uncomputable relay_zero_error_uncomputable

/-- Unconditional non-existence of a computable precision-indexed capacity approximation scheme. -/
theorem no_relay_capacity_approx_scheme : NoRelayCapacityApproximationScheme :=
  no_relay_capacity_approx_scheme_of_effectiveGap relayEffectiveGap

/-- Unconditional non-existence of a computable zero-error capacity approximation scheme. -/
theorem no_relay_zero_error_approx_scheme : NoRelayZeroErrorApproximationScheme :=
  no_relay_zero_error_approx_scheme_of_effectiveGap relayEffectiveGap

/-- Unconditional rational strict-threshold undecidability for ordinary relay capacity. -/
theorem relay_strict_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayCapacity W → dec W τ = true) ∧
        (RelayCapacity W < τ.toReal → dec W τ = false) :=
  relay_strict_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional rational strict-threshold undecidability for zero-error relay capacity. -/
theorem relay_zero_error_strict_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        (τ.toReal < RelayZeroErrorCapacity W → dec W τ = true) ∧
        (RelayZeroErrorCapacity W < τ.toReal → dec W τ = false) :=
  relay_zero_error_strict_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional undecidability of `τ < RelayCapacity W`. -/
theorem relay_gt_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal < RelayCapacity W :=
  relay_gt_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional undecidability of `τ ≤ RelayCapacity W`. -/
theorem relay_ge_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal ≤ RelayCapacity W :=
  relay_ge_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional undecidability of `τ < RelayZeroErrorCapacity W`. -/
theorem relay_zero_error_gt_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal < RelayZeroErrorCapacity W :=
  relay_zero_error_gt_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional undecidability of `τ ≤ RelayZeroErrorCapacity W`. -/
theorem relay_zero_error_ge_threshold_undecidable :
    ¬ ∃ dec : RationalRelayChannel → RatRep → Bool,
      Computable₂ dec ∧
      ∀ (W : RationalRelayChannel) (τ : RatRep),
        dec W τ = true ↔ τ.toReal ≤ RelayZeroErrorCapacity W :=
  relay_zero_error_ge_threshold_undecidable_of_effectiveGap relayEffectiveGap

/-- Unconditional `¬ ComputablePred` for `{(W, τ) : τ < C(W)}`. -/
theorem relay_gt_threshold_not_computablePred :
    ¬ ComputablePred (fun p : RationalRelayChannel × RatRep => p.2.toReal < RelayCapacity p.1) :=
  relay_gt_threshold_not_computablePred_of_effectiveGap relayEffectiveGap

/-- Unconditional `¬ ComputablePred` for `{(W, τ) : τ ≤ C(W)}`. -/
theorem relay_ge_threshold_not_computablePred :
    ¬ ComputablePred (fun p : RationalRelayChannel × RatRep => p.2.toReal ≤ RelayCapacity p.1) :=
  relay_ge_threshold_not_computablePred_of_effectiveGap relayEffectiveGap

/-- Unconditional `¬ ComputablePred` for `{(W, τ) : τ < C_0(W)}`. -/
theorem relay_zero_error_gt_threshold_not_computablePred :
    ¬ ComputablePred
      (fun p : RationalRelayChannel × RatRep => p.2.toReal < RelayZeroErrorCapacity p.1) :=
  relay_zero_error_gt_threshold_not_computablePred_of_effectiveGap relayEffectiveGap

/-- Unconditional `¬ ComputablePred` for `{(W, τ) : τ ≤ C_0(W)}`. -/
theorem relay_zero_error_ge_threshold_not_computablePred :
    ¬ ComputablePred
      (fun p : RationalRelayChannel × RatRep => p.2.toReal ≤ RelayZeroErrorCapacity p.1) :=
  relay_zero_error_ge_threshold_not_computablePred_of_effectiveGap relayEffectiveGap

/-- **Unconditional `Σ⁰₁`-Hardness (and `Σ⁰₁`-Completeness with `relayZeroErrorCapacity_gt_re`)**:
computable many-one reduction from `HaltsOnEmptyInput` to `{(W, τ) : τ < C_0(W)}`. -/
theorem haltsOnEmptyInput_manyOne_relayZeroError_gt :
    ∃ f : Nat.Partrec.Code → RationalRelayChannel × RatRep,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        HaltsOnEmptyInput c ↔ (f c).2.toReal < RelayZeroErrorCapacity (f c).1 :=
  haltsOnEmptyInput_manyOne_relayZeroError_gt_of_effectiveGap relayEffectiveGap

/-- Unconditional computable many-one reduction from `HaltsOnEmptyInput` to `{(W, τ) : τ < C(W)}`. -/
theorem haltsOnEmptyInput_manyOne_relayCapacity_gt :
    ∃ f : Nat.Partrec.Code → RationalRelayChannel × RatRep,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        HaltsOnEmptyInput c ↔ (f c).2.toReal < RelayCapacity (f c).1 :=
  haltsOnEmptyInput_manyOne_relayCapacity_gt_of_effectiveGap relayEffectiveGap

/-- Unconditional non-upper-semicomputability of zero-error capacity (`¬ REPred (C_0 ≤ τ)`). -/
theorem relayZeroErrorCapacity_le_not_re :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 ≤ p.2.toReal) :=
  relayZeroErrorCapacity_le_not_re_of_effectiveGap relayEffectiveGap

/-- Unconditional non-`REPred` for strict zero-error upper cuts `{(W, τ) : C_0(W) < τ}`. -/
theorem relayZeroErrorCapacity_lt_not_re :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 < p.2.toReal) :=
  relayZeroErrorCapacity_lt_not_re_of_effectiveGap relayEffectiveGap

/-- Unconditional non-upper-semicomputability of ordinary capacity (`¬ REPred (C ≤ τ)`). -/
theorem relayCapacity_le_not_re :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 ≤ p.2.toReal) :=
  relayCapacity_le_not_re_of_effectiveGap relayEffectiveGap

/-- Unconditional non-`REPred` for strict ordinary upper cuts `{(W, τ) : C(W) < τ}`. -/
theorem relayCapacity_lt_not_re :
    ¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 < p.2.toReal) :=
  relayCapacity_lt_not_re_of_effectiveGap relayEffectiveGap

/-- **Unconditional Blocklength-Horizon Uncomputability**: no computable function `H(W)`
bounds the blocklength needed to get within `ε` of `RelayZeroErrorCapacity W`. -/
theorem no_computable_relay_zero_error_blockHorizon : NoComputableRelayZeroErrorBlockHorizon :=
  no_computable_relay_zero_error_blockHorizon_of_effectiveGap relayEffectiveGap

end Relay

/-! ## Axiom Audit -/
#print axioms Relay.relayZeroErrorCapacity_le_relayCapacity
#print axioms Relay.RationalRelayChannel.primrec₂_parallel
#print axioms Relay.RationalRelayChannel.computable_parallel
#print axioms Relay.relayCapacity_parallel
#print axioms Relay.relayZeroErrorCapacity_parallel
#print axioms Relay.relayEffectiveGap_of_pointwiseFAGap
#print axioms Relay.relayAmplifiedGap_of_effectiveGap
#print axioms Relay.relay_capacity_uncomputable_of_pointwiseFAGap
#print axioms Relay.relay_zero_error_uncomputable_of_pointwiseFAGap
#print axioms Relay.no_computable_relay_alphabet_family_of_pointwiseFAGap
#print axioms Relay.noComputableRelayZeroErrorAlphabetFamily_iff
#print axioms Relay.no_computable_relay_zero_error_alphabet_family_of_pointwiseFAGap
#print axioms Relay.no_relay_capacity_approx_scheme_of_pointwiseFAGap
#print axioms Relay.no_relay_zero_error_approx_scheme_of_pointwiseFAGap
#print axioms Relay.relay_strict_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_zero_error_strict_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_gt_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_ge_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_zero_error_gt_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_zero_error_ge_threshold_undecidable_of_effectiveGap
#print axioms Relay.relay_strict_threshold_undecidable_of_pointwiseFAGap
#print axioms Relay.relay_zero_error_strict_threshold_undecidable_of_pointwiseFAGap
#print axioms Relay.relay_gt_threshold_not_computablePred_of_effectiveGap
#print axioms Relay.relay_ge_threshold_not_computablePred_of_effectiveGap
#print axioms Relay.relay_zero_error_gt_threshold_not_computablePred_of_effectiveGap
#print axioms Relay.relay_zero_error_ge_threshold_not_computablePred_of_effectiveGap
#print axioms Relay.lt_relayZeroErrorCapacity_iff
#print axioms Relay.relayZeroErrorCapacity_gt_re
#print axioms Relay.haltsOnEmptyInput_manyOne_relayZeroError_gt_of_effectiveGap
#print axioms Relay.haltsOnEmptyInput_manyOne_relayCapacity_gt_of_effectiveGap
#print axioms Relay.relayZeroErrorCapacity_le_not_re_of_pointwiseFAGap
#print axioms Relay.relayZeroErrorCapacity_lt_not_re_of_pointwiseFAGap
#print axioms Relay.relayCapacity_le_not_re_of_pointwiseFAGap
#print axioms Relay.relayCapacity_lt_not_re_of_pointwiseFAGap
#print axioms Relay.primrecPred_hasZeroErrorCodeWithin
#print axioms Relay.relayZeroError_bounded_blocklength_decidable
#print axioms Relay.no_computable_relay_zero_error_blockHorizon_of_pointwiseFAGap
#print axioms Relay.toyRelayChannel_zeroErrorCapacity
#print axioms Relay.toyRelayChannel_capacity
#print axioms Relay.toyRelayChannel_two_capacities
#print axioms Relay.toyBinEnt_add_one_add_le_logb_six
#print axioms Relay.toyBinEnt_add_one_add_eq_logb_six
#print axioms Relay.logb_six_lt_three
#print axioms Relay.toyRelayChannel_two_compressForward_lt_zeroErrorCapacity
#print axioms Relay.relayPointwiseFAGap
#print axioms Relay.relayEffectiveGap
#print axioms Relay.relayAmplifiedGap
#print axioms Relay.relay_capacity_uncomputable
#print axioms Relay.relay_zero_error_uncomputable
#print axioms Relay.no_computable_relay_alphabet_family
#print axioms Relay.no_computable_relay_zero_error_alphabet_family
#print axioms Relay.no_computable_relay_max_alphabet_family
#print axioms Relay.no_computable_relay_zero_error_max_alphabet_family
#print axioms Relay.relay_capacity_uncomputable_rat_program
#print axioms Relay.relay_zero_error_uncomputable_rat_program
#print axioms Relay.no_relay_capacity_approx_scheme
#print axioms Relay.no_relay_zero_error_approx_scheme
#print axioms Relay.relay_strict_threshold_undecidable
#print axioms Relay.relay_zero_error_strict_threshold_undecidable
#print axioms Relay.relay_gt_threshold_undecidable
#print axioms Relay.relay_ge_threshold_undecidable
#print axioms Relay.relay_zero_error_gt_threshold_undecidable
#print axioms Relay.relay_zero_error_ge_threshold_undecidable
#print axioms Relay.relay_gt_threshold_not_computablePred
#print axioms Relay.relay_ge_threshold_not_computablePred
#print axioms Relay.relay_zero_error_gt_threshold_not_computablePred
#print axioms Relay.relay_zero_error_ge_threshold_not_computablePred
#print axioms Relay.haltsOnEmptyInput_manyOne_relayZeroError_gt
#print axioms Relay.haltsOnEmptyInput_manyOne_relayCapacity_gt
#print axioms Relay.relayZeroErrorCapacity_le_not_re
#print axioms Relay.relayZeroErrorCapacity_lt_not_re
#print axioms Relay.relayCapacity_le_not_re
#print axioms Relay.relayCapacity_lt_not_re
#print axioms Relay.no_computable_relay_zero_error_blockHorizon
