module

public import Relay.Defs
public import Relay.ClockAndReplication
public import Relay.BudgetAndCoupling
public import IC.FourColor
public import IC.Registry
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dyadic relay channel, strictly causal YES code, bijection extraction, and equal-label converse

This module implements Sections 4–8 of the single strictly causal relay
capacity-gap proof (`Relay/ChannelAndConverse.lean`):
1. Explicit computable base-`base` positional encodings `Fin n → Fin base ≃ Fin (base ^ n)`
   and `Bool ≃ Fin 2`, avoiding noncomputable `Fintype.equivFin` so the channel map is `Computable`.
2. Generic deterministic-tape dyadic relay channel construction `DyadicRelaySpec`,
   reducing `RelayCode.blockProb`, `ZeroError`, `avgError`, and `toRaw` directly to the
   deterministic destination readout map.
3. Section 7 fixed-bijection extraction from `IC.FourColor.four_color` and the missing-coordinate
   bound `|I| ≤ 3 τ N`, yielding a single fixed bijection `i_bij : Equiv.Perm (Fin N)` with
   total prediction error `≤ 4 τ N`.
4. Section 8 matching-selection lemma (eq. (4)) and equal-label derangement coupling contradiction
   (eq. (14)), showing `𝔼 D_bad(i_bij) ≤ (α + 8 w τ) N = 2 α N`.
5. Explicit computable dyadic relay channel `relayChannelOfFA`, benchmark `benchB`, gap
   `epsNum / epsDen`, and `q`-layer strictly causal YES zero-error code (`yes_zero_error_capacity`).
6. Full NO-instance converse (`no_MI_lt`, `no_fano_bound`, `no_capacity_le`), assembling
   `Relay.Budget`, `IC.FourColor`, `Relay.Clock.no_ports`, and `tape_fano`.
-/

namespace Relay.Channel

open Finset
open scoped BigOperators

/-! ## Part 1: Explicit computable `Fin` encodings -/

section FinEncodings

def vecToNat (base : ℕ) : ∀ {n : ℕ}, (Fin n → Fin base) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).val + base * vecToNat base (fun i => f i.succ)

theorem vecToNat_lt {base : ℕ} (hbase : 0 < base) :
    ∀ {n : ℕ} (f : Fin n → Fin base), vecToNat base f < base ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, f => by
    have ih := vecToNat_lt hbase (fun i : Fin n => f i.succ)
    have h0 : (f 0).val < base := (f 0).isLt
    change (f 0).val + base * vecToNat base (fun i => f i.succ) < base ^ (n + 1)
    rw [pow_succ']
    have h1 : vecToNat base (fun i => f i.succ) + 1 ≤ base ^ n := ih
    calc
      (f 0).val + base * vecToNat base (fun i => f i.succ)
          < base + base * vecToNat base (fun i => f i.succ) := Nat.add_lt_add_right h0 _
      _ = base * (vecToNat base (fun i => f i.succ) + 1) := by ring
      _ ≤ base * base ^ n := Nat.mul_le_mul_left base h1

def natToVec (base n : ℕ) (hbase : 0 < base) (k : ℕ) : Fin n → Fin base :=
  fun i => ⟨(k / base ^ i.val) % base, Nat.mod_lt _ hbase⟩

theorem vecToNat_natToVec {base : ℕ} (hbase : 0 < base) :
    ∀ {n : ℕ} {k : ℕ}, k < base ^ n → vecToNat base (natToVec base n hbase k) = k
  | 0, k, hk => by
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [vecToNat, hk]
  | n + 1, k, hk => by
    have hdiv : k / base < base ^ n := by
      rw [pow_succ'] at hk
      exact Nat.div_lt_of_lt_mul hk
    have hshift : (fun i : Fin n => natToVec base (n + 1) hbase k i.succ) =
        natToVec base n hbase (k / base) := by
      funext i
      apply Fin.ext
      simp only [natToVec, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    change (k / base ^ 0) % base + base * vecToNat base (fun i => natToVec base (n + 1) hbase k i.succ) = k
    rw [pow_zero, Nat.div_one, hshift, vecToNat_natToVec hbase hdiv, Nat.mod_add_div]

theorem natToVec_vecToNat {base : ℕ} (hbase : 0 < base) :
    ∀ {n : ℕ} (f : Fin n → Fin base),
      natToVec base n hbase (vecToNat base f) = f
  | 0, f => by
    funext i
    exact Fin.elim0 i
  | n + 1, f => by
    funext i
    refine Fin.cases ?_ ?_ i
    · apply Fin.ext
      simp only [natToVec, vecToNat, Fin.val_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · intro j
      apply Fin.ext
      have hdiv : vecToNat base f / base = vecToNat base (fun k => f k.succ) := by
        simp only [vecToNat]
        rw [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (f 0).isLt, zero_add]
      have hj := congrArg Fin.val (congrFun (natToVec_vecToNat hbase (fun k => f k.succ)) j)
      simpa only [natToVec, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hj

/-- Explicit computable equivalence `(Fin n → Fin base) ≃ Fin (base ^ n)`. -/
def finVecEquiv {base : ℕ} (hbase : 0 < base) (n : ℕ) : (Fin n → Fin base) ≃ Fin (base ^ n) where
  toFun f := ⟨vecToNat base f, vecToNat_lt hbase f⟩
  invFun k := natToVec base n hbase k.val
  left_inv f := natToVec_vecToNat hbase f
  right_inv k := Fin.ext (vecToNat_natToVec hbase k.isLt)

def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Explicit computable equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def finBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivFin2).trans (finVecEquiv (by decide : 0 < 2) n)

theorem finBoolEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (finBoolEquiv n).symm k i = decide ((k.val / 2 ^ i.val) % 2 = 1) := rfl

theorem vecToNat_eq_sum (base : ℕ) :
    ∀ {n : ℕ} (f : Fin n → Fin base),
      vecToNat base f = ∑ i : Fin n, (f i).val * base ^ i.val
  | 0, _ => by simp [vecToNat]
  | n + 1, f => by
    rw [vecToNat, vecToNat_eq_sum base (fun i => f i.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem vecToNat_eq_list_fold (base : ℕ) {n : ℕ} (f : Fin n → Fin base)
    (g : ℕ → ℕ) (hg : ∀ i : Fin n, g i.val = (f i).val) :
    vecToNat base f =
      ((List.range n).map fun i => g i * base ^ i).sum := by
  rw [vecToNat_eq_sum]
  have h1 : ((List.range n).map fun i => g i * base ^ i) =
      List.ofFn (fun i : Fin n => (f i).val * base ^ i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hg ⟨i, by simpa using h1⟩]
  rw [h1, List.sum_ofFn]

/-- Primitive-recursive helper for `∑_{i < n} g(p, i) * base(p) ^ i`. -/
def sumBasePow {α : Type*} (base : α → ℕ) (n : α → ℕ) (g : α → ℕ → ℕ) (p : α) : ℕ :=
  ((List.range (n p)).map fun i => g p i * (base p) ^ i).sum

theorem primrec_nat_pow : Primrec₂ (fun (a b : ℕ) => a ^ b) :=
  (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ⟨a, b⟩ => by
    induction b with
    | zero => rfl
    | succ b ih =>
      change a * Nat.rec 1 (fun _ r => a * r) b = a ^ (b + 1)
      rw [ih, pow_succ']

theorem primrec_sumBasePow {α : Type*} [Primcodable α]
    {base n : α → ℕ} {g : α → ℕ → ℕ}
    (hbase : Primrec base) (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec (sumBasePow base n g) := by
  have hmap : Primrec (fun p : α => (List.range (n p)).map fun i => g p i * (base p) ^ i) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (Primrec.nat_mul.comp (hg.comp Primrec.fst Primrec.snd)
        (primrec_nat_pow.comp (hbase.comp Primrec.fst) Primrec.snd))
  have hsum : Primrec (List.sum : List ℕ → ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => exact congrArg (a + ·) ih
  exact hsum.comp hmap

end FinEncodings

namespace FinEncodings

abbrev boolEquivFin2 : Bool ≃ Fin 2 := Relay.Channel.boolEquivFin2

def finFunEquiv (base : ℕ) (hbase : 0 < base) (n : ℕ) : (Fin n → Fin base) ≃ Fin (base ^ n) :=
  finVecEquiv hbase n

def getDigit (base k i : ℕ) : ℕ := (k / base ^ i) % base

theorem finFunEquiv_symm_apply (base : ℕ) (hbase : 0 < base) (n : ℕ)
    (u : Fin (base ^ n)) (i : Fin n) :
    (finFunEquiv base hbase n).symm u i = ⟨getDigit base u.val i.val, Nat.mod_lt _ hbase⟩ := rfl

abbrev sumBasePow {α : Type*} (base : α → ℕ) (n : α → ℕ) (g : α → ℕ → ℕ) (p : α) : ℕ :=
  Relay.Channel.sumBasePow base n g p

theorem sumBasePow_eq_sum {α : Type*} (base n : α → ℕ) (g : α → ℕ → ℕ) (p : α) :
    sumBasePow base n g p = ∑ i : Fin (n p), g p i.val * (base p) ^ i.val := by
  unfold sumBasePow Relay.Channel.sumBasePow
  have h1 : ((List.range (n p)).map fun i => g p i * (base p) ^ i) =
      List.ofFn (fun i : Fin (n p) => g p i.val * (base p) ^ i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [h1, List.sum_ofFn]

theorem finFunEquiv_val_eq_sumBasePow {base : ℕ} (hbase : 0 < base) {n : ℕ}
    (f : Fin n → Fin base) :
    (finFunEquiv base hbase n f).val =
      sumBasePow (fun _ => base) (fun _ => n)
        (fun _ i => if h : i < n then (f ⟨i, h⟩).val else 0) () := by
  change vecToNat base f = _
  rw [vecToNat_eq_sum, sumBasePow_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

theorem primrec_nat_pow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  Relay.Channel.primrec_nat_pow

theorem primrec_sumBasePow {α : Type*} [Primcodable α]
    {base n : α → ℕ} {g : α → ℕ → ℕ}
    (hbase : Primrec base) (hn : Primrec n)
    (hg : Primrec fun q : α × ℕ => g q.1 q.2) :
    Primrec (sumBasePow base n g) :=
  Relay.Channel.primrec_sumBasePow hbase hn hg.to₂

end FinEncodings

/-! ## Part 2: Deterministic-tape dyadic relay channel wrapper -/

section DyadicChannel

/-- A relay channel whose relay output `r : Fin c` is an independent uniform draw
from `Fin c`, and whose destination output `y = destOut x u r` is a deterministic
function of `(x, u, r)`. -/
structure DyadicRelaySpec where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  destOut : Fin a → Fin b → Fin c → Fin d

namespace DyadicRelaySpec

abbrev toChannel (S : DyadicRelaySpec) : RationalRelayChannel where
  a := S.a
  b := S.b
  c := S.c
  d := S.d
  a_pos := S.a_pos
  b_pos := S.b_pos
  c_pos := S.c_pos
  d_pos := S.d_pos
  W x u r y := if y = S.destOut x u r then (1 : ℚ) / (S.c : ℚ) else 0
  W_nonneg x u r y := by
    split_ifs
    · positivity
    · exact le_rfl
  W_sum_one x u := by
    have hc : (S.c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.c_pos.ne'
    simp [hc]

def blockDestOut (S : DyadicRelaySpec) {n M : ℕ}
    (C : RelayCode S.toChannel n M) (m : Fin M) (r : Fin n → Fin S.toChannel.c) :
    Fin n → Fin S.toChannel.d :=
  fun t => S.destOut (C.enc m t) (C.relayInput r t) (r t)

theorem blockProb_eq (S : DyadicRelaySpec) {n M : ℕ}
    (C : RelayCode S.toChannel n M) (m : Fin M) (r : Fin n → Fin S.toChannel.c)
    (y : Fin n → Fin S.toChannel.d) :
    C.blockProb m r y =
      if y = S.blockDestOut C m r then (((S.c : ℝ) ^ n)⁻¹) else 0 := by
  have hW : ∀ (x : Fin S.toChannel.a) (u : Fin S.toChannel.b)
      (rt : Fin S.toChannel.c) (yt : Fin S.toChannel.d),
      (S.toChannel.W x u rt yt : ℝ) =
        if yt = S.destOut x u rt then ((S.c : ℝ)⁻¹) else 0 := by
    intro x u rt yt
    change ((if yt = S.destOut x u rt then (1 : ℚ) / (S.c : ℚ) else 0 : ℚ) : ℝ) = _
    by_cases h : yt = S.destOut x u rt
    · rw [ite_eq_left h, ite_eq_left h]; push_cast; rw [one_div]
    · rw [ite_eq_right h, ite_eq_right h]; simp
  unfold RelayCode.blockProb blockDestOut
  simp_rw [hW]
  by_cases h : y = fun t => S.destOut (C.enc m t) (C.relayInput r t) (r t)
  · rw [ite_eq_left h]
    have hterm : ∀ t : Fin n,
        (if y t = S.destOut (C.enc m t) (C.relayInput r t) (r t) then ((S.c : ℝ)⁻¹) else 0) =
          ((S.c : ℝ)⁻¹) := fun t => ite_eq_left (congrFun h t)
    rw [Finset.prod_congr rfl fun t _ => hterm t]
    simp
  · rw [ite_eq_right h]
    have hex : ∃ t : Fin n, y t ≠ S.destOut (C.enc m t) (C.relayInput r t) (r t) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨t₀, ht₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)

theorem zeroError_iff (S : DyadicRelaySpec) {n M : ℕ}
    (C : RelayCode S.toChannel n M) :
    C.ZeroError ↔ ∀ m r, C.dec (S.blockDestOut C m r) = m := by
  constructor
  · intro h m r
    apply h m r (S.blockDestOut C m r)
    rw [S.blockProb_eq C m r (S.blockDestOut C m r), ite_eq_left rfl]
    have hc : (0 : ℝ) < S.c := Nat.cast_pos.mpr S.c_pos
    positivity
  · intro h m r y hy
    rw [S.blockProb_eq C m r y] at hy
    by_cases heq : y = S.blockDestOut C m r
    · rw [heq]
      exact h m r
    · rw [ite_eq_right heq] at hy
      exact absurd hy (lt_irrefl 0)

theorem avgError_eq (S : DyadicRelaySpec) {n M : ℕ} (hM : 0 < M)
    (C : RelayCode S.toChannel n M) :
    C.avgError =
      𝔼 p : Fin M × (Fin n → Fin S.toChannel.c),
        if C.dec (S.blockDestOut C p.1 p.2) = p.1 then (0 : ℝ) else 1 := by
  unfold RelayCode.avgError
  have hinner : ∀ (m : Fin M) (r : Fin n → Fin S.toChannel.c),
      (∑ y : Fin n → Fin S.toChannel.d, if C.dec y = m then (0 : ℝ) else C.blockProb m r y) =
        (((S.c : ℝ) ^ n)⁻¹) * (if C.dec (S.blockDestOut C m r) = m then 0 else 1) := by
    intro m r
    have hcongr : ∀ y : Fin n → Fin S.toChannel.d,
        (if C.dec y = m then (0 : ℝ) else C.blockProb m r y) =
          if y = S.blockDestOut C m r then
            (((S.c : ℝ) ^ n)⁻¹) * (if C.dec (S.blockDestOut C m r) = m then 0 else 1)
          else 0 := by
      intro y
      rw [S.blockProb_eq C m r y]
      by_cases hy : y = S.blockDestOut C m r
      · subst hy
        by_cases hd : C.dec (S.blockDestOut C m r) = m <;> simp [hd]
      · simp [hy]
    rw [Finset.sum_congr rfl fun y _ => hcongr y]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
  push_cast
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hc' : ((S.c : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr S.c_pos.ne')
  have hfn : (Fintype.card (Fin n) : ℕ) = n := Fintype.card_fin n
  rw [hfn]
  field_simp [hM', hc']

private theorem ratToPair_zero : RationalRelayChannel.ratToPair (0 : ℚ) = (0, 1) := by
  rfl

private theorem ratToPair_one_div {c : ℕ} (hc : 0 < c) :
    RationalRelayChannel.ratToPair ((1 : ℚ) / (c : ℚ)) = (1, c) := by
  have h := RationalRelayChannel.ratToPair_pairToRat (1, c) ⟨hc, Nat.coprime_one_left c⟩
  simpa [RationalRelayChannel.pairToRat] using h

/-- Explicit primitive-recursive formula for `toRaw` of a dyadic channel. -/
theorem toRaw_eq (S : DyadicRelaySpec) (destOutNat : ℕ → ℕ → ℕ → ℕ)
    (hdest : ∀ (x : Fin S.a) (u : Fin S.b) (r : Fin S.c),
      destOutNat x.val u.val r.val = (S.destOut x u r).val) :
    S.toChannel.toRaw =
      (S.a, S.b, S.c, S.d,
        (List.range (S.a * S.b * (S.c * S.d))).map fun k =>
          let i := k / (S.c * S.d)
          let j := k % (S.c * S.d)
          let x := i / S.b
          let u := i % S.b
          let r := j / S.d
          let y := j % S.d
          if y = destOutNat x u r then (1, S.c) else (0, 1)) := by
  unfold RationalRelayChannel.toRaw toChannel
  dsimp only
  congr 1
  congr 1
  congr 1
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    let kFin : Fin (S.a * S.b * (S.c * S.d)) := ⟨k, by simpa using h1⟩
    let ij := finProdFinEquiv.symm kFin
    let xu := finProdFinEquiv.symm ij.1
    let ry := finProdFinEquiv.symm ij.2
    have h_i : ij.1.val = k / (S.c * S.d) := by
      simp [ij, kFin, finProdFinEquiv_symm_apply]
    have h_j : ij.2.val = k % (S.c * S.d) := by
      simp [ij, kFin, finProdFinEquiv_symm_apply]
    have h_x : xu.1.val = ij.1.val / S.b := by
      simp [xu, finProdFinEquiv_symm_apply]
    have h_u : xu.2.val = ij.1.val % S.b := by
      simp [xu, finProdFinEquiv_symm_apply]
    have h_r : ry.1.val = ij.2.val / S.d := by
      simp [ry, finProdFinEquiv_symm_apply]
    have h_y : ry.2.val = ij.2.val % S.d := by
      simp [ry, finProdFinEquiv_symm_apply]
    have h_eq : (ry.2 = S.destOut xu.1 xu.2 ry.1) ↔
        (k % (S.c * S.d) % S.d =
          destOutNat (k / (S.c * S.d) / S.b) (k / (S.c * S.d) % S.b) (k % (S.c * S.d) / S.d)) := by
      rw [← h_i, ← h_j, ← h_x, ← h_u, ← h_r, ← h_y, hdest xu.1 xu.2 ry.1, Fin.ext_iff]
    change RationalRelayChannel.ratToPair
        (if ry.2 = S.destOut xu.1 xu.2 ry.1 then (1 : ℚ) / (S.c : ℚ) else 0) = _
    by_cases hcond : ry.2 = S.destOut xu.1 xu.2 ry.1
    · rw [ite_eq_left hcond, ite_eq_left (h_eq.mp hcond), ratToPair_one_div S.c_pos]
    · rw [ite_eq_right hcond, ite_eq_right (mt h_eq.mpr hcond), ratToPair_zero]

theorem computable_toChannel {α : Type*} [Primcodable α]
    (S : α → DyadicRelaySpec)
    (destOutNat : α → ℕ → ℕ → ℕ → ℕ)
    (ha : Primrec fun p => (S p).a)
    (hb : Primrec fun p => (S p).b)
    (hc : Primrec fun p => (S p).c)
    (hd : Primrec fun p => (S p).d)
    (hdest_pr : Primrec fun t : α × ℕ × ℕ × ℕ => destOutNat t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hdest_eq : ∀ p (x : Fin (S p).a) (u : Fin (S p).b) (r : Fin (S p).c),
      destOutNat p x.val u.val r.val = ((S p).destOut x u r).val) :
    Computable (fun p => (S p).toChannel) := by
  rw [RationalRelayChannel.computable_iff]
  have hraw : (fun p => (S p).toChannel.toRaw) = fun p =>
      ((S p).a, (S p).b, (S p).c, (S p).d,
        (List.range ((S p).a * (S p).b * ((S p).c * (S p).d))).map fun k =>
          let i := k / ((S p).c * (S p).d)
          let j := k % ((S p).c * (S p).d)
          let x := i / (S p).b
          let u := i % (S p).b
          let r := j / (S p).d
          let y := j % (S p).d
          if y = destOutNat p x u r then (1, (S p).c) else (0, 1)) := by
    funext p
    exact (S p).toRaw_eq (destOutNat p) (hdest_eq p)
  rw [hraw]
  apply Primrec.to_comp
  have hab : Primrec fun p => (S p).a * (S p).b := Primrec.nat_mul.comp ha hb
  have hcd : Primrec fun p => (S p).c * (S p).d := Primrec.nat_mul.comp hc hd
  have htot : Primrec fun p => (S p).a * (S p).b * ((S p).c * (S p).d) :=
    Primrec.nat_mul.comp hab hcd
  have hp1 : Primrec (fun q : α × ℕ => q.1) := Primrec.fst
  have hk : Primrec (fun q : α × ℕ => q.2) := Primrec.snd
  have hi : Primrec fun q : α × ℕ => q.2 / ((S q.1).c * (S q.1).d) :=
    Primrec.nat_div.comp hk (hcd.comp hp1)
  have hj : Primrec fun q : α × ℕ => q.2 % ((S q.1).c * (S q.1).d) :=
    Primrec.nat_mod.comp hk (hcd.comp hp1)
  have hx : Primrec fun q : α × ℕ => (q.2 / ((S q.1).c * (S q.1).d)) / (S q.1).b :=
    Primrec.nat_div.comp hi (hb.comp hp1)
  have hu : Primrec fun q : α × ℕ => (q.2 / ((S q.1).c * (S q.1).d)) % (S q.1).b :=
    Primrec.nat_mod.comp hi (hb.comp hp1)
  have hr : Primrec fun q : α × ℕ => (q.2 % ((S q.1).c * (S q.1).d)) / (S q.1).d :=
    Primrec.nat_div.comp hj (hd.comp hp1)
  have hy : Primrec fun q : α × ℕ => (q.2 % ((S q.1).c * (S q.1).d)) % (S q.1).d :=
    Primrec.nat_mod.comp hj (hd.comp hp1)
  have hd_eval : Primrec fun q : α × ℕ =>
      destOutNat q.1
        ((q.2 / ((S q.1).c * (S q.1).d)) / (S q.1).b)
        ((q.2 / ((S q.1).c * (S q.1).d)) % (S q.1).b)
        ((q.2 % ((S q.1).c * (S q.1).d)) / (S q.1).d) :=
    hdest_pr.comp (hp1.pair (hx.pair (hu.pair hr)))
  have hcond : PrimrecPred fun q : α × ℕ =>
      (q.2 % ((S q.1).c * (S q.1).d)) % (S q.1).d =
        destOutNat q.1
          ((q.2 / ((S q.1).c * (S q.1).d)) / (S q.1).b)
          ((q.2 / ((S q.1).c * (S q.1).d)) % (S q.1).b)
          ((q.2 % ((S q.1).c * (S q.1).d)) / (S q.1).d) :=
    Primrec.eq.comp hy hd_eval
  have hentry : Primrec fun q : α × ℕ =>
      if (q.2 % ((S q.1).c * (S q.1).d)) % (S q.1).d =
          destOutNat q.1
            ((q.2 / ((S q.1).c * (S q.1).d)) / (S q.1).b)
            ((q.2 / ((S q.1).c * (S q.1).d)) % (S q.1).b)
            ((q.2 % ((S q.1).c * (S q.1).d)) / (S q.1).d)
      then (1, (S q.1).c) else (0, 1) :=
    Primrec.ite hcond ((Primrec.const 1).pair (hc.comp hp1)) (Primrec.const (0, 1))
  have hlist : Primrec fun p =>
      (List.range ((S p).a * (S p).b * ((S p).c * (S p).d))).map fun k =>
        let i := k / ((S p).c * (S p).d)
        let j := k % ((S p).c * (S p).d)
        let x := i / (S p).b
        let u := i % (S p).b
        let r := j / (S p).d
        let y := j % (S p).d
        if y = destOutNat p x u r then (1, (S p).c) else (0, 1) :=
    Primrec.list_map (Primrec.list_range.comp htot) hentry
  exact ha.pair (hb.pair (hc.pair (hd.pair hlist)))

end DyadicRelaySpec

end DyadicChannel

/-! ## Part 3: Section 7 — Fixed Bijection Extraction & Missing-Coordinate Bound -/

section BijectionExtraction

noncomputable section
open scoped Classical

abbrev Word (N : ℕ) := Fin N → Fin 4

/-- Unconditional single-coordinate Markov kernel `K_j(v, a) = Pr(R_j = a | V = v)`. -/
def coordKernel {Ω : Type} [Fintype Ω] {N : ℕ}
    (R : Ω → Word N) (K : Ω → Word N → ℝ) (j : Fin N) (v : Word N) (a : Fin 4) : ℝ :=
  (4 : ℝ) ^ N * 𝔼 u, if R u j = a then K u v else 0

theorem coordKernel_nonneg {Ω : Type} [Fintype Ω] {N : ℕ}
    (R : Ω → Word N) (K : Ω → Word N → ℝ) (hK0 : ∀ u v, 0 ≤ K u v)
    (j : Fin N) (v : Word N) (a : Fin 4) : 0 ≤ coordKernel R K j v a := by
  unfold coordKernel
  exact mul_nonneg (by positivity) (expect_nonneg fun u _ => by split_ifs <;> [exact hK0 u v; exact le_rfl])

theorem coordKernel_sum_one {Ω : Type} [Fintype Ω] {N : ℕ}
    (R : Ω → Word N) (K : Ω → Word N → ℝ)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (j : Fin N) (v : Word N) : ∑ a : Fin 4, coordKernel R K j v a = 1 := by
  unfold coordKernel
  rw [← mul_sum, ← expect_sum_comm]
  have h1 : ∀ u : Ω, (∑ a : Fin 4, if R u j = a then K u v else 0) = K u v := by
    intro u
    simp
  simp_rw [h1, hKcol v]
  have h4 : ((4 : ℝ) ^ N) ≠ 0 := by positivity
  exact mul_inv_cancel₀ h4

/-- Prediction error of `(i, σ)` on negative port `j` under `K`, agreeing with
`IC.FourColor.error (coordKernel R K j) i σ`. -/
theorem coordKernel_error_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] {N : ℕ}
    (R : Ω → Word N) (K : Ω → Word N → ℝ)
    (hKrow : ∀ u, ∑ v, K u v = 1)
    (j i : Fin N) (σ : Equiv.Perm (Fin 4)) :
    (𝔼 v : Word N, (1 - coordKernel R K j v (σ (v i)))) =
      𝔼 u, ∑ v, K u v * (if R u j = σ (v i) then (0 : ℝ) else 1) := by
  have hcard : (Fintype.card (Word N) : ℝ) = (4 : ℝ) ^ N := by
    simp [Word]
  have h4 : ((4 : ℝ) ^ N) ≠ 0 := by positivity
  rw [expect_sub_distrib, Fintype.expect_const]
  have hsum : (𝔼 v : Word N, coordKernel R K j v (σ (v i))) =
      𝔼 u, ∑ v, K u v * (if R u j = σ (v i) then (1 : ℝ) else 0) := by
    rw [Fintype.expect_eq_sum_div_card, hcard]
    unfold coordKernel
    rw [← mul_sum, mul_div_cancel_left₀ _ h4, ← expect_sum_comm]
    refine expect_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsum]
  have h1 : (1 : ℝ) = 𝔼 u : Ω, ∑ v, K u v := by
    simp [hKrow]
  rw [show (1 : ℝ) - (𝔼 u, ∑ v, K u v * if R u j = σ (v i) then (1 : ℝ) else 0) =
      (𝔼 u : Ω, ∑ v, K u v) - (𝔼 u, ∑ v, K u v * if R u j = σ (v i) then (1 : ℝ) else 0) from
    congrArg (· - _) h1]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Coupled two-message expectation under a doubly stochastic transition `P` on `Word N`
and conditional message kernel `M | V` induced by `K`. -/
def coupleExpect {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (f : Ω → Ω → Word N → Word N → ℝ) : ℝ :=
  𝔼 v, ∑ v', P v v' *
    𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * f u u' v v'

theorem coupleExpect_nonneg {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hK0 : ∀ u v, 0 ≤ K u v) (hP0 : ∀ v v', 0 ≤ P v v')
    (f : Ω → Ω → Word N → Word N → ℝ) (hf : ∀ u u' v v', 0 ≤ f u u' v v') :
    0 ≤ coupleExpect K P f := by
  unfold coupleExpect
  refine expect_nonneg fun v _ => sum_nonneg fun v' _ => mul_nonneg (hP0 v v') ?_
  refine expect_nonneg fun u _ => expect_nonneg fun u' _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hK0 u v))
    (mul_nonneg (by positivity) (hK0 u' v'))) (hf u u' v v')

theorem coupleExpect_mono {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hK0 : ∀ u v, 0 ≤ K u v) (hP0 : ∀ v v', 0 ≤ P v v')
    {f g : Ω → Ω → Word N → Word N → ℝ}
    (hfg : ∀ u u' v v', f u u' v v' ≤ g u u' v v') :
    coupleExpect K P f ≤ coupleExpect K P g := by
  unfold coupleExpect
  refine expect_le_expect fun v _ => sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left ?_ (hP0 v v')
  refine expect_le_expect fun u _ => expect_le_expect fun u' _ => ?_
  exact mul_le_mul_of_nonneg_left (hfg u u' v v')
    (mul_nonneg (mul_nonneg (by positivity) (hK0 u v)) (mul_nonneg (by positivity) (hK0 u' v')))

theorem coupleExpect_add {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (f g : Ω → Ω → Word N → Word N → ℝ) :
    coupleExpect K P (fun u u' v v' => f u u' v v' + g u u' v v') =
      coupleExpect K P f + coupleExpect K P g := by
  unfold coupleExpect
  simp only [mul_add, expect_add_distrib, sum_add_distrib]

theorem coupleExpect_const_mul {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ) (c : ℝ)
    (f : Ω → Ω → Word N → Word N → ℝ) :
    coupleExpect K P (fun u u' v v' => c * f u u' v v') = c * coupleExpect K P f := by
  unfold coupleExpect
  simp only [mul_left_comm _ c, mul_expect, mul_sum]

theorem coupleExpect_words {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (g : Word N → Word N → ℝ) :
    coupleExpect K P (fun _ _ v v' => g v v') = 𝔼 v, ∑ v', P v v' * g v v' := by
  have h4 : ((4 : ℝ) ^ N) ≠ 0 := by positivity
  have hnorm : ∀ v, (𝔼 u, (4 : ℝ) ^ N * K u v) = 1 := fun v => by
    rw [← mul_expect, hKcol v, mul_inv_cancel₀ h4]
  unfold coupleExpect
  refine expect_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  congr 1
  have hinner : ∀ u, (𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g v v') =
      ((4 : ℝ) ^ N * K u v) * g v v' := by
    intro u
    have hrew : (fun u' => ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g v v') =
        fun u' => (((4 : ℝ) ^ N * K u v) * g v v') * ((4 : ℝ) ^ N * K u' v') := by
      funext u'; ring
    rw [hrew, ← mul_expect, hnorm v', mul_one]
  simp_rw [hinner, ← expect_mul, hnorm v, one_mul]

theorem coupleExpect_const {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (hProw : ∀ v, ∑ v', P v v' = 1) (c : ℝ) :
    coupleExpect K P (fun _ _ _ _ => c) = c := by
  rw [coupleExpect_words K P hKcol (fun _ _ => c)]
  simp_rw [← sum_mul, hProw, one_mul]
  exact Fintype.expect_const c

theorem coupleExpect_fst {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (hProw : ∀ v, ∑ v', P v v' = 1)
    (g : Ω → Word N → ℝ) :
    coupleExpect K P (fun u _ v _ => g u v) = 𝔼 u, ∑ v, K u v * g u v := by
  have h4 : ((4 : ℝ) ^ N) ≠ 0 := by positivity
  have hcard : (Fintype.card (Word N) : ℝ) = (4 : ℝ) ^ N := by simp [Word]
  have hnorm : ∀ v', (𝔼 u', (4 : ℝ) ^ N * K u' v') = 1 := fun v' => by
    rw [← mul_expect, hKcol v', mul_inv_cancel₀ h4]
  unfold coupleExpect
  have h1 : ∀ v, (∑ v', P v v' * 𝔼 u, 𝔼 u',
      ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u v) =
      (4 : ℝ) ^ N * 𝔼 u, K u v * g u v := by
    intro v
    have h2 : ∀ v', (𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u v) =
        (4 : ℝ) ^ N * 𝔼 u, K u v * g u v := by
      intro v'
      have h3 : ∀ u, (𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u v) =
          (4 : ℝ) ^ N * (K u v * g u v) := by
        intro u
        have hrew : (fun u' => ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u v) =
            fun u' => ((4 : ℝ) ^ N * (K u v * g u v)) * ((4 : ℝ) ^ N * K u' v') := by
          funext u'; ring
        rw [hrew, ← mul_expect, hnorm v', mul_one]
      simp_rw [h3, ← mul_expect]
    simp_rw [h2, ← sum_mul, hProw v, one_mul]
  simp_rw [h1]
  rw [Fintype.expect_eq_sum_div_card, hcard, ← mul_sum, mul_div_cancel_left₀ _ h4,
    ← expect_sum_comm]

theorem coupleExpect_snd {Ω : Type} [Fintype Ω] {N : ℕ}
    (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (hPcol : ∀ v', ∑ v, P v v' = 1)
    (g : Ω → Word N → ℝ) :
    coupleExpect K P (fun _ u' _ v' => g u' v') = 𝔼 u', ∑ v', K u' v' * g u' v' := by
  have h4 : ((4 : ℝ) ^ N) ≠ 0 := by positivity
  have hcard : (Fintype.card (Word N) : ℝ) = (4 : ℝ) ^ N := by simp [Word]
  have hnorm : ∀ v, (𝔼 u, (4 : ℝ) ^ N * K u v) = 1 := fun v => by
    rw [← mul_expect, hKcol v, mul_inv_cancel₀ h4]
  unfold coupleExpect
  have hinner : ∀ v v', (𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u' v') =
      (4 : ℝ) ^ N * 𝔼 u', K u' v' * g u' v' := by
    intro v v'
    rw [expect_comm]
    have h3 : ∀ u', (𝔼 u, ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u' v') =
        (4 : ℝ) ^ N * (K u' v' * g u' v') := by
      intro u'
      have hrew : (fun u => ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') * g u' v') =
          fun u => ((4 : ℝ) ^ N * (K u' v' * g u' v')) * ((4 : ℝ) ^ N * K u v) := by
        funext u; ring
      rw [hrew, ← mul_expect, hnorm v, mul_one]
    simp_rw [h3, ← mul_expect]
  simp_rw [hinner]
  rw [Fintype.expect_eq_sum_div_card, hcard, sum_comm]
  have hcol : ∀ v', (∑ v, P v v' * ((4 : ℝ) ^ N * 𝔼 u', K u' v' * g u' v')) =
      (4 : ℝ) ^ N * 𝔼 u', K u' v' * g u' v' := by
    intro v'
    rw [← sum_mul, hPcol v', one_mul]
  simp_rw [hcol]
  rw [← mul_sum, mul_div_cancel_left₀ _ h4, ← expect_sum_comm]

theorem coupleExpect_eq_coord {Ω : Type} [Fintype Ω] {N : ℕ}
    (R : Ω → Word N) (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ) (j : Fin N) :
    coupleExpect K P (fun u u' _ _ => if R u j = R u' j then (1 : ℝ) else 0) =
      𝔼 v, ∑ v', P v v' * ∑ a : Fin 4, coordKernel R K j v a * coordKernel R K j v' a := by
  unfold coupleExpect coordKernel
  refine expect_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  congr 1
  have hsplit : ∀ u u', (if R u j = R u' j then (1 : ℝ) else 0) =
      ∑ a : Fin 4, (if R u j = a then (1 : ℝ) else 0) * (if R u' j = a then 1 else 0) := by
    intro u u'
    rw [sum_eq_single (R u j)]
    · by_cases h : R u j = R u' j
      · simp [h]
      · have h' : R u' j ≠ R u j := Ne.symm h
        simp [h, h']
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h; exact absurd (mem_univ _) h
  have hpull1 : ∀ u, (𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
      (if R u j = R u' j then (1 : ℝ) else 0)) =
      ∑ a : Fin 4, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
        ((if R u j = a then (1 : ℝ) else 0) * (if R u' j = a then 1 else 0)) := by
    intro u
    simp_rw [hsplit, mul_sum]
    rw [← expect_sum_comm]
  simp_rw [hpull1]
  rw [expect_sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hfact : ∀ u, (𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
      ((if R u j = a then (1 : ℝ) else 0) * (if R u' j = a then 1 else 0))) =
      ((4 : ℝ) ^ N * (if R u j = a then K u v else 0)) *
        ((4 : ℝ) ^ N * 𝔼 u', if R u' j = a then K u' v' else 0) := by
    intro u
    have hrew : (fun u' => ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
        ((if R u j = a then (1 : ℝ) else 0) * (if R u' j = a then 1 else 0))) =
        fun u' => ((4 : ℝ) ^ N * (if R u j = a then K u v else 0)) *
          ((4 : ℝ) ^ N * (if R u' j = a then K u' v' else 0)) := by
      funext u'
      split_ifs <;> ring
    rw [hrew, ← mul_expect, ← mul_expect]
  simp_rw [hfact, ← expect_mul, ← mul_expect]

/-- Eq. (11) for any doubly stochastic transition `P` on `Word N`, derived directly from
the coarse pairwise comparison eq. (8) and the coupling error bound eq. (10). -/
theorem coarse_coupled_bound {Ω : Type} [Fintype Ω] [Nonempty Ω] {N m w J : ℕ}
    {α ζ : ℝ}
    (S R : Ω → Word N) (b : Ω → ℝ) (K : Ω → Word N → ℝ) (P : Word N → Word N → ℝ)
    (hK0 : ∀ u v, 0 ≤ K u v) (hKrow : ∀ u, ∑ v, K u v = 1)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (hP0 : ∀ v v', 0 ≤ P v v') (hProw : ∀ v, ∑ v', P v v' = 1) (hPcol : ∀ v', ∑ v, P v v' = 1)
    (_hJ : 0 < (J : ℝ))
    (h_coarse : ∀ u u', (m : ℝ) * (hammingDist (S u) (S u') : ℝ) ≤
      (m : ℝ) * (hammingDist (R u) (R u') : ℝ) + (w : ℝ) * (N : ℝ) + (b u + b u') / (J : ℝ))
    (h_coup : (𝔼 u, ∑ v, K u v * (hammingDist (S u) v : ℝ)) ≤ ζ * (N : ℝ))
    (h_budget : 2 * (m : ℝ) * ζ * (N : ℝ) + 2 * (𝔼 u, b u) / (J : ℝ) ≤ α * (N : ℝ)) :
    (m : ℝ) * (𝔼 v, ∑ v', P v v' * (hammingDist v v' : ℝ)) ≤
      (m : ℝ) * coupleExpect K P (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ)) +
        ((w : ℝ) + α) * (N : ℝ) := by
  have htri : ∀ u u' v v',
      (m : ℝ) * (hammingDist v v' : ℝ) ≤
        (m : ℝ) * (hammingDist (R u) (R u') : ℝ) + (w : ℝ) * (N : ℝ) +
          (b u / (J : ℝ) + (m : ℝ) * (hammingDist (S u) v : ℝ)) +
          (b u' / (J : ℝ) + (m : ℝ) * (hammingDist (S u') v' : ℝ)) := by
    intro u u' v v'
    have h1 : hammingDist v v' ≤ hammingDist (S u) (S u') + hammingDist (S u) v + hammingDist (S u') v' := by
      calc hammingDist v v' ≤ hammingDist v (S u) + hammingDist (S u) v' := hammingDist_triangle _ _ _
        _ ≤ hammingDist v (S u) + (hammingDist (S u) (S u') + hammingDist (S u') v') :=
            Nat.add_le_add_left (hammingDist_triangle _ _ _) _
        _ = hammingDist (S u) (S u') + hammingDist (S u) v + hammingDist (S u') v' := by
            rw [hammingDist_comm v (S u)]; omega
    have h1r : (hammingDist v v' : ℝ) ≤
        (hammingDist (S u) (S u') : ℝ) + (hammingDist (S u) v : ℝ) + (hammingDist (S u') v' : ℝ) := by
      exact_mod_cast h1
    have h2 := mul_le_mul_of_nonneg_left h1r (Nat.cast_nonneg m)
    have h3 := h_coarse u u'
    have hdiv : (b u + b u') / (J : ℝ) = b u / (J : ℝ) + b u' / (J : ℝ) := add_div _ _ _
    linarith
  have hmon := coupleExpect_mono K P hK0 hP0 htri
  rw [coupleExpect_const_mul, coupleExpect_words K P hKcol] at hmon
  rw [coupleExpect_add, coupleExpect_add, coupleExpect_add, coupleExpect_const_mul,
    coupleExpect_const K P hKcol hProw,
    coupleExpect_fst K P hKcol hProw (fun u v => b u / (J : ℝ) + (m : ℝ) * (hammingDist (S u) v : ℝ)),
    coupleExpect_snd K P hKcol hPcol (fun u' v' => b u' / (J : ℝ) + (m : ℝ) * (hammingDist (S u') v' : ℝ))]
    at hmon
  have hmarg : (𝔼 u, ∑ v, K u v * (b u / (J : ℝ) + (m : ℝ) * (hammingDist (S u) v : ℝ))) =
      (𝔼 u, b u) / (J : ℝ) + (m : ℝ) * (𝔼 u, ∑ v, K u v * (hammingDist (S u) v : ℝ)) := by
    have hstep : ∀ u, (∑ v, K u v * (b u / (J : ℝ) + (m : ℝ) * (hammingDist (S u) v : ℝ))) =
        b u / (J : ℝ) + (m : ℝ) * ∑ v, K u v * (hammingDist (S u) v : ℝ) := by
      intro u
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hKrow u, one_mul, mul_left_comm (K u _), ← mul_sum]
    simp_rw [hstep, expect_add_distrib, ← expect_div, ← mul_expect]
  rw [hmarg] at hmon
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc2 : (m : ℝ) * (𝔼 u, ∑ v, K u v * (hammingDist (S u) v : ℝ)) ≤ (m : ℝ) * (ζ * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left h_coup hm_nonneg
  have h2div : 2 * ((𝔼 u, b u) / (J : ℝ)) = 2 * (𝔼 u, b u) / (J : ℝ) := by ring
  linarith [hmon, hc2, h_budget, h2div]

/-- Sum of square roots Cauchy-Schwarz: `∑ j, √(p j) ≤ √(N * ∑ j, p j)`. -/
theorem sum_sqrt_le {N : ℕ} (p : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∑ j : Fin N, Real.sqrt (p j)) ≤ Real.sqrt ((N : ℝ) * ∑ j : Fin N, p j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N))
    (fun _ => (1 : ℝ)) (fun j => Real.sqrt (p j))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (hp _)] at hcs
  have hnn : 0 ≤ ∑ j : Fin N, Real.sqrt (p j) := sum_nonneg fun j _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

/-- Reassigning duplicate coordinates of a map `i₀ : Fin N → Fin N` bijectively onto the
missed coordinates `I = (univ.image i₀)ᶜ` yields a single permutation `i_bij : Equiv.Perm (Fin N)`
whose total error increases by at most `|I|`. -/
theorem reassign_to_bijection {N : ℕ}
    (err : Fin N → Fin N → Equiv.Perm (Fin 4) → ℝ)
    (herr_nonneg : ∀ j i σ, 0 ≤ err j i σ)
    (herr_le_one : ∀ j i σ, err j i σ ≤ 1)
    (i₀ : Fin N → Fin N) (σ₀ : Fin N → Equiv.Perm (Fin 4)) :
    ∃ (i_bij : Equiv.Perm (Fin N)) (σ_bij : Fin N → Equiv.Perm (Fin 4)),
      (∑ j : Fin N, err j (i_bij j) (σ_bij j)) ≤
        (∑ j : Fin N, err j (i₀ j) (σ₀ j)) + ((univ.image i₀)ᶜ.card : ℝ) := by
  let U : Finset (Fin N) := univ.image i₀
  let I : Finset (Fin N) := Uᶜ
  have hrep : ∀ u : U, ∃ j : Fin N, i₀ j = u.1 := fun u => by
    obtain ⟨j, _, hj⟩ := mem_image.mp u.2
    exact ⟨j, hj⟩
  choose rep hrep_eq using hrep
  let Keep : Finset (Fin N) := univ.image rep
  have hrep_inj : Function.Injective rep := by
    intro u₁ u₂ h
    apply Subtype.ext
    rw [← hrep_eq u₁, ← hrep_eq u₂, h]
  have hKeep_card : Keep.card = U.card := by
    rw [card_image_of_injective _ hrep_inj, card_univ, Fintype.card_coe]
  let Dup : Finset (Fin N) := Keepᶜ
  have hDup_card : Dup.card = I.card := by
    have h1 : Dup.card + Keep.card = Fintype.card (Fin N) := card_compl_add_card Keep
    have h2 : I.card + U.card = Fintype.card (Fin N) := card_compl_add_card U
    omega
  have hcard_eq : Fintype.card Dup = Fintype.card I := by
    simpa [Fintype.card_coe] using hDup_card
  let eDup : Dup ≃ I := Fintype.equivOfCardEq hcard_eq
  let f : Fin N → Fin N := fun j =>
    if hj : j ∈ Keep then i₀ j else (eDup ⟨j, by simpa [Dup] using hj⟩).1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    by_cases h1 : j₁ ∈ Keep <;> by_cases h2 : j₂ ∈ Keep
    · simp only [f, dite_eq_left h1, dite_eq_left h2] at h
      obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨u₂, _, rfl⟩ := mem_image.mp h2
      rw [hrep_eq u₁, hrep_eq u₂] at h
      exact congrArg rep (Subtype.ext h)
    · simp only [f, dite_eq_left h1, dite_eq_right h2] at h
      have hmemU : i₀ j₁ ∈ U := mem_image_of_mem i₀ (mem_univ j₁)
      have hmemI : (eDup ⟨j₂, by simpa [Dup] using h2⟩).1 ∈ I := (eDup _).2
      rw [← h] at hmemI
      exact absurd hmemU (mem_compl.mp hmemI)
    · simp only [f, dite_eq_right h1, dite_eq_left h2] at h
      have hmemU : i₀ j₂ ∈ U := mem_image_of_mem i₀ (mem_univ j₂)
      have hmemI : (eDup ⟨j₁, by simpa [Dup] using h1⟩).1 ∈ I := (eDup _).2
      rw [h] at hmemI
      exact absurd hmemU (mem_compl.mp hmemI)
    · simp only [f, dite_eq_right h1, dite_eq_right h2] at h
      have heq := eDup.injective (Subtype.ext h)
      exact congrArg Subtype.val heq
  let i_bij : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨i_bij, σ₀, ?_⟩
  rw [← sum_filter_add_sum_filter_not (s := univ) (fun j => j ∈ Keep)]
  have hkeep_le : (∑ j ∈ univ.filter (fun j => j ∈ Keep), err j (i_bij j) (σ₀ j)) ≤
      ∑ j : Fin N, err j (i₀ j) (σ₀ j) := by
    have hcongr : ∀ j ∈ univ.filter (fun j => j ∈ Keep),
        err j (i_bij j) (σ₀ j) = err j (i₀ j) (σ₀ j) := by
      intro j hj
      have hjk : j ∈ Keep := (mem_filter.mp hj).2
      simp [i_bij, f, hjk]
    rw [sum_congr rfl hcongr]
    exact sum_le_univ_sum_of_nonneg (fun j => herr_nonneg j (i₀ j) (σ₀ j))
  have hdup_le : (∑ j ∈ univ.filter (fun j => j ∉ Keep), err j (i_bij j) (σ₀ j)) ≤ (I.card : ℝ) := by
    calc (∑ j ∈ univ.filter (fun j => j ∉ Keep), err j (i_bij j) (σ₀ j))
        ≤ ∑ _j ∈ univ.filter (fun j => j ∉ Keep), (1 : ℝ) :=
          sum_le_sum fun j _ => herr_le_one j (i_bij j) (σ₀ j)
      _ = ((univ.filter (fun j => j ∉ Keep)).card : ℝ) := by simp
      _ = (Dup.card : ℝ) := by
          congr 2
          ext j; simp [Dup]
      _ = (I.card : ℝ) := by exact_mod_cast hDup_card
  linarith

/-- **Section 7 main theorem**: Given `four_color` (from `IC.FourColor`) and the coarse
coupled bound eq. (11) for doubly stochastic transitions, extract a SINGLE FIXED BIJECTION
`i_bij : Equiv.Perm (Fin N)` and symbol permutations `σ_bij : Fin N → Equiv.Perm (Fin 4)`
with total prediction error at most `4 * τ * N`. -/
theorem extract_fixed_bijection {Ω : Type} [Fintype Ω] [Nonempty Ω] {N m w : ℕ}
    {α τ ρ : ℝ}
    (hN : 0 < N) (hm : 0 < m)
    (h_rho : ((w : ℝ) + α) / (m : ℝ) ≤ ρ)
    (h_tau : (2 : ℝ) ^ 32 * Real.sqrt ρ ≤ τ)
    (h_rho_le_tau : ρ ≤ τ)
    (R : Ω → Word N) (K : Ω → Word N → ℝ)
    (hK0 : ∀ u v, 0 ≤ K u v) (hKrow : ∀ u, ∑ v, K u v = 1)
    (hKcol : ∀ v, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹)
    (h_four_color : ∀ (K' : Word N → Fin 4 → ℝ),
      (∀ x a, 0 ≤ K' x a) → (∀ x, ∑ a, K' x a = 1) →
      ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
        (𝔼 x, (1 - K' x (σ (x i)))) ≤
          (2 : ℝ) ^ 32 * Real.sqrt (𝔼 x, ∑ y, (∏ k : Fin N, if x k = y k then (0 : ℝ) else 1 / 3) *
            ∑ a, K' x a * K' y a))
    (h_eq11 : ∀ (P : Word N → Word N → ℝ),
      (∀ v v', 0 ≤ P v v') → (∀ v, ∑ v', P v v' = 1) → (∀ v', ∑ v, P v v' = 1) →
      (m : ℝ) * (𝔼 v, ∑ v', P v v' * (hammingDist v v' : ℝ)) ≤
        (m : ℝ) * coupleExpect K P (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ)) +
          ((w : ℝ) + α) * (N : ℝ)) :
    ∃ (i_bij : Equiv.Perm (Fin N)) (σ_bij : Fin N → Equiv.Perm (Fin 4)),
      (∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1)) ≤
        4 * τ * (N : ℝ) := by
  let step : Fin 4 → Fin 4 → ℝ := fun a b => if a = b then 0 else 1 / 3
  let trans : Word N → Word N → ℝ := fun x y => ∏ k : Fin N, step (x k) (y k)
  have hstep_sum : ∀ a : Fin 4, ∑ b : Fin 4, step a b = 1 := by
    intro a; fin_cases a <;> norm_num [step, Fin.sum_univ_four]
  have htrans_nonneg : ∀ x y, 0 ≤ trans x y := fun x y =>
    prod_nonneg fun k _ => by unfold step; split_ifs <;> norm_num
  have htrans_row : ∀ x, ∑ y, trans x y = 1 := fun x => by
    unfold trans
    rw [← Fintype.prod_sum (fun k b => step (x k) b)]
    simp [hstep_sum]
  have htrans_symm : ∀ x y, trans x y = trans y x := fun x y => by
    unfold trans step
    refine prod_congr rfl fun k _ => ?_
    by_cases h : x k = y k <;> simp [h, eq_comm]
  have htrans_col : ∀ y, ∑ x, trans x y = 1 := fun y => by
    simp_rw [htrans_symm _ y]
    exact htrans_row y
  -- Step 1: Under `trans`, every coordinate changes (`hammingDist x y = N` whenever `trans x y > 0`).
  have htrans_hamming : (𝔼 v, ∑ v', trans v v' * (hammingDist v v' : ℝ)) = (N : ℝ) := by
    have hterm : ∀ v v', trans v v' * (hammingDist v v' : ℝ) = trans v v' * (N : ℝ) := by
      intro v v'
      by_cases hall : ∀ k : Fin N, v k ≠ v' k
      · have hd : hammingDist v v' = N := by
          unfold hammingDist; simp [hall]
        rw [hd]
      · push Not at hall
        obtain ⟨k₀, hk₀⟩ := hall
        have hz : trans v v' = 0 :=
          prod_eq_zero (mem_univ k₀) (by simp [step, hk₀])
        simp [hz]
    simp_rw [hterm, ← sum_mul, htrans_row, one_mul, Fintype.expect_const]
  -- Step 2: `coupleExpect K trans (hammingDist R R') = N - ∑ j, coincidence (coordKernel R K j)`.
  let p : Fin N → ℝ := fun j =>
    𝔼 v, ∑ v', trans v v' * ∑ a : Fin 4, coordKernel R K j v a * coordKernel R K j v' a
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j =>
    expect_nonneg fun v _ => sum_nonneg fun v' _ => mul_nonneg (htrans_nonneg v v')
      (sum_nonneg fun a _ => mul_nonneg (coordKernel_nonneg R K hK0 j v a)
        (coordKernel_nonneg R K hK0 j v' a))
  have hR_hamming :
      coupleExpect K trans (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ)) =
        (N : ℝ) - ∑ j : Fin N, p j := by
    have hrew : (fun u u' (_ _ : Word N) => (hammingDist (R u) (R u') : ℝ)) =
        fun u u' _ _ => (N : ℝ) - ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0) := by
      funext u u' _ _
      simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h1 : (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
      rw [h1, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : R u j = R u' j <;> simp [h]
    rw [hrew]
    have hsub : coupleExpect K trans
        (fun u u' _ _ => (N : ℝ) + (- ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0))) =
        (N : ℝ) - ∑ j : Fin N, p j := by
      rw [coupleExpect_add, coupleExpect_const K trans hKcol htrans_row]
      have hneg : coupleExpect K trans
          (fun u u' _ _ => - ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0)) =
          - ∑ j : Fin N, p j := by
        have hmul : (fun u u' (_ _ : Word N) => - ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0)) =
            fun u u' _ _ => (-1 : ℝ) * ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0) := by
          funext u u' _ _; ring
        rw [hmul, coupleExpect_const_mul]
        suffices hsum : coupleExpect K trans
            (fun u u' _ _ => ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0)) =
            ∑ j : Fin N, p j by linarith
        have hstep1 : coupleExpect K trans
            (fun u u' _ _ => ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0)) =
            ∑ j : Fin N, coupleExpect K trans
              (fun u u' _ _ => if R u j = R u' j then (1 : ℝ) else 0) := by
          unfold coupleExpect
          have hpull : ∀ (v v' : Word N),
              (𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
                ∑ j : Fin N, (if R u j = R u' j then (1 : ℝ) else 0)) =
              ∑ j : Fin N, 𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
                (if R u j = R u' j then (1 : ℝ) else 0) := by
            intro v v'
            simp_rw [mul_sum, ← expect_sum_comm]
          simp_rw [hpull, mul_sum]
          have hswap : ∀ v : Word N,
              (∑ v' : Word N, ∑ j : Fin N, trans v v' *
                𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
                  (if R u j = R u' j then (1 : ℝ) else 0)) =
              ∑ j : Fin N, ∑ v' : Word N, trans v v' *
                𝔼 u, 𝔼 u', ((4 : ℝ) ^ N * K u v) * ((4 : ℝ) ^ N * K u' v') *
                  (if R u j = R u' j then (1 : ℝ) else 0) := fun v => Finset.sum_comm
          simp_rw [hswap, ← expect_sum_comm]
        rw [hstep1]
        refine sum_congr rfl fun j _ => coupleExpect_eq_coord R K trans j
      linarith
    simpa [sub_eq_add_neg] using hsub
  -- Step 3: Eq. (12) `(∑ j, p j) ≤ ρ * N`.
  have h_eq12 : (∑ j : Fin N, p j) ≤ ρ * (N : ℝ) := by
    have h11 := h_eq11 trans htrans_nonneg htrans_row htrans_col
    rw [htrans_hamming, hR_hamming] at h11
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hle : (m : ℝ) * (∑ j : Fin N, p j) ≤ ((w : ℝ) + α) * (N : ℝ) := by linarith
    have hdiv : (∑ j : Fin N, p j) ≤ (((w : ℝ) + α) / (m : ℝ)) * (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right h_rho hN_nonneg)
  -- Step 4: Apply `four_color` to each `coordKernel R K j` and apply Cauchy-Schwarz.
  have hfc : ∀ j : Fin N, ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
      (𝔼 v : Word N, (1 - coordKernel R K j v (σ (v i)))) ≤ (2 : ℝ) ^ 32 * Real.sqrt (p j) :=
    fun j => h_four_color (coordKernel R K j)
      (coordKernel_nonneg R K hK0 j) (coordKernel_sum_one R K hKcol j)
  choose i₀ σ₀ hfc_bound using hfc
  have herr₀ : (∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1)) ≤
      τ * (N : ℝ) := by
    have h1 : (∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1)) ≤
        (2 : ℝ) ^ 32 * ∑ j : Fin N, Real.sqrt (p j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← coordKernel_error_eq R K hKrow j (i₀ j) (σ₀ j)]
      exact hfc_bound j
    have h2 : ∑ j : Fin N, Real.sqrt (p j) ≤ Real.sqrt ρ * (N : ℝ) := by
      calc ∑ j : Fin N, Real.sqrt (p j)
          ≤ Real.sqrt ((N : ℝ) * ∑ j : Fin N, p j) := sum_sqrt_le p hp_nonneg
        _ ≤ Real.sqrt ((N : ℝ) * (ρ * (N : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_eq12 (Nat.cast_nonneg N))
        _ = Real.sqrt (ρ * (N : ℝ) ^ 2) := by ring_nf
        _ = Real.sqrt ρ * Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_mul (by
            have hsum_nn : 0 ≤ ∑ j : Fin N, p j := sum_nonneg fun j _ => hp_nonneg j
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            nlinarith) _
        _ = Real.sqrt ρ * (N : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg N)]
    calc _ ≤ (2 : ℝ) ^ 32 * (Real.sqrt ρ * (N : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((2 : ℝ) ^ 32 * Real.sqrt ρ) * (N : ℝ) := by ring
      _ ≤ τ * (N : ℝ) := mul_le_mul_of_nonneg_right h_tau (Nat.cast_nonneg N)
  -- Step 5: Second coupling — change exactly the missed coordinates `I = (univ.image i₀)ᶜ`.
  let I : Finset (Fin N) := (univ.image i₀)ᶜ
  let flip : Word N ≃ Word N :=
    { toFun := fun v k => if k ∈ I then v k + 1 else v k
      invFun := fun v k => if k ∈ I then v k - 1 else v k
      left_inv := fun v => by funext k; dsimp only; split_ifs <;> simp
      right_inv := fun v => by funext k; dsimp only; split_ifs <;> simp }
  let P_I : Word N → Word N → ℝ := fun v v' => if v' = flip v then 1 else 0
  have hPI_nonneg : ∀ v v', 0 ≤ P_I v v' := fun v v' => by unfold P_I; split_ifs <;> norm_num
  have hPI_row : ∀ v, ∑ v', P_I v v' = 1 := fun v => by simp [P_I]
  have hPI_col : ∀ v', ∑ v, P_I v v' = 1 := fun v' => by
    have heq : ∀ v, P_I v v' = if v = flip.symm v' then 1 else 0 := fun v => by
      simp [P_I, Equiv.eq_symm_apply, eq_comm]
    simp [heq]
  have hPI_hamming : (𝔼 v, ∑ v', P_I v v' * (hammingDist v v' : ℝ)) = (I.card : ℝ) := by
    have hstep : ∀ v, (∑ v', P_I v v' * (hammingDist v v' : ℝ)) = (I.card : ℝ) := by
      intro v
      simp only [P_I, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      have hd : hammingDist v (flip v) = I.card := by
        unfold hammingDist
        congr 1
        ext k
        simp only [mem_filter, mem_univ, true_and, flip, Equiv.coe_fn_mk]
        by_cases hk : k ∈ I
        · simp only [hk, ↓reduceIte, iff_true]
          have hne : (1 : Fin 4) ≠ 0 := by decide
          intro heq
          have : v k + 0 = v k + 1 := by rw [add_zero]; exact heq
          exact hne (add_left_cancel this).symm
        · simp [hk]
      rw [hd]
    simp [hstep]
  have hPI_R : coupleExpect K P_I (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ)) ≤
      2 * τ * (N : ℝ) := by
    have hpt : ∀ u u' v v',
        (if v' = flip v then (hammingDist (R u) (R u') : ℝ) else 0) ≤
          if v' = flip v then
            (∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) +
            (∑ j : Fin N, if R u' j = σ₀ j (v' (i₀ j)) then (0 : ℝ) else 1)
          else 0 := by
      intro u u' v v'
      by_cases hv : v' = flip v
      · rw [ite_eq_left hv, ite_eq_left hv]
        simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have hnotI : i₀ j ∉ I := by
          simp [I]
        have hsame : v' (i₀ j) = v (i₀ j) := by
          rw [hv]; simp [flip, hnotI]
        rw [hsame]
        by_cases h1 : R u j = σ₀ j (v (i₀ j)) <;> by_cases h2 : R u' j = σ₀ j (v (i₀ j))
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, zero_add]; split_ifs <;> norm_num
        · simp only [h1, h2, ↓reduceIte, add_zero]; split_ifs <;> norm_num
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> norm_num
      · simp [hv]
    have hrew_lhs : coupleExpect K P_I (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ)) =
        coupleExpect K P_I (fun u u' v v' => if v' = flip v then (hammingDist (R u) (R u') : ℝ) else 0) := by
      unfold coupleExpect P_I
      refine expect_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
      by_cases hv : v' = flip v <;> simp [hv]
    have hrew_rhs : coupleExpect K P_I
        (fun u u' v v' => if v' = flip v then
          (∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) +
          (∑ j : Fin N, if R u' j = σ₀ j (v' (i₀ j)) then (0 : ℝ) else 1) else 0) =
        coupleExpect K P_I
        (fun u u' v v' =>
          (∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) +
          (∑ j : Fin N, if R u' j = σ₀ j (v' (i₀ j)) then (0 : ℝ) else 1)) := by
      unfold coupleExpect P_I
      refine expect_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
      by_cases hv : v' = flip v <;> simp [hv]
    calc coupleExpect K P_I (fun u u' _ _ => (hammingDist (R u) (R u') : ℝ))
        ≤ coupleExpect K P_I (fun u u' v v' =>
            (∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) +
            (∑ j : Fin N, if R u' j = σ₀ j (v' (i₀ j)) then (0 : ℝ) else 1)) := by
          rw [hrew_lhs, ← hrew_rhs]
          exact coupleExpect_mono K P_I hK0 hPI_nonneg hpt
      _ = (𝔼 u, ∑ v, K u v * ∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) +
          (𝔼 u', ∑ v', K u' v' * ∑ j : Fin N, if R u' j = σ₀ j (v' (i₀ j)) then (0 : ℝ) else 1) := by
          rw [coupleExpect_add, coupleExpect_fst K P_I hKcol hPI_row,
            coupleExpect_snd K P_I hKcol hPI_col]
      _ = 2 * ∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) := by
          have hs : (𝔼 u, ∑ v, K u v * ∑ j : Fin N, if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) =
              ∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) := by
            simp_rw [mul_sum]
            have hswap : ∀ u, (∑ v : Word N, ∑ j : Fin N, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1)) =
                ∑ j : Fin N, ∑ v : Word N, K u v * (if R u j = σ₀ j (v (i₀ j)) then (0 : ℝ) else 1) :=
              fun u => Finset.sum_comm
            simp_rw [hswap]
            rw [← expect_sum_comm]
          rw [hs]; ring
      _ ≤ 2 * (τ * (N : ℝ)) := by linarith
      _ = 2 * τ * (N : ℝ) := by ring
  -- Step 6: Deduce `|I| ≤ 3 * τ * N`.
  have hI_bound : (I.card : ℝ) ≤ 3 * τ * (N : ℝ) := by
    have h11 := h_eq11 P_I hPI_nonneg hPI_row hPI_col
    rw [hPI_hamming] at h11
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hstep1 : (m : ℝ) * (I.card : ℝ) ≤ (m : ℝ) * (2 * τ * (N : ℝ)) + ((w : ℝ) + α) * (N : ℝ) :=
      h11.trans (add_le_add (mul_le_mul_of_nonneg_left hPI_R hm_pos.le) le_rfl)
    have hstep2 : (I.card : ℝ) ≤ 2 * τ * (N : ℝ) + (((w : ℝ) + α) / (m : ℝ)) * (N : ℝ) := by
      have hdiv : (I.card : ℝ) ≤
          ((m : ℝ) * (2 * τ * (N : ℝ)) + ((w : ℝ) + α) * (N : ℝ)) / (m : ℝ) :=
        (le_div_iff₀ hm_pos).mpr (by linarith)
      have hrew : ((m : ℝ) * (2 * τ * (N : ℝ)) + ((w : ℝ) + α) * (N : ℝ)) / (m : ℝ) =
          2 * τ * (N : ℝ) + (((w : ℝ) + α) / (m : ℝ)) * (N : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    have hstep3 : (((w : ℝ) + α) / (m : ℝ)) * (N : ℝ) ≤ τ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (h_rho.trans h_rho_le_tau) hN_nonneg
    linarith
  -- Step 7: Reassign duplicates to `I` to get a single bijection with error `≤ 4 * τ * N`.
  let err : Fin N → Fin N → Equiv.Perm (Fin 4) → ℝ :=
    fun j i σ => 𝔼 u, ∑ v, K u v * (if R u j = σ (v i) then (0 : ℝ) else 1)
  have herr_nn : ∀ j i σ, 0 ≤ err j i σ := fun j i σ =>
    expect_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hK0 u v) (by split_ifs <;> norm_num)
  have herr_le : ∀ j i σ, err j i σ ≤ 1 := fun j i σ => by
    unfold err
    calc (𝔼 u, ∑ v, K u v * (if R u j = σ (v i) then (0 : ℝ) else 1))
        ≤ 𝔼 u, ∑ v, K u v * 1 := expect_le_expect fun u _ => sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hK0 u v)
      _ = 1 := by simp only [mul_one, hKrow, Fintype.expect_const]
  obtain ⟨i_bij, σ_bij, hbij⟩ := reassign_to_bijection err herr_nn herr_le i₀ σ₀
  refine ⟨i_bij, σ_bij, ?_⟩
  change (∑ j : Fin N, err j (i_bij j) (σ_bij j)) ≤ 4 * τ * (N : ℝ)
  have herr₀' : (∑ j : Fin N, err j (i₀ j) (σ₀ j)) ≤ τ * (N : ℝ) := herr₀
  have hI' : ((univ.image i₀)ᶜ.card : ℝ) ≤ 3 * τ * (N : ℝ) := hI_bound
  linarith

end
end BijectionExtraction

/-! ## Part 4: Section 8 — Label-Separating Matchings (eq. (4)) & Equal-Label Contradiction (eq. (14)) -/

section EqualLabelConverse

noncomputable section
open scoped Classical

/-- Same `side02`, `side03`, `t`, `d` as `Relay.Budget` (will import `Relay.Budget` directly
once `Relay.BudgetAndCoupling.olean` builds). -/
def side02' (a : Fin 4) : Bool := decide (a = 1 ∨ a = 3)
def side03' (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

def tVal (w ell : ℕ) (a b : Fin 4) : ℕ :=
  (if side02' a = side02' b then 0 else ell) +
  (if side03' a = side03' b then 0 else w - ell)

def dVal (m w ell : ℕ) (a b : Fin 4) : ℕ :=
  (if a = b then 0 else m) + tVal w ell a b

/-- The three fixed-point-free involutions (perfect matchings) of `Fin 4`:
`01|23`, `02|13`, `03|12`. -/
def match01 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  invFun
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

def match02 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  invFun
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

def match03 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  invFun
    | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

theorem match01_ne (a : Fin 4) : match01 a ≠ a := by fin_cases a <;> decide
theorem match02_ne (a : Fin 4) : match02 a ≠ a := by fin_cases a <;> decide
theorem match03_ne (a : Fin 4) : match03 a ≠ a := by fin_cases a <;> decide

theorem tVal_match01 {w ell : ℕ} (h : ell ≤ w) (a : Fin 4) : tVal w ell a (match01 a) = w := by
  fin_cases a <;> simp [tVal, side02', side03', match01] <;> omega

theorem tVal_match02 (w ell : ℕ) (a : Fin 4) : tVal w ell a (match02 a) = w - ell := by
  fin_cases a <;> simp [tVal, side02', side03', match02]

theorem tVal_match03 (w ell : ℕ) (a : Fin 4) : tVal w ell a (match03 a) = ell := by
  fin_cases a <;> simp [tVal, side02', side03', match03]

theorem tVal_disjoint_pairs (w ell : ℕ) {x y u v : Fin 4}
    (hxy : x ≠ y) (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    tVal w ell x y = tVal w ell u v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    simp_all [tVal, side02', side03']

theorem tVal_perm_match_const (w ell : ℕ) (σ : Equiv.Perm (Fin 4))
    (φ : Equiv.Perm (Fin 4))
    (hφ : φ = match01 ∨ φ = match02 ∨ φ = match03) (a : Fin 4) :
    tVal w ell (σ a) (σ (φ a)) = tVal w ell (σ 0) (σ (φ 0)) := by
  have hsymm : ∀ x y, tVal w ell x y = tVal w ell y x := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [tVal, side02', side03']
  rcases hφ with rfl | rfl | rfl
  · fin_cases a
    · rfl
    · exact hsymm _ _
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · fin_cases a
    · rfl
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    · exact hsymm _ _
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · fin_cases a
    · rfl
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    · exact tVal_disjoint_pairs w ell (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    · exact hsymm _ _

theorem tVal_sum_offdiag {w ell : ℕ} (h : ell ≤ w) (c : Fin 4) :
    (∑ b : Fin 4, tVal w ell c b) = 2 * w := by
  fin_cases c <;> simp [Fin.sum_univ_four, tVal, side02', side03'] <;> omega

theorem tVal_mem_triple {w ell : ℕ} (_h : ell ≤ w) {c b : Fin 4} (hcb : c ≠ b) :
    tVal w ell c b = w ∨ tVal w ell c b = w - ell ∨ tVal w ell c b = ell := by
  fin_cases c <;> fin_cases b <;> simp_all [tVal, side02', side03']

/-- **Section 3 eq. (4)**: For any two labels `ℓ, ℓ'` with `2 * ℓ < w`, `2 * ℓ' < w` (e.g.
`w = 4 * L`, `1 ≤ ℓ, ℓ' ≤ L`) and any symbol permutation `σ : Equiv.Perm (Fin 4)`, there exists
a fixed-point-free matching `φ : Equiv.Perm (Fin 4)` such that for every `a : Fin 4`,
`t_ℓ(a, φ a) - t_{ℓ'}(σ a, σ (φ a)) ≥ 1_{ℓ ≠ ℓ'}`. -/
theorem exists_separating_matching {w ell ell' : ℕ}
    (h1 : 2 * ell < w) (h2 : 2 * ell' < w) (σ : Equiv.Perm (Fin 4)) :
    ∃ φ : Equiv.Perm (Fin 4), (∀ a, φ a ≠ a) ∧
      ∀ a : Fin 4,
        (if ell = ell' then (0 : ℝ) else 1) ≤
          (tVal w ell a (φ a) : ℝ) - (tVal w ell' (σ a) (σ (φ a)) : ℝ) := by
  have he1 : ell ≤ w := by omega
  have he2 : ell' ≤ w := by omega
  let v1 := tVal w ell' (σ 0) (σ 1)
  let v2 := tVal w ell' (σ 0) (σ 2)
  let v3 := tVal w ell' (σ 0) (σ 3)
  have hsum : v1 + v2 + v3 = 2 * w := by
    have htot := tVal_sum_offdiag he2 (σ 0)
    have hperm : (∑ b : Fin 4, tVal w ell' (σ 0) b) = ∑ b : Fin 4, tVal w ell' (σ 0) (σ b) :=
      (Equiv.sum_comp σ (fun b => tVal w ell' (σ 0) b)).symm
    rw [hperm, Fin.sum_univ_four] at htot
    have h0 : tVal w ell' (σ 0) (σ 0) = 0 := by simp [tVal]
    dsimp only [v1, v2, v3]
    omega
  have hv3_mem : v3 = w ∨ v3 = w - ell' ∨ v3 = ell' :=
    tVal_mem_triple he2 (σ.injective.ne (by decide))
  by_cases hle : ell = ell'
  · -- When `ell = ell'`, the three differences sum to 0 so one is `≥ 0`.
    by_cases c1 : v1 ≤ w
    · refine ⟨match01, match01_ne, fun a => ?_⟩
      rw [ite_eq_left hle, tVal_match01 he1, tVal_perm_match_const w ell' σ match01 (Or.inl rfl)]
      have : (v1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast c1
      change (0 : ℝ) ≤ (w : ℝ) - (v1 : ℝ)
      linarith
    · by_cases c2 : v2 ≤ w - ell
      · refine ⟨match02, match02_ne, fun a => ?_⟩
        rw [ite_eq_left hle, tVal_match02, tVal_perm_match_const w ell' σ match02 (Or.inr (Or.inl rfl))]
        have : (v2 : ℝ) ≤ ((w - ell : ℕ) : ℝ) := by exact_mod_cast c2
        change (0 : ℝ) ≤ ((w - ell : ℕ) : ℝ) - (v2 : ℝ)
        linarith
      · refine ⟨match03, match03_ne, fun a => ?_⟩
        rw [ite_eq_left hle, tVal_match03, tVal_perm_match_const w ell' σ match03 (Or.inr (Or.inr rfl))]
        have c3 : v3 ≤ ell := by omega
        have : (v3 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast c3
        change (0 : ℝ) ≤ (ell : ℝ) - (v3 : ℝ)
        linarith
  · -- When `ell ≠ ell'`, we cannot have `v3 = ell`, so one of the three differences is `≥ 1`.
    have hv3_ne : v3 ≠ ell := by
      rcases hv3_mem with h | h | h <;> omega
    by_cases c1 : v1 < w
    · refine ⟨match01, match01_ne, fun a => ?_⟩
      rw [ite_eq_right hle, tVal_match01 he1, tVal_perm_match_const w ell' σ match01 (Or.inl rfl)]
      have : (v1 : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast c1
      change (1 : ℝ) ≤ (w : ℝ) - (v1 : ℝ)
      linarith
    · by_cases c2 : v2 < w - ell
      · refine ⟨match02, match02_ne, fun a => ?_⟩
        rw [ite_eq_right hle, tVal_match02, tVal_perm_match_const w ell' σ match02 (Or.inr (Or.inl rfl))]
        have : (v2 : ℝ) + 1 ≤ ((w - ell : ℕ) : ℝ) := by exact_mod_cast c2
        change (1 : ℝ) ≤ ((w - ell : ℕ) : ℝ) - (v2 : ℝ)
        linarith
      · refine ⟨match03, match03_ne, fun a => ?_⟩
        rw [ite_eq_right hle, tVal_match03, tVal_perm_match_const w ell' σ match03 (Or.inr (Or.inr rfl))]
        have c3 : v3 < ell := by omega
        have : (v3 : ℝ) + 1 ≤ (ell : ℝ) := by exact_mod_cast c3
        change (1 : ℝ) ≤ (ell : ℝ) - (v3 : ℝ)
        linarith

/-- **Section 8 main theorem (eq. (14) + mismatch upper bound)**:
Given a coupling kernel `K` with `V ⊥ Λ`, a single fixed bijection `i_bij` and permutations
`σ_bij` with total prediction error `≤ 4 τ N`, and the fine equal-label inequality eq. (9),
the expected label mismatch count on `i_bij` is at most `(α + 8 w τ) N`. -/
theorem equal_label_mismatch_le {Ω ΛType : Type} [Fintype Ω] [Nonempty Ω] [Fintype ΛType]
    {N m w J : ℕ} {α τ ζ : ℝ}
    (S R : Ω → Word N) (b : Ω → ℝ)
    (Λ : Ω → ΛType)
    (posLab negLab : ΛType → Fin N → ℕ)
    (hpos_lt : ∀ lam i, 2 * posLab lam i < w)
    (hneg_lt : ∀ lam j, 2 * negLab lam j < w)
    (K : Ω → Word N → ℝ)
    (hK0 : ∀ u v, 0 ≤ K u v)
    (hKrow : ∀ u, ∑ v, K u v = 1)
    (hKind : ∀ (f : ΛType → ℝ) (v : Word N),
      (𝔼 u, f (Λ u) * K u v) = (𝔼 u, f (Λ u)) / (4 : ℝ) ^ N)
    (h_coup : (𝔼 u, ∑ v, K u v * (hammingDist (S u) v : ℝ)) ≤ ζ * (N : ℝ))
    (h_budget : 2 * ((m : ℝ) + (w : ℝ)) * ζ * (N : ℝ) + 2 * (𝔼 u, b u) / (J : ℝ) ≤ α * (N : ℝ))
    (h_fine : ∀ u u', Λ u = Λ u' →
      (∑ i : Fin N, (dVal m w (posLab (Λ u) i) (S u i) (S u' i) : ℝ)) ≤
        (∑ j : Fin N, (dVal m w (negLab (Λ u) j) (R u j) (R u' j) : ℝ)) +
          (b u + b u') / (J : ℝ))
    (i_bij : Equiv.Perm (Fin N)) (σ_bij : Fin N → Equiv.Perm (Fin 4))
    (h_pred : (∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1)) ≤
      4 * τ * (N : ℝ)) :
    (𝔼 u, ∑ j : Fin N, if posLab (Λ u) (i_bij j) = negLab (Λ u) j then (0 : ℝ) else 1) ≤
      (α + 8 * (w : ℝ) * τ) * (N : ℝ) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- For each `(lam, j)`, choose the separating matching `φ lam j` from eq. (4).
  have hsep : ∀ (lam : ΛType) (j : Fin N),
      ∃ φ : Equiv.Perm (Fin 4), (∀ a, φ a ≠ a) ∧
        ∀ a : Fin 4,
          (if posLab lam (i_bij j) = negLab lam j then (0 : ℝ) else 1) ≤
            (tVal w (posLab lam (i_bij j)) a (φ a) : ℝ) -
            (tVal w (negLab lam j) (σ_bij j a) (σ_bij j (φ a)) : ℝ) :=
    fun lam j => exists_separating_matching (hpos_lt lam (i_bij j)) (hneg_lt lam j) (σ_bij j)
  choose φ hφ_ne hφ_sep using hsep
  -- Label-dependent word derangement `Φ lam : Word N ≃ Word N`.
  let Φ : ΛType → Word N ≃ Word N := fun lam =>
    { toFun := fun v i => φ lam (i_bij.symm i) (v i)
      invFun := fun v i => (φ lam (i_bij.symm i)).symm (v i)
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp }
  have hΦ_ne : ∀ lam v i, Φ lam v i ≠ v i := fun lam v i => hφ_ne lam (i_bij.symm i) (v i)
  -- Fiber cardinality `c lam = #{u : Ω | Λ u = lam}` and conditional kernel `q lam v u`.
  let c : ΛType → ℝ := fun lam => ((univ.filter (fun u : Ω => Λ u = lam)).card : ℝ)
  have hc_sum : ∀ (lam : ΛType) (v : Word N),
      (∑ u ∈ univ.filter (fun u : Ω => Λ u = lam), K u v) = c lam / (4 : ℝ) ^ N := by
    intro lam v
    have h := hKind (fun x => if x = lam then 1 else 0) v
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at h
    have hmul := congrArg (· * (Fintype.card Ω : ℝ)) h
    rw [div_mul_cancel₀ _ hΩpos.ne', div_right_comm, div_mul_cancel₀ _ hΩpos.ne'] at hmul
    simpa [c, sum_filter, ite_mul] using hmul
  let q : ΛType → Word N → Ω → ℝ := fun lam v u =>
    if Λ u = lam then ((4 : ℝ) ^ N / c lam) * K u v else 0
  have hq_nonneg : ∀ lam v u, 0 ≤ q lam v u := fun lam v u => by
    unfold q
    split_ifs
    · exact mul_nonneg (div_nonneg h4pos.le (Nat.cast_nonneg _)) (hK0 u v)
    · exact le_rfl
  have hq_sum : ∀ lam v, 0 < c lam → ∑ u : Ω, q lam v u = 1 := fun lam v hcl => by
    unfold q
    rw [← sum_filter, ← mul_sum, hc_sum lam v]
    field_simp [hcl.ne', h4pos.ne']
  -- Equal-label coupled expectation operator `E_eq`:
  let Eeq : (ΛType → Word N → Ω → Ω → ℝ) → ℝ := fun F =>
    ∑ lam : ΛType, (c lam / (Fintype.card Ω : ℝ)) *
      𝔼 v : Word N, ∑ u : Ω, ∑ u' : Ω, q lam v u * q lam (Φ lam v) u' * F lam v u u'
  have hEeq_mono : ∀ {F G : ΛType → Word N → Ω → Ω → ℝ},
      (∀ lam v u u', Λ u = lam → Λ u' = lam → F lam v u u' ≤ G lam v u u') →
      Eeq F ≤ Eeq G := by
    intro F G hFG
    unfold Eeq
    refine sum_le_sum fun lam _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hΩpos.le)
    refine expect_le_expect fun v _ => sum_le_sum fun u _ => sum_le_sum fun u' _ => ?_
    by_cases hu : Λ u = lam
    · by_cases hu' : Λ u' = lam
      · exact mul_le_mul_of_nonneg_left (hFG lam v u u' hu hu')
          (mul_nonneg (hq_nonneg lam v u) (hq_nonneg lam (Φ lam v) u'))
      · simp [q, hu']
    · simp [q, hu]
  have hEeq_add : ∀ F G, Eeq (fun lam v u u' => F lam v u u' + G lam v u u') = Eeq F + Eeq G := by
    intro F G
    unfold Eeq
    simp only [mul_add, sum_add_distrib, expect_add_distrib]
  -- Marginal of `(u, v)` under `Eeq` equals `𝔼 u, ∑ v, K u v * g u v`!
  have hEeq_fst : ∀ g : Ω → Word N → ℝ,
      Eeq (fun _ v u _ => g u v) = 𝔼 u, ∑ v, K u v * g u v := by
    intro g
    unfold Eeq
    have hcard : (Fintype.card (Word N) : ℝ) = (4 : ℝ) ^ N := by simp [Word]
    have hterm : ∀ lam : ΛType,
        (c lam / (Fintype.card Ω : ℝ)) *
          (𝔼 v : Word N, ∑ u : Ω, ∑ u' : Ω, q lam v u * q lam (Φ lam v) u' * g u v) =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ u ∈ univ.filter (fun u : Ω => Λ u = lam), ∑ v, K u v * g u v := by
      intro lam
      by_cases hcl : c lam = 0
      · have hemp : univ.filter (fun u : Ω => Λ u = lam) = ∅ := by
          rw [← card_eq_zero]
          have hcl' : ((univ.filter (fun u : Ω => Λ u = lam)).card : ℝ) = 0 := hcl
          exact_mod_cast hcl'
        simp [hcl, hemp]
      · have hcl_pos : 0 < c lam := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hcl)
        have hinner : ∀ v, (∑ u : Ω, ∑ u' : Ω, q lam v u * q lam (Φ lam v) u' * g u v) =
            ∑ u : Ω, q lam v u * g u v := by
          intro v
          refine sum_congr rfl fun u _ => ?_
          have hrew : (fun u' => q lam v u * q lam (Φ lam v) u' * g u v) =
              fun u' => (q lam v u * g u v) * q lam (Φ lam v) u' := by funext u'; ring
          rw [hrew, ← mul_sum, hq_sum lam (Φ lam v) hcl_pos, mul_one]
        simp_rw [hinner]
        rw [Fintype.expect_eq_sum_div_card, hcard, sum_comm]
        have hq_rew : ∀ u, (∑ v, q lam v u * g u v) =
            if Λ u = lam then ((4 : ℝ) ^ N / c lam) * ∑ v, K u v * g u v else 0 := by
          intro u
          by_cases hu : Λ u = lam
          · simp only [q, hu, ↓reduceIte, mul_assoc, ← mul_sum]
          · simp [q, hu]
        simp_rw [hq_rew, ← sum_filter, ← mul_sum]
        field_simp [hcl_pos.ne', h4pos.ne', hΩpos.ne']
    simp_rw [hterm, ← mul_sum]
    have hpart : (∑ lam : ΛType, ∑ u ∈ univ.filter (fun u : Ω => Λ u = lam), ∑ v, K u v * g u v) =
        ∑ u : Ω, ∑ v, K u v * g u v :=
      Finset.sum_fiberwise univ Λ (fun u => ∑ v, K u v * g u v)
    rw [hpart, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  -- Marginal of `(u', Φ lam v)` under `Eeq` ALSO equals `𝔼 u', ∑ v', K u' v' * g u' v'`!
  have hEeq_snd : ∀ g : Ω → Word N → ℝ,
      Eeq (fun lam v _ u' => g u' (Φ lam v)) = 𝔼 u', ∑ v', K u' v' * g u' v' := by
    intro g
    have hreidx : Eeq (fun lam v _ u' => g u' (Φ lam v)) =
        ∑ lam : ΛType, (c lam / (Fintype.card Ω : ℝ)) *
          𝔼 v' : Word N, ∑ u' : Ω, ∑ u : Ω, q lam v' u' * q lam ((Φ lam).symm v') u * g u' v' := by
      unfold Eeq
      refine sum_congr rfl fun lam _ => congrArg _ ?_
      exact (Fintype.expect_equiv (Φ lam) _ _ (fun v => by
        simp only [Equiv.symm_apply_apply]
        rw [sum_comm]
        refine sum_congr rfl fun u' _ => sum_congr rfl fun u _ => by ring))
    rw [hreidx]
    -- Identical calculation to `hEeq_fst` since `∑ u, q lam ((Φ lam).symm v') u = 1`!
    have hcard : (Fintype.card (Word N) : ℝ) = (4 : ℝ) ^ N := by simp [Word]
    have hterm : ∀ lam : ΛType,
        (c lam / (Fintype.card Ω : ℝ)) *
          (𝔼 v' : Word N, ∑ u' : Ω, ∑ u : Ω, q lam v' u' * q lam ((Φ lam).symm v') u * g u' v') =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ u' ∈ univ.filter (fun u' : Ω => Λ u' = lam), ∑ v', K u' v' * g u' v' := by
      intro lam
      by_cases hcl : c lam = 0
      · have hemp : univ.filter (fun u' : Ω => Λ u' = lam) = ∅ := by
          rw [← card_eq_zero]
          have hcl' : ((univ.filter (fun u' : Ω => Λ u' = lam)).card : ℝ) = 0 := hcl
          exact_mod_cast hcl'
        simp [hcl, hemp]
      · have hcl_pos : 0 < c lam := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hcl)
        have hinner : ∀ v', (∑ u' : Ω, ∑ u : Ω, q lam v' u' * q lam ((Φ lam).symm v') u * g u' v') =
            ∑ u' : Ω, q lam v' u' * g u' v' := by
          intro v'
          refine sum_congr rfl fun u' _ => ?_
          have hrew : (fun u => q lam v' u' * q lam ((Φ lam).symm v') u * g u' v') =
              fun u => (q lam v' u' * g u' v') * q lam ((Φ lam).symm v') u := by funext u; ring
          rw [hrew, ← mul_sum, hq_sum lam ((Φ lam).symm v') hcl_pos, mul_one]
        simp_rw [hinner]
        rw [Fintype.expect_eq_sum_div_card, hcard, sum_comm]
        have hq_rew : ∀ u', (∑ v', q lam v' u' * g u' v') =
            if Λ u' = lam then ((4 : ℝ) ^ N / c lam) * ∑ v', K u' v' * g u' v' else 0 := by
          intro u'
          by_cases hu' : Λ u' = lam
          · simp only [q, hu', ↓reduceIte, mul_assoc, ← mul_sum]
          · simp [q, hu']
        simp_rw [hq_rew, ← sum_filter, ← mul_sum]
        field_simp [hcl_pos.ne', h4pos.ne', hΩpos.ne']
    simp_rw [hterm, ← mul_sum]
    have hpart : (∑ lam : ΛType, ∑ u' ∈ univ.filter (fun u' : Ω => Λ u' = lam), ∑ v', K u' v' * g u' v') =
        ∑ u' : Ω, ∑ v', K u' v' * g u' v' :=
      Finset.sum_fiberwise univ Λ (fun u' => ∑ v', K u' v' * g u' v')
    rw [hpart, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  -- Pointwise chain combining eq. (9), eq. (4), `dVal` bounds, and canceling `m * N`!
  have hpt : ∀ lam v u u', Λ u = lam → Λ u' = lam →
      (∑ j : Fin N, if posLab lam (i_bij j) = negLab lam j then (0 : ℝ) else 1) ≤
        ((m : ℝ) + (w : ℝ)) * (hammingDist (S u) v : ℝ) +
        ((m : ℝ) + (w : ℝ)) * (hammingDist (S u') (Φ lam v) : ℝ) +
        b u / (J : ℝ) + b u' / (J : ℝ) +
        (w : ℝ) * (∑ j : Fin N, if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1) +
        (w : ℝ) * (∑ j : Fin N, if R u' j = σ_bij j ((Φ lam v) (i_bij j)) then (0 : ℝ) else 1) := by
    intro lam v u u' hu hu'
    have hfine := h_fine u u' (hu.trans hu'.symm)
    rw [hu] at hfine
    -- Step A: Replace `S u`, `S u'` by `v`, `Φ lam v` on the LHS of eq. (9).
    have hpos_repl :
        (∑ i : Fin N, (dVal m w (posLab lam i) (v i) (Φ lam v i) : ℝ)) ≤
          (∑ i : Fin N, (dVal m w (posLab lam i) (S u i) (S u' i) : ℝ)) +
            ((m : ℝ) + (w : ℝ)) * (hammingDist (S u) v : ℝ) +
            ((m : ℝ) + (w : ℝ)) * (hammingDist (S u') (Φ lam v) : ℝ) := by
      simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hd_le : (dVal m w (posLab lam i) (v i) (Φ lam v i) : ℝ) ≤ (m : ℝ) + (w : ℝ) := by
        have hlt : posLab lam i ≤ w := by have := hpos_lt lam i; omega
        have ht : tVal w (posLab lam i) (v i) (Φ lam v i) ≤ w := by
          unfold tVal; split_ifs <;> omega
        have hd : dVal m w (posLab lam i) (v i) (Φ lam v i) ≤ m + w := by
          unfold dVal; split_ifs <;> omega
        exact_mod_cast hd
      have hd_nn : (0 : ℝ) ≤ (dVal m w (posLab lam i) (S u i) (S u' i) : ℝ) := Nat.cast_nonneg _
      have hmw_nn : (0 : ℝ) ≤ (m : ℝ) + (w : ℝ) := by positivity
      by_cases h1 : S u i = v i <;> by_cases h2 : S u' i = Φ lam v i
      · rw [h1, h2]; simp
      · simp [h1, h2]; linarith
      · simp [h1, h2]; linarith
      · simp [h1, h2]; linarith
    -- Step B: Expand LHS `dVal` since `Φ lam v i ≠ v i` for all `i`, and reindex via `i_bij`.
    have hlhs_eq :
        (∑ i : Fin N, (dVal m w (posLab lam i) (v i) (Φ lam v i) : ℝ)) =
          (m : ℝ) * (N : ℝ) +
          ∑ j : Fin N, (tVal w (posLab lam (i_bij j)) (v (i_bij j)) (Φ lam v (i_bij j)) : ℝ) := by
      have hterm : ∀ i : Fin N,
          (dVal m w (posLab lam i) (v i) (Φ lam v i) : ℝ) =
            (m : ℝ) + (tVal w (posLab lam i) (v i) (Φ lam v i) : ℝ) := by
        intro i
        have hne : v i ≠ Φ lam v i := (hΦ_ne lam v i).symm
        simp [dVal, hne]
      simp_rw [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      · ring
      · exact (Equiv.sum_comp i_bij (fun i => (tVal w (posLab lam i) (v i) (Φ lam v i) : ℝ))).symm
    -- Step C: Bound RHS `dVal` by `m + tVal`, and replace `R u j, R u' j` by `σ_bij j (...)`.
    have hrhs_le :
        (∑ j : Fin N, (dVal m w (negLab lam j) (R u j) (R u' j) : ℝ)) ≤
          (m : ℝ) * (N : ℝ) +
          (∑ j : Fin N, (tVal w (negLab lam j) (σ_bij j (v (i_bij j))) (σ_bij j (Φ lam v (i_bij j))) : ℝ)) +
          (w : ℝ) * (∑ j : Fin N, if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1) +
          (w : ℝ) * (∑ j : Fin N, if R u' j = σ_bij j (Φ lam v (i_bij j)) then (0 : ℝ) else 1) := by
      have hmN : (m : ℝ) * (N : ℝ) = ∑ _j : Fin N, (m : ℝ) := by simp [mul_comm]
      rw [hmN, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hdm : (dVal m w (negLab lam j) (R u j) (R u' j) : ℝ) ≤
          (m : ℝ) + (tVal w (negLab lam j) (R u j) (R u' j) : ℝ) := by
        unfold dVal
        push_cast
        split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      have ht_le : (tVal w (negLab lam j) (R u j) (R u' j) : ℝ) ≤ (w : ℝ) := by
        have hlt : negLab lam j ≤ w := by have := hneg_lt lam j; omega
        have ht : tVal w (negLab lam j) (R u j) (R u' j) ≤ w := by
          unfold tVal; split_ifs <;> omega
        exact_mod_cast ht
      have ht_nn : (0 : ℝ) ≤ (tVal w (negLab lam j) (σ_bij j (v (i_bij j))) (σ_bij j (Φ lam v (i_bij j))) : ℝ) :=
        Nat.cast_nonneg _
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
      by_cases h1 : R u j = σ_bij j (v (i_bij j)) <;>
        by_cases h2 : R u' j = σ_bij j (Φ lam v (i_bij j))
      · rw [ite_eq_left h1, ite_eq_left h2, h1, h2]
        rw [h1, h2] at hdm
        linarith
      · rw [ite_eq_left h1, ite_eq_right h2]
        linarith [hdm, ht_le, ht_nn]
      · rw [ite_eq_right h1, ite_eq_left h2]
        linarith [hdm, ht_le, ht_nn]
      · rw [ite_eq_right h1, ite_eq_right h2]
        linarith [hdm, ht_le, ht_nn, hw_nn]
    -- Step D: Apply eq. (4) for each `j`!
    have hdiff :
        (∑ j : Fin N, if posLab lam (i_bij j) = negLab lam j then (0 : ℝ) else 1) ≤
          (∑ j : Fin N, (tVal w (posLab lam (i_bij j)) (v (i_bij j)) (Φ lam v (i_bij j)) : ℝ)) -
          (∑ j : Fin N, (tVal w (negLab lam j) (σ_bij j (v (i_bij j))) (σ_bij j (Φ lam v (i_bij j))) : ℝ)) := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      have hΦj : Φ lam v (i_bij j) = φ lam j (v (i_bij j)) := by
        simp [Φ]
      rw [hΦj]
      exact hφ_sep lam j (v (i_bij j))
    have hdiv : (b u + b u') / (J : ℝ) = b u / (J : ℝ) + b u' / (J : ℝ) := add_div _ _ _
    linarith
  -- Apply `hEeq_mono` and evaluate every marginal!
  have hmain := hEeq_mono hpt
  -- LHS marginal:
  have hlhs_eq :
      Eeq (fun lam _ _ _ => ∑ j : Fin N, if posLab lam (i_bij j) = negLab lam j then (0 : ℝ) else 1) =
        𝔼 u, ∑ j : Fin N, if posLab (Λ u) (i_bij j) = negLab (Λ u) j then (0 : ℝ) else 1 := by
    have hcongr :
        Eeq (fun lam _ _ _ => ∑ j : Fin N, if posLab lam (i_bij j) = negLab lam j then (0 : ℝ) else 1) =
        Eeq (fun _ _ u _ => ∑ j : Fin N, if posLab (Λ u) (i_bij j) = negLab (Λ u) j then (0 : ℝ) else 1) := by
      unfold Eeq
      refine sum_congr rfl fun lam _ => congrArg _ (expect_congr rfl fun v _ =>
        sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_)
      by_cases hu : Λ u = lam
      · dsimp only
        rw [hu]
      · simp [q, hu]
    rw [hcongr, hEeq_fst]
    refine expect_congr rfl fun u _ => ?_
    rw [← sum_mul, hKrow u, one_mul]
  rw [hlhs_eq] at hmain
  -- RHS marginals:
  rw [hEeq_add, hEeq_add, hEeq_add, hEeq_add, hEeq_add] at hmain
  rw [hEeq_fst (fun u v => ((m : ℝ) + (w : ℝ)) * (hammingDist (S u) v : ℝ)),
    hEeq_snd (fun u' v' => ((m : ℝ) + (w : ℝ)) * (hammingDist (S u') v' : ℝ)),
    hEeq_fst (fun u _ => b u / (J : ℝ)),
    hEeq_snd (fun u' _ => b u' / (J : ℝ)),
    hEeq_fst (fun u v => (w : ℝ) * ∑ j : Fin N, if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1),
    hEeq_snd (fun u' v' => (w : ℝ) * ∑ j : Fin N, if R u' j = σ_bij j (v' (i_bij j)) then (0 : ℝ) else 1)]
    at hmain
  have hm1 : (𝔼 u, ∑ v, K u v * (((m : ℝ) + (w : ℝ)) * (hammingDist (S u) v : ℝ))) =
      ((m : ℝ) + (w : ℝ)) * (𝔼 u, ∑ v, K u v * (hammingDist (S u) v : ℝ)) := by
    simp_rw [mul_left_comm (K _ _), ← mul_sum, ← mul_expect]
  have hm2 : (𝔼 u, ∑ v, K u v * (b u / (J : ℝ))) = (𝔼 u, b u) / (J : ℝ) := by
    simp_rw [← sum_mul, hKrow, one_mul, ← expect_div]
  have hm3 : (𝔼 u, ∑ v, K u v * ((w : ℝ) * ∑ j : Fin N, if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1)) =
      (w : ℝ) * ∑ j : Fin N, 𝔼 u, ∑ v, K u v * (if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1) := by
    simp_rw [mul_left_comm (K _ _) (w : ℝ), ← mul_sum, ← mul_expect]
    congr 1
    simp_rw [mul_sum]
    have hswap : ∀ u, (∑ v : Word N, ∑ j : Fin N, K u v * (if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1)) =
        ∑ j : Fin N, ∑ v : Word N, K u v * (if R u j = σ_bij j (v (i_bij j)) then (0 : ℝ) else 1) :=
      fun u => Finset.sum_comm
    simp_rw [hswap]
    rw [← expect_sum_comm]
  rw [hm1, hm2, hm3] at hmain
  have hmw_nn : (0 : ℝ) ≤ (m : ℝ) + (w : ℝ) := by positivity
  have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hc1 := mul_le_mul_of_nonneg_left h_coup hmw_nn
  have hc3 := mul_le_mul_of_nonneg_left h_pred hw_nn
  have h2div : 2 * ((𝔼 u, b u) / (J : ℝ)) = 2 * (𝔼 u, b u) / (J : ℝ) := by ring
  linarith [hmain, hc1, hc3, h_budget, h2div]

end
end EqualLabelConverse

/-!
## Part 5: Explicit Dyadic Relay Channel, Computability, and Strictly Causal YES Zero-Error Code
-/

noncomputable section ConcreteChannel

open Finset BigOperators SubgroupTestValue

/-- Clocked subgroup test `T' = Relay.Clock.test T` (`g = T.nGen + 1 ≥ 1`). -/
abbrev clockTest (T : SubgroupTestData) : SubgroupTestData := Relay.Clock.test T

def paramG (T : SubgroupTestData) : ℕ := (clockTest T).nGen
def paramS (T : SubgroupTestData) : ℕ := IC.Registry.s (clockTest T)
def paramB (T : SubgroupTestData) : ℕ := IC.Registry.challengeWidth (clockTest T)
def paramL (T : SubgroupTestData) : ℕ := IC.Registry.cardLabel (clockTest T) (paramB T)
def paramSmallL (T : SubgroupTestData) : ℕ := paramL T
def paramW (T : SubgroupTestData) : ℕ := 4 * paramL T
def paramAlphaDen (T : SubgroupTestData) : ℕ := 64 * paramG T * paramS T
def paramTauDen (T : SubgroupTestData) : ℕ := 8 * paramW T * paramAlphaDen T
def paramRhoDen (T : SubgroupTestData) : ℕ := 2 ^ 64 * (paramTauDen T) ^ 2
def paramM (T : SubgroupTestData) : ℕ := (paramW T + 1) * paramRhoDen T
def paramZetaDen (T : SubgroupTestData) : ℕ := 8 * (paramM T + paramW T) * paramAlphaDen T
def paramJ (T : SubgroupTestData) : ℕ := 8 * (4 + paramSmallL T) * paramAlphaDen T
def paramP (T : SubgroupTestData) : ℕ := (1 + 2 * paramSmallL T) * (paramZetaDen T) ^ 2
def paramF (T : SubgroupTestData) : ℕ := paramJ T * (4 * paramM T + 2 * paramW T)
def paramH (T : SubgroupTestData) : ℕ := paramJ T * (paramM T + paramW T)
def paramK (T : SubgroupTestData) : ℕ := paramG T * paramP T
def paramCardR (T : SubgroupTestData) : ℕ := IC.Registry.cardR (clockTest T) (paramB T)

/-- Integer capacity benchmark `B(T) = b + g * P * (2 + h)`. -/
def benchB (T : SubgroupTestData) : ℕ := paramB T + paramK T * (2 + paramH T)

/-- Positive rational capacity-gap numerator `1` and denominator `(32 * s)^2`. -/
def epsNum (_T : SubgroupTestData) : ℕ := 1
def epsDen (T : SubgroupTestData) : ℕ := (32 * paramS T) ^ 2

theorem paramG_pos (T : SubgroupTestData) : 0 < paramG T := by
  unfold paramG clockTest Relay.Clock.test
  exact Nat.succ_pos _

theorem paramS_pos (T : SubgroupTestData) : 0 < paramS T :=
  IC.Registry.s_pos (clockTest T)

theorem paramB_pos (T : SubgroupTestData) : 0 < paramB T :=
  IC.Registry.challengeWidth_pos (clockTest T)

theorem paramL_ge_two (T : SubgroupTestData) : 2 ≤ paramL T :=
  IC.Registry.cardLabel_ge_two (clockTest T) (paramB T)

theorem paramL_pos (T : SubgroupTestData) : 0 < paramL T := by
  have := paramL_ge_two T; omega

theorem paramW_pos (T : SubgroupTestData) : 0 < paramW T :=
  Nat.mul_pos (by decide) (paramL_pos T)

theorem paramAlphaDen_pos (T : SubgroupTestData) : 0 < paramAlphaDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (paramG_pos T)) (paramS_pos T)

theorem paramTauDen_pos (T : SubgroupTestData) : 0 < paramTauDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (paramW_pos T)) (paramAlphaDen_pos T)

theorem paramRhoDen_pos (T : SubgroupTestData) : 0 < paramRhoDen T :=
  Nat.mul_pos (pow_pos (by decide) 64) (pow_pos (paramTauDen_pos T) 2)

theorem paramM_pos (T : SubgroupTestData) : 0 < paramM T :=
  Nat.mul_pos (Nat.succ_pos _) (paramRhoDen_pos T)

theorem paramZetaDen_pos (T : SubgroupTestData) : 0 < paramZetaDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (paramM_pos T) _)) (paramAlphaDen_pos T)

theorem paramJ_pos (T : SubgroupTestData) : 0 < paramJ T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (paramAlphaDen_pos T)

theorem paramP_pos (T : SubgroupTestData) : 0 < paramP T :=
  Nat.mul_pos (by omega) (pow_pos (paramZetaDen_pos T) 2)

theorem paramF_pos (T : SubgroupTestData) : 0 < paramF T :=
  Nat.mul_pos (paramJ_pos T) (Nat.add_pos_left (Nat.mul_pos (by decide) (paramM_pos T)) _)

theorem paramH_pos (T : SubgroupTestData) : 0 < paramH T :=
  Nat.mul_pos (paramJ_pos T) (Nat.add_pos_left (paramM_pos T) _)

theorem paramK_pos (T : SubgroupTestData) : 0 < paramK T :=
  Nat.mul_pos (paramG_pos T) (paramP_pos T)

theorem paramCardR_pos (T : SubgroupTestData) : 0 < paramCardR T :=
  IC.Registry.cardR_pos (clockTest T) (paramB T)

theorem epsNum_pos (_T : SubgroupTestData) : 0 < epsNum _T := Nat.one_pos

theorem epsDen_pos (T : SubgroupTestData) : 0 < epsDen T :=
  pow_pos (Nat.mul_pos (by decide) (paramS_pos T)) 2

/-! ### `Primrec` witnesses for all closed-form parameters -/

theorem primrec_clockTest : Primrec clockTest := Relay.Clock.primrec_test

theorem primrec_paramG : Primrec paramG := by
  have h : paramG = fun T => T.nGen + 1 := rfl
  rw [h]
  exact Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.of_equiv (e := SubgroupTestData.equivTuple))) (Primrec.const 1)

theorem primrec_paramS : Primrec paramS :=
  IC.Registry.primrec_s.comp primrec_clockTest

theorem primrec_paramB : Primrec paramB :=
  IC.Registry.primrec_challengeWidth.comp primrec_clockTest

theorem primrec_paramL : Primrec paramL :=
  IC.Registry.primrec_cardLabel.comp primrec_clockTest primrec_paramB

theorem primrec_paramSmallL : Primrec paramSmallL := primrec_paramL

theorem primrec_paramW : Primrec paramW :=
  Primrec.nat_mul.comp (Primrec.const 4) primrec_paramL

theorem primrec_paramAlphaDen : Primrec paramAlphaDen :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 64) primrec_paramG) primrec_paramS

theorem primrec_paramTauDen : Primrec paramTauDen :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) primrec_paramW) primrec_paramAlphaDen

theorem primrec_paramRhoDen : Primrec paramRhoDen :=
  (Primrec.nat_mul.comp (Primrec.const (2 ^ 64))
    (Primrec.nat_mul.comp primrec_paramTauDen primrec_paramTauDen)).of_eq fun T => by
    simp [paramRhoDen, sq]

theorem primrec_paramM : Primrec paramM :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp primrec_paramW (Primrec.const 1)) primrec_paramRhoDen

theorem primrec_paramZetaDen : Primrec paramZetaDen :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp primrec_paramM primrec_paramW))
    primrec_paramAlphaDen

theorem primrec_paramJ : Primrec paramJ :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp (Primrec.const 4) primrec_paramSmallL))
    primrec_paramAlphaDen

theorem primrec_paramP : Primrec paramP :=
  (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) primrec_paramSmallL))
    (Primrec.nat_mul.comp primrec_paramZetaDen primrec_paramZetaDen)).of_eq fun T => by
    simp [paramP, sq]

theorem primrec_paramF : Primrec paramF :=
  Primrec.nat_mul.comp primrec_paramJ
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) primrec_paramM)
      (Primrec.nat_mul.comp (Primrec.const 2) primrec_paramW))

theorem primrec_paramH : Primrec paramH :=
  Primrec.nat_mul.comp primrec_paramJ (Primrec.nat_add.comp primrec_paramM primrec_paramW)

theorem primrec_paramK : Primrec paramK :=
  Primrec.nat_mul.comp primrec_paramG primrec_paramP

theorem primrec_paramCardR : Primrec paramCardR :=
  IC.Registry.primrec_cardR.comp primrec_clockTest primrec_paramB

theorem primrec_benchB : Primrec benchB :=
  Primrec.nat_add.comp primrec_paramB
    (Primrec.nat_mul.comp primrec_paramK (Primrec.nat_add.comp (Primrec.const 2) primrec_paramH))

theorem primrec_epsNum : Primrec epsNum := Primrec.const 1

theorem primrec_epsDen : Primrec epsDen :=
  FinEncodings.primrec_nat_pow.comp
    ((Primrec.nat_mul.comp (Primrec.const 32) primrec_paramS).pair (Primrec.const 2))

theorem computable_benchB : Computable benchB := primrec_benchB.to_comp
theorem computable_epsNum : Computable epsNum := primrec_epsNum.to_comp
theorem computable_epsDen : Computable epsDen := primrec_epsDen.to_comp

/-! ### Explicit computable encodings of `Slot`, `Pos`, `Table`, `Readout`, and single-use alphabets -/

def slotEquiv (m w J : ℕ) : Relay.Budget.Slot m w J ≃ Fin (J * (m + w)) where
  toFun
    | .inl k => ⟨k.val, by rw [Nat.mul_add]; omega⟩
    | .inr k => ⟨J * m + k.val, by rw [Nat.mul_add]; omega⟩
  invFun idx :=
    if h : idx.val < J * m then
      .inl ⟨idx.val, h⟩
    else
      .inr ⟨idx.val - J * m, by
        have hlt : idx.val < J * m + J * w := by simpa [Nat.mul_add] using idx.isLt
        omega⟩
  left_inv s := by
    cases s with
    | inl k => simp [k.isLt]
    | inr k =>
      have hnot : ¬ J * m + k.val < J * m := by omega
      simp [hnot]
  right_inv idx := by
    by_cases h : idx.val < J * m
    · simp [h]
    · ext; simp [h]; omega

def posEquiv (m w J : ℕ) : Relay.Budget.Pos m w J ≃ Fin (J * (4 * m + 2 * w)) where
  toFun
    | .inl (a, k) =>
        ⟨k.val + (J * m) * a.val, by
          have ha := a.isLt; have hk := k.isLt
          have hmul : J * (4 * m + 2 * w) = 4 * (J * m) + 2 * (J * w) := by ring
          nlinarith⟩
    | .inr (k, side) =>
        ⟨4 * (J * m) + 2 * k.val + (if side then 1 else 0), by
          have hk := k.isLt
          have hmul : J * (4 * m + 2 * w) = 4 * (J * m) + 2 * (J * w) := by ring
          split_ifs <;> nlinarith⟩
  invFun idx :=
    if h : idx.val < 4 * (J * m) then
      have hJm : 0 < J * m := by omega
      .inl (⟨idx.val / (J * m), Nat.div_lt_of_lt_mul (by linarith)⟩,
            ⟨idx.val % (J * m), Nat.mod_lt _ hJm⟩)
    else
      have hmul : J * (4 * m + 2 * w) = 4 * (J * m) + 2 * (J * w) := by ring
      have hlt : idx.val - 4 * (J * m) < 2 * (J * w) := by have := idx.isLt; omega
      .inr (⟨(idx.val - 4 * (J * m)) / 2, by omega⟩, decide ((idx.val - 4 * (J * m)) % 2 = 1))
  left_inv p := by
    cases p with
    | inl ak =>
      rcases ak with ⟨a, k⟩
      have ha := a.isLt; have hk := k.isLt
      have hlt : k.val + J * m * a.val < 4 * (J * m) := by nlinarith
      simp only [dite_eq_left hlt, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < J * m), Nat.div_eq_of_lt hk, zero_add]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    | inr ks =>
      rcases ks with ⟨k, side⟩
      have hnot : ¬ 4 * (J * m) + 2 * k.val + (if side then 1 else 0) < 4 * (J * m) := by omega
      simp only [dite_eq_right hnot, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      cases side
      · simp
      · simp; omega
  right_inv idx := by
    by_cases h : idx.val < 4 * (J * m)
    · have hJm : 0 < J * m := by omega
      simp only [dite_eq_left h]
      ext
      simp only
      have hdm := Nat.div_add_mod idx.val (J * m)
      linarith
    · simp only [dite_eq_right h]
      ext
      simp only
      have hmod : (idx.val - 4 * (J * m)) % 2 = 0 ∨ (idx.val - 4 * (J * m)) % 2 = 1 :=
        Nat.mod_two_eq_zero_or_one _
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Pure `ℕ`-arithmetic mirror of `Relay.Budget.position` under `slotEquiv` / `posEquiv`. -/
def positionNat (m _w J ell a sl : ℕ) : ℕ :=
  if sl < J * m then
    sl + (J * m) * a
  else
    let k := sl - J * m
    let side : Bool := if k < J * ell then (a == 1 || a == 3) else (a == 1 || a == 2)
    4 * (J * m) + 2 * k + if side then 1 else 0

theorem positionNat_eq (m w J ell : ℕ) (a : Fin 4) (s : Relay.Budget.Slot m w J) :
    positionNat m w J ell a.val (slotEquiv m w J s).val =
      (posEquiv m w J (Relay.Budget.position ell a s)).val := by
  have hs02 : (a.val == 1 || a.val == 3) = Relay.Budget.side02 a := by fin_cases a <;> rfl
  have hs03 : (a.val == 1 || a.val == 2) = Relay.Budget.side03 a := by fin_cases a <;> rfl
  cases s with
  | inl k =>
    simp [positionNat, slotEquiv, posEquiv, Relay.Budget.position, k.isLt]
  | inr k =>
    have hnot : ¬ J * m + k.val < J * m := by omega
    simp only [positionNat, slotEquiv, posEquiv, Relay.Budget.position, Relay.Budget.shared,
      Equiv.coe_fn_mk, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hs02, hs03]

theorem primrec_positionNat :
    Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      positionNat p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let pm := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1
  let pJ := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2
  let pell := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2
  let pa := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.2
  let psl := fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.2
  have hm : Primrec pm := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hJ : Primrec pJ := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hell : Primrec pell := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec pa := Primrec.snd.comp Primrec.fst
  have hsl : Primrec psl := Primrec.snd
  have hJm : Primrec (fun p => pJ p * pm p) := Primrec.nat_mul.comp hJ hm
  have hcond : PrimrecPred (fun p => psl p < pJ p * pm p) :=
    Primrec.nat_lt.comp hsl hJm
  have hthen : Primrec (fun p => psl p + (pJ p * pm p) * pa p) :=
    Primrec.nat_add.comp hsl (Primrec.nat_mul.comp hJm ha)
  have hk : Primrec (fun p => psl p - pJ p * pm p) := Primrec.nat_sub.comp hsl hJm
  have hJell : Primrec (fun p => pJ p * pell p) := Primrec.nat_mul.comp hJ hell
  have hs02 : PrimrecPred (fun p => pa p = 1 ∨ pa p = 3) :=
    (Primrec.eq.comp ha (Primrec.const 1)).or (Primrec.eq.comp ha (Primrec.const 3))
  have hs03 : PrimrecPred (fun p => pa p = 1 ∨ pa p = 2) :=
    (Primrec.eq.comp ha (Primrec.const 1)).or (Primrec.eq.comp ha (Primrec.const 2))
  have hbit : Primrec (fun p =>
      if psl p - pJ p * pm p < pJ p * pell p then
        (if pa p = 1 ∨ pa p = 3 then 1 else 0)
      else (if pa p = 1 ∨ pa p = 2 then 1 else 0)) :=
    Primrec.ite (Primrec.nat_lt.comp hk hJell)
      (Primrec.ite hs02 (Primrec.const 1) (Primrec.const 0))
      (Primrec.ite hs03 (Primrec.const 1) (Primrec.const 0))
  have helse : Primrec (fun p =>
      4 * (pJ p * pm p) + 2 * (psl p - pJ p * pm p) +
        if psl p - pJ p * pm p < pJ p * pell p then
          (if pa p = 1 ∨ pa p = 3 then 1 else 0)
        else (if pa p = 1 ∨ pa p = 2 then 1 else 0)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) hJm)
        (Primrec.nat_mul.comp (Primrec.const 2) hk))
      hbit
  have hmain := Primrec.ite hcond hthen helse
  refine hmain.of_eq fun p => ?_
  unfold positionNat
  dsimp only [pm, pJ, pell, pa, psl]
  by_cases h1 : p.2 < p.1.1.1.2 * p.1.1.1.1.1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.2 - p.1.1.1.2 * p.1.1.1.1.1 < p.1.1.1.2 * p.1.1.2
    · simp only [h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
    · simp only [h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]

/-- Single-use alphabet sizes for the explicit dyadic relay channel `relaySpecOfFA T`. -/
def chanA (T : SubgroupTestData) : ℕ :=
  (((2 ^ paramB T * paramCardR T) * 4 ^ paramK T) * 4 ^ paramK T) * 2 ^ (paramK T * paramH T)

def chanB (T : SubgroupTestData) : ℕ := 2 ^ (paramK T * paramF T)
def chanC (T : SubgroupTestData) : ℕ := 2 ^ (paramK T * paramF T)

def chanD (T : SubgroupTestData) : ℕ :=
  ((2 ^ paramB T * 4 ^ paramK T) * 2 ^ (paramK T * paramH T)) * 2 ^ (paramK T * paramH T)

theorem chanA_pos (T : SubgroupTestData) : 0 < chanA T := by
  unfold chanA
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
    (paramCardR_pos T)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)

theorem chanB_pos (T : SubgroupTestData) : 0 < chanB T := pow_pos (by decide) _
theorem chanC_pos (T : SubgroupTestData) : 0 < chanC T := pow_pos (by decide) _

theorem chanD_pos (T : SubgroupTestData) : 0 < chanD T := by
  unfold chanD
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
    (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)

theorem primrec_chanA : Primrec chanA :=
  (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Relay.Channel.primrec_nat_pow.comp (Primrec.const 2) primrec_paramB)
          primrec_paramCardR)
        (Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) primrec_paramK))
      (Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) primrec_paramK))
    (Relay.Channel.primrec_nat_pow.comp
      (Primrec.const 2) (Primrec.nat_mul.comp primrec_paramK primrec_paramH))).of_eq fun _ => rfl

theorem primrec_chanB : Primrec chanB :=
  (Relay.Channel.primrec_nat_pow.comp
    (Primrec.const 2) (Primrec.nat_mul.comp primrec_paramK primrec_paramF)).of_eq fun _ => rfl

theorem primrec_chanC : Primrec chanC := primrec_chanB

theorem primrec_chanD : Primrec chanD :=
  (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Relay.Channel.primrec_nat_pow.comp (Primrec.const 2) primrec_paramB)
        (Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) primrec_paramK))
      (Relay.Channel.primrec_nat_pow.comp
        (Primrec.const 2) (Primrec.nat_mul.comp primrec_paramK primrec_paramH)))
    (Relay.Channel.primrec_nat_pow.comp
      (Primrec.const 2) (Primrec.nat_mul.comp primrec_paramK primrec_paramH))).of_eq fun _ => rfl

/-- Flat bit-vector equivalences for a single channel use's word, tape, and readout. -/
def wordUnitEquiv (T : SubgroupTestData) : (Fin (paramK T) → Fin 4) ≃ Fin (4 ^ paramK T) :=
  FinEncodings.finFunEquiv 4 (by decide) (paramK T)

def tapeUnitEquiv (T : SubgroupTestData) :
    (Fin (paramK T) → Relay.Budget.Table (paramM T) (paramW T) (paramJ T)) ≃
      Fin (2 ^ (paramK T * paramF T)) :=
  (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.arrowCongr (posEquiv (paramM T) (paramW T) (paramJ T)) FinEncodings.boolEquivFin2)).trans
    ((Equiv.curry _ _ _).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)).trans
        (FinEncodings.finFunEquiv 2 (by decide) (paramK T * paramF T))))

def readoutUnitEquiv (T : SubgroupTestData) :
    (Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool) ≃
      Fin (2 ^ (paramK T * paramH T)) :=
  (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.arrowCongr (slotEquiv (paramM T) (paramW T) (paramJ T)) FinEncodings.boolEquivFin2)).trans
    ((Equiv.curry _ _ _).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)).trans
        (FinEncodings.finFunEquiv 2 (by decide) (paramK T * paramH T))))

/-- Single-use source-input encoding `(z, rReg, sVec, rVec, uVec) ≃ Fin (chanA T)`. -/
abbrev SrcTuple (T : SubgroupTestData) :=
  ((((IC.Registry.Challenge (paramB T) × IC.Registry.R (clockTest T) (paramB T)) ×
      (Fin (paramK T) → Fin 4)) ×
      (Fin (paramK T) → Fin 4)) ×
      (Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool))

def srcEquiv (T : SubgroupTestData) : SrcTuple T ≃ Fin (chanA T) :=
  let e1 := Equiv.prodCongr (Equiv.refl (IC.Registry.Challenge (paramB T)))
      (Equiv.refl (IC.Registry.R (clockTest T) (paramB T)))
  let e2 := Equiv.prodCongr (e1.trans finProdFinEquiv) (wordUnitEquiv T)
  let e3 := Equiv.prodCongr (e2.trans finProdFinEquiv) (wordUnitEquiv T)
  let e4 := Equiv.prodCongr (e3.trans finProdFinEquiv) (readoutUnitEquiv T)
  e4.trans finProdFinEquiv

/-- Single-use destination-output encoding `(z, sVec, dRead, aMasked) ≃ Fin (chanD T)`. -/
abbrev DestTuple (T : SubgroupTestData) :=
  (((IC.Registry.Challenge (paramB T) × (Fin (paramK T) → Fin 4)) ×
      (Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool)) ×
      (Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool))

def destUnitEquiv (T : SubgroupTestData) : DestTuple T ≃ Fin (chanD T) :=
  let e1 := Equiv.prodCongr (Equiv.refl (IC.Registry.Challenge (paramB T))) (wordUnitEquiv T)
  let e2 := Equiv.prodCongr (e1.trans finProdFinEquiv) (readoutUnitEquiv T)
  let e3 := Equiv.prodCongr (e2.trans finProdFinEquiv) (readoutUnitEquiv T)
  e3.trans finProdFinEquiv

/-- Generator index `a : Fin (clockTest T).nGen` of a replicated port `k : Fin (paramK T)`. -/
abbrev portGen (T : SubgroupTestData) (k : Fin (paramK T)) : Fin (clockTest T).nGen :=
  (finProdFinEquiv (m := paramG T) (n := paramP T) |>.symm k).1

/-- Structured destination readout map on one channel use. -/
def destOutStruct (T : SubgroupTestData) (src : SrcTuple T)
    (tRel tFresh : Fin (paramK T) → Relay.Budget.Table (paramM T) (paramW T) (paramJ T)) :
    DestTuple T :=
  let z := src.1.1.1.1
  let rReg := src.1.1.1.2
  let sVec := src.1.1.2
  let rVec := src.1.2
  let uVec := src.2
  let dRead : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool :=
    fun k =>
      Relay.Budget.probe
        ((IC.Registry.label z rReg (portGen T k) true).val + 1)
        (rVec k) (tRel k)
  let aMasked : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool :=
    fun k sl =>
      xor (uVec k sl)
        (Relay.Budget.probe
          ((IC.Registry.label z rReg (portGen T k) false).val + 1)
          (sVec k) (tFresh k) sl)
  (((z, sVec), dRead), aMasked)

/-- The explicit dyadic relay channel specification for a subgroup test `T`. -/
def relaySpecOfFA (T : SubgroupTestData) : DyadicRelaySpec where
  a := chanA T
  b := chanB T
  c := chanC T
  d := chanD T
  a_pos := chanA_pos T
  b_pos := chanB_pos T
  c_pos := chanC_pos T
  d_pos := chanD_pos T
  destOut x u r :=
    destUnitEquiv T (destOutStruct T ((srcEquiv T).symm x)
      ((tapeUnitEquiv T).symm u) ((tapeUnitEquiv T).symm r))

/-- Explicit dyadic relay channel associated to a K2 subgroup test `T`. -/
def relayChannelOfFA (T : SubgroupTestData) : RationalRelayChannel :=
  (relaySpecOfFA T).toChannel

/-! ### `Primrec` mirror `destOutNat` and `Computable relayChannelOfFA` -/

/-- Pure `ℕ` evaluation of the `dRead` readout component. -/
def destDReadNat (T : SubgroupTestData) (z rReg rVec u : ℕ) : ℕ :=
  FinEncodings.sumBasePow (fun _ => 2) (fun _ => paramK T * paramH T) (fun _ idx =>
    let k := idx / paramH T
    let sl := idx % paramH T
    let gen := k / paramP T
    let negLab := IC.Registry.rawLabel (clockTest T) (paramB T) z rReg gen true + 1
    let rSym := (rVec / 4 ^ k) % 4
    let pos := positionNat (paramM T) (paramW T) (paramJ T) negLab rSym sl
    (u / 2 ^ (k * paramF T + pos)) % 2) ()

/-- Pure `ℕ` evaluation of the `aMasked` readout component. -/
def destAMaskedNat (T : SubgroupTestData) (z rReg sVec uVec r : ℕ) : ℕ :=
  FinEncodings.sumBasePow (fun _ => 2) (fun _ => paramK T * paramH T) (fun _ idx =>
    let k := idx / paramH T
    let sl := idx % paramH T
    let gen := k / paramP T
    let posLab := IC.Registry.rawLabel (clockTest T) (paramB T) z rReg gen false + 1
    let sSym := (sVec / 4 ^ k) % 4
    let pos := positionNat (paramM T) (paramW T) (paramJ T) posLab sSym sl
    let pBit := (r / 2 ^ (k * paramF T + pos)) % 2
    let uBit := (uVec / 2 ^ idx) % 2
    if uBit = pBit then 0 else 1) ()

/-- Pure `ℕ`-arithmetic evaluation of `(relaySpecOfFA T).destOut`, proved `Primrec`. -/
def destOutNat (T : SubgroupTestData) (x u r : ℕ) : ℕ :=
  let p2Kh := 2 ^ (paramK T * paramH T)
  let p4K := 4 ^ paramK T
  let cR := paramCardR T
  let uVec := x % p2Kh
  let q1 := x / p2Kh
  let rVec := q1 % p4K
  let q2 := q1 / p4K
  let sVec := q2 % p4K
  let q3 := q2 / p4K
  let rReg := q3 % cR
  let z := q3 / cR
  let dRead := destDReadNat T z rReg rVec u
  let aMasked := destAMaskedNat T z rReg sVec uVec r
  p2Kh * (p2Kh * (p4K * z + sVec) + dRead) + aMasked

private theorem finProdFinEquiv_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).val = n * a.val + b.val := by
  simp [finProdFinEquiv, add_comm]

private theorem finProdFinEquiv_symm_fst_val {m n : ℕ} (k : Fin (m * n)) :
    (finProdFinEquiv.symm k).1.val = k.val / n := by
  simp [finProdFinEquiv]

private theorem finProdFinEquiv_symm_snd_val {m n : ℕ} (k : Fin (m * n)) :
    (finProdFinEquiv.symm k).2.val = k.val % n := by
  simp [finProdFinEquiv]

private theorem tapeUnitEquiv_symm_apply (T : SubgroupTestData)
    (u : Fin (2 ^ (paramK T * paramF T)))
    (k : Fin (paramK T)) (p : Relay.Budget.Pos (paramM T) (paramW T) (paramJ T)) :
    (FinEncodings.boolEquivFin2 (((tapeUnitEquiv T).symm u) k p)).val =
      (u.val / 2 ^ (k.val * paramF T + (posEquiv (paramM T) (paramW T) (paramJ T) p).val)) % 2 := by
  have hlhs : FinEncodings.boolEquivFin2 (((tapeUnitEquiv T).symm u) k p) =
      (FinEncodings.finFunEquiv 2 (by decide) (paramK T * paramF T)).symm u
        (finProdFinEquiv (k, posEquiv (paramM T) (paramW T) (paramJ T) p)) :=
    FinEncodings.boolEquivFin2.apply_symm_apply _
  rw [hlhs]
  have hval := FinEncodings.finFunEquiv_symm_apply 2 (by decide) (paramK T * paramF T) u
    (finProdFinEquiv (k, posEquiv (paramM T) (paramW T) (paramJ T) p))
  unfold FinEncodings.getDigit at hval
  have hidx : (finProdFinEquiv (k, posEquiv (paramM T) (paramW T) (paramJ T) p)).val =
      k.val * paramF T + (posEquiv (paramM T) (paramW T) (paramJ T) p).val := by
    rw [finProdFinEquiv_val, mul_comm]; rfl
  rw [← hidx]
  exact congrArg Fin.val hval

private theorem readoutUnitEquiv_symm_apply (T : SubgroupTestData)
    (u : Fin (2 ^ (paramK T * paramH T)))
    (k : Fin (paramK T)) (s : Relay.Budget.Slot (paramM T) (paramW T) (paramJ T)) :
    (FinEncodings.boolEquivFin2 (((readoutUnitEquiv T).symm u) k s)).val =
      (u.val / 2 ^ (k.val * paramH T + (slotEquiv (paramM T) (paramW T) (paramJ T) s).val)) % 2 := by
  have hlhs : FinEncodings.boolEquivFin2 (((readoutUnitEquiv T).symm u) k s) =
      (FinEncodings.finFunEquiv 2 (by decide) (paramK T * paramH T)).symm u
        (finProdFinEquiv (k, slotEquiv (paramM T) (paramW T) (paramJ T) s)) :=
    FinEncodings.boolEquivFin2.apply_symm_apply _
  rw [hlhs]
  have hval := FinEncodings.finFunEquiv_symm_apply 2 (by decide) (paramK T * paramH T) u
    (finProdFinEquiv (k, slotEquiv (paramM T) (paramW T) (paramJ T) s))
  unfold FinEncodings.getDigit at hval
  have hidx : (finProdFinEquiv (k, slotEquiv (paramM T) (paramW T) (paramJ T) s)).val =
      k.val * paramH T + (slotEquiv (paramM T) (paramW T) (paramJ T) s).val := by
    rw [finProdFinEquiv_val, mul_comm]; rfl
  rw [← hidx]
  exact congrArg Fin.val hval

private theorem readoutUnitEquiv_val (T : SubgroupTestData)
    (f : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool) :
    (readoutUnitEquiv T f).val =
      FinEncodings.sumBasePow (fun _ => 2) (fun _ => paramK T * paramH T)
        (fun _ idx =>
          if hlt : idx < paramK T * paramH T then
            (FinEncodings.boolEquivFin2
              (f ⟨idx / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr hlt⟩
                ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm
                  ⟨idx % paramH T, Nat.mod_lt _ (paramH_pos T)⟩))).val
          else 0) () := by
  let g : Fin (paramK T * paramH T) → Fin 2 := fun idx =>
    let p := finProdFinEquiv (m := paramK T) (n := paramH T) |>.symm idx
    FinEncodings.boolEquivFin2 (f p.1 ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm p.2))
  have hread : readoutUnitEquiv T f = FinEncodings.finFunEquiv 2 (by decide) (paramK T * paramH T) g := rfl
  rw [hread, FinEncodings.finFunEquiv_val_eq_sumBasePow,
    FinEncodings.sumBasePow_eq_sum, FinEncodings.sumBasePow_eq_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hlt : idx.val < paramK T * paramH T := idx.isLt
  rw [dite_eq_left hlt, dite_eq_left hlt]
  refine congrArg₂ (· * ·) ?_ rfl
  dsimp only [g]
  have hfst : (finProdFinEquiv (m := paramK T) (n := paramH T) |>.symm idx).1 =
      ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr hlt⟩ := by
    ext; exact finProdFinEquiv_symm_fst_val idx
  have hsnd : (finProdFinEquiv (m := paramK T) (n := paramH T) |>.symm idx).2 =
      ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩ := by
    ext; exact finProdFinEquiv_symm_snd_val idx
  rw [hfst, hsnd]
  rfl

private theorem wordUnitEquiv_apply_val (T : SubgroupTestData)
    (v : Fin (paramK T) → Fin 4) (k : Fin (paramK T)) :
    (v k).val = ((wordUnitEquiv T v).val / 4 ^ k.val) % 4 := by
  have h := FinEncodings.finFunEquiv_symm_apply 4 (by decide) (paramK T)
    (wordUnitEquiv T v) k
  change ((wordUnitEquiv T).symm (wordUnitEquiv T v) k) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact congrArg Fin.val h

private theorem slotEquiv_apply_symm_val (m w J : ℕ) (x : Fin (J * (m + w))) :
    (slotEquiv m w J ((slotEquiv m w J).symm x)).val = x.val :=
  congrArg Fin.val ((slotEquiv m w J).apply_symm_apply x)

private theorem label_val_eq (T : SubgroupTestData)
    (z : IC.Registry.Challenge (paramB T)) (rReg : IC.Registry.R (clockTest T) (paramB T))
    (k : Fin (paramK T)) (neg : Bool) :
    (IC.Registry.label z rReg (portGen T k) neg).val =
      IC.Registry.rawLabel (clockTest T) (paramB T) z.val rReg.val (k.val / paramP T) neg := by
  have h1 : (IC.Registry.label z rReg (portGen T k) neg).val =
      IC.Registry.rawLabel (clockTest T) (paramB T) z.val rReg.val (portGen T k).val neg := rfl
  have hgen : (portGen T k).val = k.val / paramP T :=
    finProdFinEquiv_symm_fst_val (m := paramG T) (n := paramP T) k
  rw [h1, hgen]

private theorem bool_xor_fin2_eq (b1 b2 : Bool) {uBit pBit : ℕ}
    (hu : (FinEncodings.boolEquivFin2 b1).val = uBit)
    (hp : (FinEncodings.boolEquivFin2 b2).val = pBit) :
    (FinEncodings.boolEquivFin2 (xor b1 b2)).val = if uBit = pBit then 0 else 1 := by
  subst hu; subst hp
  cases b1 <;> cases b2 <;> rfl

private theorem probe_bit_eq (T : SubgroupTestData)
    (u : Fin (2 ^ (paramK T * paramF T))) (k : Fin (paramK T))
    (ell : ℕ) (a : Fin 4) (sl : Relay.Budget.Slot (paramM T) (paramW T) (paramJ T)) :
    (FinEncodings.boolEquivFin2
      (Relay.Budget.probe ell a ((tapeUnitEquiv T).symm u k) sl)).val =
      (u.val / 2 ^ (k.val * paramF T +
        positionNat (paramM T) (paramW T) (paramJ T) ell a.val
          (slotEquiv (paramM T) (paramW T) (paramJ T) sl).val)) % 2 := by
  rw [Relay.Budget.probe, tapeUnitEquiv_symm_apply, ← positionNat_eq]

private theorem readout_bit_eq (T : SubgroupTestData)
    (uVec : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool)
    (k : Fin (paramK T)) (sl : Relay.Budget.Slot (paramM T) (paramW T) (paramJ T)) :
    (FinEncodings.boolEquivFin2 (uVec k sl)).val =
      ((readoutUnitEquiv T uVec).val /
        2 ^ (k.val * paramH T + (slotEquiv (paramM T) (paramW T) (paramJ T) sl).val)) % 2 := by
  have h1 : ((readoutUnitEquiv T).symm (readoutUnitEquiv T uVec)) k sl = uVec k sl :=
    congrFun (congrFun ((readoutUnitEquiv T).symm_apply_apply uVec) k) sl
  rw [← h1, readoutUnitEquiv_symm_apply]

private theorem destDRead_val_eq (T : SubgroupTestData)
    (z : IC.Registry.Challenge (paramB T)) (rReg : IC.Registry.R (clockTest T) (paramB T))
    (rVec : Fin (paramK T) → Fin 4) (u : Fin (chanB T)) :
    (readoutUnitEquiv T (fun k =>
      Relay.Budget.probe
        ((IC.Registry.label z rReg (portGen T k) true).val + 1)
        (rVec k) ((tapeUnitEquiv T).symm u k))).val =
      destDReadNat T z.val rReg.val (wordUnitEquiv T rVec).val u.val := by
  unfold destDReadNat
  rw [readoutUnitEquiv_val, FinEncodings.sumBasePow_eq_sum, FinEncodings.sumBasePow_eq_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hlt : idx.val < paramK T * paramH T := idx.isLt
  rw [dite_eq_left hlt]
  refine congrArg₂ (· * ·) ?_ rfl
  let kFin : Fin (paramK T) := ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr hlt⟩
  let slFin : Fin (paramJ T * (paramM T + paramW T)) := ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩
  let u' : Fin (2 ^ (paramK T * paramF T)) := u
  have hbit := probe_bit_eq T u' kFin
    ((IC.Registry.label z rReg (portGen T kFin) true).val + 1)
    (rVec kFin) ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm slFin)
  rw [label_val_eq, wordUnitEquiv_apply_val, slotEquiv_apply_symm_val] at hbit
  exact hbit

private theorem destAMasked_uBit_eq (T : SubgroupTestData)
    (uVec : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool)
    (idx : Fin (paramK T * paramH T)) :
    (FinEncodings.boolEquivFin2
      (uVec ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩
        ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm
          ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩))).val =
      ((readoutUnitEquiv T uVec).val / 2 ^ idx.val) % 2 := by
  let kFin : Fin (paramK T) := ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩
  let slFin : Fin (paramJ T * (paramM T + paramW T)) := ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩
  have hu := readout_bit_eq T uVec kFin ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm slFin)
  rw [slotEquiv_apply_symm_val] at hu
  have hidx : kFin.val * paramH T + slFin.val = idx.val := by
    change idx.val / paramH T * paramH T + idx.val % paramH T = idx.val
    rw [mul_comm, Nat.div_add_mod]
  rwa [hidx] at hu

private theorem destAMasked_pBit_eq (T : SubgroupTestData)
    (z : IC.Registry.Challenge (paramB T)) (rReg : IC.Registry.R (clockTest T) (paramB T))
    (sVec : Fin (paramK T) → Fin 4) (r : Fin (chanC T))
    (idx : Fin (paramK T * paramH T)) :
    (FinEncodings.boolEquivFin2
      (Relay.Budget.probe
        ((IC.Registry.label z rReg
          (portGen T ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩)
          false).val + 1)
        (sVec ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩)
        ((tapeUnitEquiv T).symm r
          ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩)
        ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm
          ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩))).val =
      (r.val / 2 ^ (idx.val / paramH T * paramF T +
        positionNat (paramM T) (paramW T) (paramJ T)
          (IC.Registry.rawLabel (clockTest T) (paramB T) z.val rReg.val
            (idx.val / paramH T / paramP T) false + 1)
          (((wordUnitEquiv T sVec).val / 4 ^ (idx.val / paramH T)) % 4)
          (idx.val % paramH T))) % 2 := by
  let kFin : Fin (paramK T) := ⟨idx.val / paramH T, (Nat.div_lt_iff_lt_mul (paramH_pos T)).mpr idx.isLt⟩
  let slFin : Fin (paramJ T * (paramM T + paramW T)) := ⟨idx.val % paramH T, Nat.mod_lt _ (paramH_pos T)⟩
  let r' : Fin (2 ^ (paramK T * paramF T)) := r
  have hp := probe_bit_eq T r' kFin
    ((IC.Registry.label z rReg (portGen T kFin) false).val + 1)
    (sVec kFin) ((slotEquiv (paramM T) (paramW T) (paramJ T)).symm slFin)
  rw [label_val_eq, wordUnitEquiv_apply_val, slotEquiv_apply_symm_val] at hp
  exact hp

private theorem destAMasked_val_eq (T : SubgroupTestData)
    (z : IC.Registry.Challenge (paramB T)) (rReg : IC.Registry.R (clockTest T) (paramB T))
    (sVec : Fin (paramK T) → Fin 4)
    (uVec : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool)
    (r : Fin (chanC T)) :
    (readoutUnitEquiv T (fun k sl =>
      xor (uVec k sl)
        (Relay.Budget.probe
          ((IC.Registry.label z rReg (portGen T k) false).val + 1)
          (sVec k) ((tapeUnitEquiv T).symm r k) sl))).val =
      destAMaskedNat T z.val rReg.val (wordUnitEquiv T sVec).val (readoutUnitEquiv T uVec).val r.val := by
  unfold destAMaskedNat
  rw [readoutUnitEquiv_val, FinEncodings.sumBasePow_eq_sum, FinEncodings.sumBasePow_eq_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [dite_eq_left idx.isLt]
  refine congrArg₂ (· * ·) ?_ rfl
  exact bool_xor_fin2_eq _ _
    (destAMasked_uBit_eq T uVec idx)
    (destAMasked_pBit_eq T z rReg sVec r idx)

theorem destOut_val_eq (T : SubgroupTestData)
    (x : Fin (chanA T)) (u : Fin (chanB T)) (r : Fin (chanC T)) :
    ((relaySpecOfFA T).destOut x u r).val = destOutNat T x.val u.val r.val := by
  rcases hsrc : (srcEquiv T).symm x with ⟨⟨⟨⟨z, rReg⟩, sVec⟩, rVec⟩, uVec⟩
  have hx_eq : x = srcEquiv T ((((z, rReg), sVec), rVec), uVec) := by
    rw [← hsrc, Equiv.apply_symm_apply]
  let p2Kh := 2 ^ (paramK T * paramH T)
  let p4K := 4 ^ paramK T
  let cR := paramCardR T
  have hx_val : x.val = p2Kh * (finProdFinEquiv (finProdFinEquiv
      (finProdFinEquiv (z, rReg), wordUnitEquiv T sVec), wordUnitEquiv T rVec)).val +
      (readoutUnitEquiv T uVec).val := by
    conv_lhs => rw [hx_eq]
    exact finProdFinEquiv_val _ _
  have hu_val : (readoutUnitEquiv T uVec).val = x.val % p2Kh := by
    rw [hx_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (readoutUnitEquiv T uVec).isLt]
  have hq1_val : x.val / p2Kh = (finProdFinEquiv (finProdFinEquiv
      (finProdFinEquiv (z, rReg), wordUnitEquiv T sVec), wordUnitEquiv T rVec)).val := by
    rw [hx_val, Nat.mul_add_div (pow_pos (by decide) _),
      Nat.div_eq_of_lt (readoutUnitEquiv T uVec).isLt, add_zero]
  have hrVec_val : (wordUnitEquiv T rVec).val = (x.val / p2Kh) % p4K := by
    rw [hq1_val, finProdFinEquiv_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (wordUnitEquiv T rVec).isLt]
  have hq2_val : (x.val / p2Kh) / p4K =
      (finProdFinEquiv (finProdFinEquiv (z, rReg), wordUnitEquiv T sVec)).val := by
    rw [hq1_val, finProdFinEquiv_val, Nat.mul_add_div (pow_pos (by decide) _),
      Nat.div_eq_of_lt (wordUnitEquiv T rVec).isLt, add_zero]
  have hsVec_val : (wordUnitEquiv T sVec).val = ((x.val / p2Kh) / p4K) % p4K := by
    rw [hq2_val, finProdFinEquiv_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (wordUnitEquiv T sVec).isLt]
  have hq3_val : ((x.val / p2Kh) / p4K) / p4K = (finProdFinEquiv (z, rReg)).val := by
    rw [hq2_val, finProdFinEquiv_val, Nat.mul_add_div (pow_pos (by decide) _),
      Nat.div_eq_of_lt (wordUnitEquiv T sVec).isLt, add_zero]
  have hrReg_val : rReg.val = (((x.val / p2Kh) / p4K) / p4K) % cR := by
    rw [hq3_val, finProdFinEquiv_val]
    change rReg.val = (cR * z.val + rReg.val) % cR
    rw [Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt rReg.isLt).symm
  have hz_val : z.val = (((x.val / p2Kh) / p4K) / p4K) / cR := by
    rw [hq3_val, finProdFinEquiv_val]
    change z.val = (cR * z.val + rReg.val) / cR
    rw [Nat.mul_add_div (paramCardR_pos T)]
    have h0 : rReg.val / cR = 0 := Nat.div_eq_of_lt rReg.isLt
    rw [h0, add_zero]
  have hdest_unpack :
      ((relaySpecOfFA T).destOut x u r).val =
        p2Kh * (p2Kh * (p4K * z.val + (wordUnitEquiv T sVec).val) +
          (readoutUnitEquiv T (fun k =>
            Relay.Budget.probe
              ((IC.Registry.label z rReg (portGen T k) true).val + 1)
              (rVec k) ((tapeUnitEquiv T).symm u k))).val) +
        (readoutUnitEquiv T (fun k sl =>
          xor (uVec k sl)
            (Relay.Budget.probe
              ((IC.Registry.label z rReg (portGen T k) false).val + 1)
              (sVec k) ((tapeUnitEquiv T).symm r k) sl))).val := by
    change (destUnitEquiv T (destOutStruct T ((srcEquiv T).symm x)
      ((tapeUnitEquiv T).symm u) ((tapeUnitEquiv T).symm r))).val = _
    rw [hsrc]
    change (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (z, wordUnitEquiv T sVec),
      readoutUnitEquiv T _), readoutUnitEquiv T _)).val = _
    rw [finProdFinEquiv_val, finProdFinEquiv_val, finProdFinEquiv_val]
  rw [hdest_unpack, destDRead_val_eq, destAMasked_val_eq,
    hu_val, hrVec_val, hsVec_val, hrReg_val, hz_val]
  rfl

private theorem primrec_destDReadNat :
    Primrec (fun p : SubgroupTestData × (ℕ × ℕ × ℕ × ℕ) =>
      destDReadNat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let A := SubgroupTestData × (ℕ × ℕ × ℕ × ℕ)
  have hT : Primrec (fun p : A => p.1) := Primrec.fst
  have hz : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hrReg : Primrec (fun p : A => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hrVec : Primrec (fun p : A => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hu : Primrec (fun p : A => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hT' : Primrec (fun p : A => clockTest p.1) := primrec_clockTest.comp hT
  have hb : Primrec (fun p : A => paramB p.1) := primrec_paramB.comp hT
  have hK : Primrec (fun p : A => paramK p.1) := primrec_paramK.comp hT
  have hm : Primrec (fun p : A => paramM p.1) := primrec_paramM.comp hT
  have hw : Primrec (fun p : A => paramW p.1) := primrec_paramW.comp hT
  have hJ : Primrec (fun p : A => paramJ p.1) := primrec_paramJ.comp hT
  have hF : Primrec (fun p : A => paramF p.1) := primrec_paramF.comp hT
  have hh : Primrec (fun p : A => paramH p.1) := primrec_paramH.comp hT
  have hP : Primrec (fun p : A => paramP p.1) := primrec_paramP.comp hT
  have hKh : Primrec (fun p : A => paramK p.1 * paramH p.1) := Primrec.nat_mul.comp hK hh
  have hk : Primrec (fun q : A × ℕ => q.2 / paramH q.1.1) :=
    Primrec.nat_div.comp Primrec.snd (hh.comp Primrec.fst)
  have hsl : Primrec (fun q : A × ℕ => q.2 % paramH q.1.1) :=
    Primrec.nat_mod.comp Primrec.snd (hh.comp Primrec.fst)
  have hgen : Primrec (fun q : A × ℕ => q.2 / paramH q.1.1 / paramP q.1.1) :=
    Primrec.nat_div.comp hk (hP.comp Primrec.fst)
  have hnegLab : Primrec (fun q : A × ℕ =>
      IC.Registry.rawLabel (clockTest q.1.1) (paramB q.1.1) q.1.2.1 q.1.2.2.1
        (q.2 / paramH q.1.1 / paramP q.1.1) true + 1) :=
    Primrec.nat_add.comp
      (IC.Registry.primrec_rawLabel true (hT'.comp Primrec.fst) (hb.comp Primrec.fst)
        (hz.comp Primrec.fst) (hrReg.comp Primrec.fst) hgen)
      (Primrec.const 1)
  have hrSym : Primrec (fun q : A × ℕ => (q.1.2.2.2.1 / 4 ^ (q.2 / paramH q.1.1)) % 4) :=
    Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hrVec.comp Primrec.fst)
        (Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) hk))
      (Primrec.const 4)
  have hpos := primrec_positionNat.comp
    ((((((hm.comp Primrec.fst).pair (hw.comp Primrec.fst)).pair (hJ.comp Primrec.fst)).pair
      hnegLab).pair hrSym).pair hsl)
  have hdig := Primrec.nat_mod.comp
    (Primrec.nat_div.comp (hu.comp Primrec.fst)
      (Relay.Channel.primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hk (hF.comp Primrec.fst)) hpos)))
    (Primrec.const 2)
  exact (FinEncodings.primrec_sumBasePow (Primrec.const 2) hKh hdig).of_eq fun _ => rfl

private theorem primrec_destAMaskedNat :
    Primrec (fun p : SubgroupTestData × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      destAMaskedNat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let A := SubgroupTestData × (ℕ × ℕ × ℕ × ℕ × ℕ)
  have hT : Primrec (fun p : A => p.1) := Primrec.fst
  have hz : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hrReg : Primrec (fun p : A => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hsVec : Primrec (fun p : A => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have huVec : Primrec (fun p : A => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hr : Primrec (fun p : A => p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hT' : Primrec (fun p : A => clockTest p.1) := primrec_clockTest.comp hT
  have hb : Primrec (fun p : A => paramB p.1) := primrec_paramB.comp hT
  have hK : Primrec (fun p : A => paramK p.1) := primrec_paramK.comp hT
  have hm : Primrec (fun p : A => paramM p.1) := primrec_paramM.comp hT
  have hw : Primrec (fun p : A => paramW p.1) := primrec_paramW.comp hT
  have hJ : Primrec (fun p : A => paramJ p.1) := primrec_paramJ.comp hT
  have hF : Primrec (fun p : A => paramF p.1) := primrec_paramF.comp hT
  have hh : Primrec (fun p : A => paramH p.1) := primrec_paramH.comp hT
  have hP : Primrec (fun p : A => paramP p.1) := primrec_paramP.comp hT
  have hKh : Primrec (fun p : A => paramK p.1 * paramH p.1) := Primrec.nat_mul.comp hK hh
  have hk : Primrec (fun q : A × ℕ => q.2 / paramH q.1.1) :=
    Primrec.nat_div.comp Primrec.snd (hh.comp Primrec.fst)
  have hsl : Primrec (fun q : A × ℕ => q.2 % paramH q.1.1) :=
    Primrec.nat_mod.comp Primrec.snd (hh.comp Primrec.fst)
  have hgen : Primrec (fun q : A × ℕ => q.2 / paramH q.1.1 / paramP q.1.1) :=
    Primrec.nat_div.comp hk (hP.comp Primrec.fst)
  have hposLab : Primrec (fun q : A × ℕ =>
      IC.Registry.rawLabel (clockTest q.1.1) (paramB q.1.1) q.1.2.1 q.1.2.2.1
        (q.2 / paramH q.1.1 / paramP q.1.1) false + 1) :=
    Primrec.nat_add.comp
      (IC.Registry.primrec_rawLabel false (hT'.comp Primrec.fst) (hb.comp Primrec.fst)
        (hz.comp Primrec.fst) (hrReg.comp Primrec.fst) hgen)
      (Primrec.const 1)
  have hsSym : Primrec (fun q : A × ℕ => (q.1.2.2.2.1 / 4 ^ (q.2 / paramH q.1.1)) % 4) :=
    Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hsVec.comp Primrec.fst)
        (Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) hk))
      (Primrec.const 4)
  have hpos := primrec_positionNat.comp
    ((((((hm.comp Primrec.fst).pair (hw.comp Primrec.fst)).pair (hJ.comp Primrec.fst)).pair
      hposLab).pair hsSym).pair hsl)
  have hpBit := Primrec.nat_mod.comp
    (Primrec.nat_div.comp (hr.comp Primrec.fst)
      (Relay.Channel.primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hk (hF.comp Primrec.fst)) hpos)))
    (Primrec.const 2)
  have huBit := Primrec.nat_mod.comp
    (Primrec.nat_div.comp (huVec.comp Primrec.fst)
      (Relay.Channel.primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
    (Primrec.const 2)
  have hdig := Primrec.ite (Primrec.eq.comp huBit hpBit) (Primrec.const 0) (Primrec.const 1)
  exact (FinEncodings.primrec_sumBasePow (Primrec.const 2) hKh hdig).of_eq fun _ => rfl

theorem primrec_destOutNat :
    Primrec (fun p : SubgroupTestData × (ℕ × ℕ × ℕ) =>
      destOutNat p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let A := SubgroupTestData × (ℕ × ℕ × ℕ)
  have hT : Primrec (fun p : A => p.1) := Primrec.fst
  have hx : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : A => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : A => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hK : Primrec (fun p : A => paramK p.1) := primrec_paramK.comp hT
  have hh : Primrec (fun p : A => paramH p.1) := primrec_paramH.comp hT
  have hcR : Primrec (fun p : A => paramCardR p.1) := primrec_paramCardR.comp hT
  have hp2Kh := Relay.Channel.primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp hK hh)
  have hp4K := Relay.Channel.primrec_nat_pow.comp (Primrec.const 4) hK
  have huVec := Primrec.nat_mod.comp hx hp2Kh
  have hq1 := Primrec.nat_div.comp hx hp2Kh
  have hrVec := Primrec.nat_mod.comp hq1 hp4K
  have hq2 := Primrec.nat_div.comp hq1 hp4K
  have hsVec := Primrec.nat_mod.comp hq2 hp4K
  have hq3 := Primrec.nat_div.comp hq2 hp4K
  have hrReg := Primrec.nat_mod.comp hq3 hcR
  have hz := Primrec.nat_div.comp hq3 hcR
  have hdRead := primrec_destDReadNat.comp (hT.pair (hz.pair (hrReg.pair (hrVec.pair hu))))
  have haMasked := primrec_destAMaskedNat.comp
    (hT.pair (hz.pair (hrReg.pair (hsVec.pair (huVec.pair hr)))))
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hp2Kh
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hp2Kh (Primrec.nat_add.comp (Primrec.nat_mul.comp hp4K hz) hsVec))
        hdRead))
    haMasked).of_eq fun _ => rfl

/-- The explicit dyadic relay channel map `T ↦ relayChannelOfFA T` is computable! -/
theorem computable_relayChannelOfFA : Computable relayChannelOfFA :=
  DyadicRelaySpec.computable_toChannel relaySpecOfFA destOutNat
    primrec_chanA primrec_chanB primrec_chanC primrec_chanD
    primrec_destOutNat (fun T x u r => (destOut_val_eq T x u r).symm)

/-! ### Section 5: `q`-layer strictly causal YES zero-error code (`C_0 ≥ B`) -/

private theorem layered_forward_ge_N {g q : ℕ} (σ : FiniteAction g) (hq : 0 < q)
    (a : Fin (g + 1)) (t : Fin (q * σ.N)) (ht : t.val < (q - 1) * σ.N) :
    σ.N ≤ ((Relay.Clock.layered σ hq).σ a t).val :=
  (Relay.Clock.layered_nonwrap_iff σ hq a t).mp ht

/-- For every `q ≥ 2`, a perfect finite action for `T` yields a strictly causal zero-error
block code on `relayChannelOfFA T` at blocklength `n = q * σ.N` of rate `B - g*P*h / q`. -/
theorem yes_code_q {T : SubgroupTestData} {σ : FiniteAction T.nGen}
    (hy : K2.FA.Perfect T σ) {q : ℕ} (hq : 2 ≤ q) :
    ((benchB T : ℝ) - ((paramK T * paramH T : ℕ) : ℝ) / (q : ℝ)) ∈
      relayZeroErrorRates (relayChannelOfFA T) := by
  have hq0 : 0 < q := by omega
  let T' := clockTest T
  let τ := Relay.Clock.layered σ hq0
  have hperf : K2.FA.Perfect T' τ := Relay.Clock.yes hy hq0
  let n := q * σ.N
  have hn_pos : 0 < n := Nat.mul_pos hq0 σ.N_pos
  let nNonwrap := (q - 1) * σ.N
  -- Structured message space: `(z : Fin n → Challenge b, s : Fin n → Fin K → Fin 4, u : Fin nNonwrap → Fin K → Slot → Bool)`.
  let Msg := (Fin n → IC.Registry.Challenge (paramB T)) ×
      (Fin n → Fin (paramK T) → Fin 4) ×
      (Fin nNonwrap → Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool)
  let M : ℕ := Fintype.card Msg
  have hM_card : M = 2 ^ (n * (paramB T + 2 * paramK T) + nNonwrap * (paramK T * paramH T)) := by
    simp only [M, Msg, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Relay.Budget.card_slot]
    have hH : paramJ T * (paramM T + paramW T) = paramH T := rfl
    rw [hH]
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact congrArg (2 ^ ·) (by ring)
  have hM_pos : 0 < M := by rw [hM_card]; positivity
  let msgEquiv : Msg ≃ Fin M := Fintype.equivFin Msg
  -- Choose honest registry tables for every challenge vector `z` via `IC.Registry.yes_model`.
  have hhon : ∀ z : Fin n → IC.Registry.Challenge (paramB T),
      ∃ r : Fin n → IC.Registry.R T' (paramB T),
        ∀ p : IC.Registry.Port T' n,
          IC.Registry.labels z r false p =
            IC.Registry.labels z r true (IC.Registry.modelMatching τ p) :=
    fun z => IC.Registry.yes_model (T := T') τ hperf (paramB T) z
  choose honestR honestR_ok using hhon
  -- Construct the strictly causal `RelayCode`!
  let C : RelayCode (relayChannelOfFA T) n M :=
    { enc := fun m t =>
        let msg := msgEquiv.symm m
        let z := msg.1
        let s := msg.2.1
        let u := msg.2.2
        let rReg := honestR z
        let rVec : Fin (paramK T) → Fin 4 := fun k =>
          s ((τ.σ (portGen T k)).symm t) k
        let uVec : Fin (paramK T) → Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool :=
          if ht : t.val < nNonwrap then u ⟨t.val, ht⟩ else fun _ _ => false
        srcEquiv T ((((z t, rReg t), s t), rVec), uVec)
      relay := fun t past =>
        tapeUnitEquiv T (fun k =>
          if ht : σ.N ≤ t.val then
            have hlt : ((τ.σ (portGen T k)).symm t).val < t.val :=
              Relay.Clock.layered_past σ hq0 (portGen T k) t ht
            ((tapeUnitEquiv T).symm (past ⟨((τ.σ (portGen T k)).symm t).val, hlt⟩)) k
          else
            fun _ => false)
      dec := fun y =>
        let out := fun t => (destUnitEquiv T).symm (y t)
        let zOut : Fin n → IC.Registry.Challenge (paramB T) := fun t => (out t).1.1.1
        let sOut : Fin n → Fin (paramK T) → Fin 4 := fun t => (out t).1.1.2
        let dOut : Fin n → Fin (paramK T) →
            Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool := fun t => (out t).1.2
        let aOut : Fin n → Fin (paramK T) →
            Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool := fun t => (out t).2
        let uOut : Fin nNonwrap → Fin (paramK T) →
            Relay.Budget.Slot (paramM T) (paramW T) (paramJ T) → Bool :=
          fun t k sl =>
            let tFull : Fin n := ⟨t.val, Nat.lt_of_lt_of_le t.isLt
              (Nat.mul_le_mul_right σ.N (Nat.sub_le q 1))⟩
            let tNext : Fin n := τ.σ (portGen T k) tFull
            xor (aOut tFull k sl) (dOut tNext k sl)
        msgEquiv (zOut, sOut, uOut) }
  -- Prove `C.ZeroError` via `DyadicRelaySpec.zeroError_iff`!
  have hZE : C.ZeroError := by
    change RelayCode.ZeroError (W := (relaySpecOfFA T).toChannel) C
    rw [(relaySpecOfFA T).zeroError_iff C]
    intro m r
    -- Unfold `C.dec ((relaySpecOfFA T).blockDestOut C m r)`.
    let msg := msgEquiv.symm m
    let out := fun t => (destUnitEquiv T).symm ((relaySpecOfFA T).blockDestOut C m r t)
    suffices hrec :
        ((fun t => (out t).1.1.1), (fun t => (out t).1.1.2),
          fun (t : Fin nNonwrap) k sl =>
            let tFull : Fin n := ⟨t.val, Nat.lt_of_lt_of_le t.isLt
              (Nat.mul_le_mul_right σ.N (Nat.sub_le q 1))⟩
            xor ((out tFull).2 k sl) ((out (τ.σ (portGen T k) tFull)).1.2 k sl)) = msg by
      change msgEquiv _ = m
      rw [hrec]
      exact msgEquiv.apply_symm_apply m
    have hout : ∀ t : Fin n,
        out t =
          destOutStruct T
            ((((msg.1 t, honestR msg.1 t), msg.2.1 t),
              fun k => msg.2.1 ((τ.σ (portGen T k)).symm t) k),
              if ht : t.val < nNonwrap then msg.2.2 ⟨t.val, ht⟩ else fun _ _ => false)
            (fun k =>
              if ht : σ.N ≤ t.val then
                have hlt : ((τ.σ (portGen T k)).symm t).val < t.val :=
                  Relay.Clock.layered_past σ hq0 (portGen T k) t ht
                ((tapeUnitEquiv T).symm (r ((τ.σ (portGen T k)).symm t))) k
              else fun _ => false)
            ((tapeUnitEquiv T).symm (r t)) := by
      intro t
      change (destUnitEquiv T).symm (destUnitEquiv T (destOutStruct T
        ((srcEquiv T).symm (C.enc m t))
        ((tapeUnitEquiv T).symm (C.relayInput r t))
        ((tapeUnitEquiv T).symm (r t)))) = _
      rw [Equiv.symm_apply_apply]
      congr 1
      · exact Equiv.symm_apply_apply (srcEquiv T) _
      · dsimp only [RelayCode.relayInput, C]
        rw [Equiv.symm_apply_apply]
        funext k
        by_cases ht : σ.N ≤ t.val
        · simp [dite_eq_left ht]
        · simp [dite_eq_right ht]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext t; change (out t).1.1.1 = msg.1 t; rw [hout t]; rfl
    · funext t; change (out t).1.1.2 = msg.2.1 t; rw [hout t]; rfl
    · funext t k sl
      let tFull : Fin n := ⟨t.val, Nat.lt_of_lt_of_le t.isLt
        (Nat.mul_le_mul_right σ.N (Nat.sub_le q 1))⟩
      let tNext : Fin n := τ.σ (portGen T k) tFull
      have htFull_lt : tFull.val < nNonwrap := t.isLt
      have htNext_ge : σ.N ≤ tNext.val :=
        layered_forward_ge_N σ hq0 (portGen T k) tFull htFull_lt
      have hsymm : (τ.σ (portGen T k)).symm tNext = tFull :=
        (τ.σ (portGen T k)).symm_apply_apply tFull
      have hlab_eq :
          IC.Registry.label (msg.1 tFull) (honestR msg.1 tFull) (portGen T k) false =
          IC.Registry.label (msg.1 tNext) (honestR msg.1 tNext) (portGen T k) true :=
        honestR_ok msg.1 (tFull, portGen T k)
      change xor ((out tFull).2 k sl) ((out tNext).1.2 k sl) = msg.2.2 t k sl
      rw [hout tFull, hout tNext]
      dsimp only [destOutStruct]
      rw [dite_eq_left htFull_lt, dite_eq_left htNext_ge, hsymm, hlab_eq]
      have hfin : (⟨tFull.val, htFull_lt⟩ : Fin nNonwrap) = t := Fin.ext rfl
      rw [hfin]
      cases msg.2.2 t k sl <;>
        cases Relay.Budget.probe
          ((IC.Registry.label (msg.1 tNext) (honestR msg.1 tNext) (portGen T k) true).val + 1)
          (msg.2.1 tFull k) (((tapeUnitEquiv T).symm (r tFull)) k) sl <;> rfl
  -- Compute the exact rate `Real.logb 2 M / n = B - K * h / q`.
  refine ⟨n, M, C, hn_pos, hM_pos, hZE, ?_⟩
  rw [hM_card]
  have hlog : Real.logb 2 ((2 ^ (n * (paramB T + 2 * paramK T) +
      nNonwrap * (paramK T * paramH T)) : ℕ) : ℝ) =
      ((n * (paramB T + 2 * paramK T) + nNonwrap * (paramK T * paramH T) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hN_ne : (σ.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.N_pos.ne'
  have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have hq1 : 1 ≤ q := by omega
    rw [Nat.cast_sub hq1, Nat.cast_one]
  dsimp only [n, nNonwrap, benchB]
  push_cast
  rw [hsub]
  field_simp [hq_ne, hN_ne]
  ring

/-- YES zero-error capacity lower bound: if `T` has a perfect finite action, then
`C_0(relayChannelOfFA T) ≥ benchB T`. -/
theorem yes_zero_error_capacity {T : SubgroupTestData}
    (hperf : ∃ σ, K2.FA.Perfect T σ) :
    (benchB T : ℝ) ≤ RelayZeroErrorCapacity (relayChannelOfFA T) := by
  obtain ⟨σ, hσ⟩ := hperf
  have hbdd := relayZeroErrorRates_bddAbove (relayChannelOfFA T)
  -- For every `q ≥ 2`, `B - (K * h) / q ≤ RelayZeroErrorCapacity`.
  have hle : ∀ q : ℕ, 2 ≤ q →
      (benchB T : ℝ) - ((paramK T * paramH T : ℕ) : ℝ) / (q : ℝ) ≤
        RelayZeroErrorCapacity (relayChannelOfFA T) := fun q hq =>
    le_csSup hbdd (yes_code_q hσ hq)
  by_contra hlt
  push Not at hlt
  set δ := (benchB T : ℝ) - RelayZeroErrorCapacity (relayChannelOfFA T) with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  obtain ⟨q0, hq0⟩ := exists_nat_gt (((paramK T * paramH T : ℕ) : ℝ) / δ)
  let q := max 2 q0
  have hq2 : 2 ≤ q := le_max_left 2 q0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt : ((paramK T * paramH T : ℕ) : ℝ) / δ < (q : ℝ) :=
    hq0.trans_le (Nat.cast_le.mpr (le_max_right 2 q0))
  have hsmall : ((paramK T * paramH T : ℕ) : ℝ) / (q : ℝ) < δ := by
    rw [div_lt_iff₀ hq_pos]
    have hmul := (div_lt_iff₀ hδ_pos).mp hq_gt
    linarith
  linarith [hle q hq2]

/-! ## Part 6: Full NO-Instance Converse (`no_MI_lt`, `no_fano_bound`, `no_capacity_le`) -/

private theorem dVal_eq_budget_d (m w ell : ℕ) (a b : Fin 4) :
    dVal m w ell a b = Relay.Budget.d m w ell a b := by
  fin_cases a <;> fin_cases b <;>
    simp [dVal, tVal, side02', side03', Relay.Budget.d, Relay.Budget.t,
      Relay.Budget.side02, Relay.Budget.side03]

private theorem paramAlpha_eq (T : SubgroupTestData) :
    IC.Registry.alpha (clockTest T) (1 / 2) = (1 : ℝ) / (paramAlphaDen T : ℝ) := by
  unfold IC.Registry.alpha paramAlphaDen paramG paramS
  rw [div_div]
  push_cast
  ring

private theorem paramAlpha_le_one (T : SubgroupTestData) :
    (1 : ℝ) / (paramAlphaDen T : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast (paramAlphaDen_pos T : 1 ≤ paramAlphaDen T))
    (Nat.cast_nonneg _)

private theorem paramEps_le_one (T : SubgroupTestData) :
    (epsNum T : ℝ) / (epsDen T : ℝ) ≤ 1 := by
  have hden_pos : (0 : ℝ) < (epsDen T : ℝ) := Nat.cast_pos.mpr (epsDen_pos T)
  have hle : epsNum T ≤ epsDen T := epsDen_pos T
  exact (div_le_one hden_pos).mpr (Nat.cast_le.mpr hle)

private theorem paramEps_eq (T : SubgroupTestData) :
    (epsNum T : ℝ) / (epsDen T : ℝ) =
      1 / (32 * (IC.Registry.s (Relay.Clock.test T) : ℝ)) ^ 2 := by
  unfold epsNum epsDen paramS clockTest
  push_cast
  rfl

private theorem paramP_ge_ceil (T : SubgroupTestData) :
    ⌈(1 + 2 * (paramSmallL T : ℝ)) / ((1 : ℝ) / (paramZetaDen T : ℝ)) ^ 2⌉₊ ≤ paramP T := by
  apply Nat.ceil_le.mpr
  have hz_ne : (paramZetaDen T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramZetaDen_pos T).ne'
  rw [paramP]
  push_cast
  field_simp [hz_ne]
  exact le_rfl

private theorem paramJ_ge_ceil (T : SubgroupTestData) :
    ⌈8 * (4 + (paramSmallL T : ℝ)) / ((1 : ℝ) / (paramAlphaDen T : ℝ))⌉₊ ≤ paramJ T := by
  apply Nat.ceil_le.mpr
  have ha_ne : (paramAlphaDen T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramAlphaDen_pos T).ne'
  rw [paramJ]
  push_cast
  field_simp [ha_ne]
  exact le_rfl

private theorem paramZeta_mul_le (T : SubgroupTestData) :
    8 * ((paramM T : ℝ) + (paramW T : ℝ)) * ((1 : ℝ) / (paramZetaDen T : ℝ)) ≤
      (1 : ℝ) / (paramAlphaDen T : ℝ) := by
  have hmw_ne : (paramM T : ℝ) + (paramW T : ℝ) ≠ 0 :=
    ne_of_gt (add_pos (Nat.cast_pos.mpr (paramM_pos T)) (Nat.cast_pos.mpr (paramW_pos T)))
  have ha_ne : (paramAlphaDen T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramAlphaDen_pos T).ne'
  rw [paramZetaDen]
  push_cast
  field_simp [hmw_ne, ha_ne]
  exact le_rfl

private theorem paramRho_ge (T : SubgroupTestData) :
    ((paramW T : ℝ) + (1 : ℝ) / (paramAlphaDen T : ℝ)) / (paramM T : ℝ) ≤
      (1 : ℝ) / (paramRhoDen T : ℝ) := by
  have hα1 : (1 : ℝ) / (paramAlphaDen T : ℝ) ≤ 1 := paramAlpha_le_one T
  have hnum : (paramW T : ℝ) + (1 : ℝ) / (paramAlphaDen T : ℝ) ≤ ((paramW T + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hm_eq : (paramM T : ℝ) = ((paramW T + 1 : ℕ) : ℝ) * (paramRhoDen T : ℝ) := by
    rw [paramM]; push_cast; ring
  have hw1_pos : (0 : ℝ) < ((paramW T + 1 : ℕ) : ℝ) := by positivity
  have hrho_pos : (0 : ℝ) < (paramRhoDen T : ℝ) := Nat.cast_pos.mpr (paramRhoDen_pos T)
  rw [hm_eq]
  calc ((paramW T : ℝ) + (1 : ℝ) / (paramAlphaDen T : ℝ)) /
        (((paramW T + 1 : ℕ) : ℝ) * (paramRhoDen T : ℝ))
      ≤ ((paramW T + 1 : ℕ) : ℝ) / (((paramW T + 1 : ℕ) : ℝ) * (paramRhoDen T : ℝ)) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg hw1_pos.le hrho_pos.le)
    _ = (1 : ℝ) / (paramRhoDen T : ℝ) := by
        field_simp [hw1_pos.ne', hrho_pos.ne']

private theorem paramTau_ge (T : SubgroupTestData) :
    (2 : ℝ) ^ 32 * Real.sqrt ((1 : ℝ) / (paramRhoDen T : ℝ)) ≤
      (1 : ℝ) / (paramTauDen T : ℝ) := by
  have hτ_pos : (0 : ℝ) < (paramTauDen T : ℝ) := Nat.cast_pos.mpr (paramTauDen_pos T)
  have hρ_eq : (1 : ℝ) / (paramRhoDen T : ℝ) =
      ((1 : ℝ) / ((2 : ℝ) ^ 32 * (paramTauDen T : ℝ))) ^ 2 := by
    rw [paramRhoDen]; push_cast; ring
  rw [hρ_eq, Real.sqrt_sq (by positivity)]
  field_simp [hτ_pos.ne']
  exact le_rfl

private theorem paramRho_le_tau (T : SubgroupTestData) :
    (1 : ℝ) / (paramRhoDen T : ℝ) ≤ (1 : ℝ) / (paramTauDen T : ℝ) := by
  refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (paramTauDen_pos T)) ?_
  exact_mod_cast (show paramTauDen T ≤ paramRhoDen T by
    have h1 : 1 ≤ paramTauDen T := paramTauDen_pos T
    have h2 : paramTauDen T ≤ (paramTauDen T) ^ 2 := by
      simpa [sq] using Nat.mul_le_mul_left (paramTauDen T) h1
    have h3 : 1 ≤ 2 ^ 64 := by decide
    rw [paramRhoDen]
    calc paramTauDen T ≤ (paramTauDen T) ^ 2 := h2
      _ = 1 * (paramTauDen T) ^ 2 := (one_mul _).symm
      _ ≤ 2 ^ 64 * (paramTauDen T) ^ 2 := Nat.mul_le_mul_right _ h3)

private theorem paramTau_mul_eq (T : SubgroupTestData) :
    8 * (paramW T : ℝ) * ((1 : ℝ) / (paramTauDen T : ℝ)) =
      (1 : ℝ) / (paramAlphaDen T : ℝ) := by
  have hw_ne : (paramW T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramW_pos T).ne'
  have ha_ne : (paramAlphaDen T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramAlphaDen_pos T).ne'
  rw [paramTauDen]
  push_cast
  field_simp [hw_ne, ha_ne]

/-- Flattening bijection `Fin (n * paramK T) ≃ Port (clockTest T) n × Fin (paramP T)`
aligning `(t, k)` with `((t, portGen T k), p)`. -/
def portEquiv (T : SubgroupTestData) (n : ℕ) :
    Fin (n * paramK T) ≃ IC.Registry.Port (clockTest T) n × Fin (paramP T) where
  toFun idx :=
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    let gp := finProdFinEquiv (m := paramG T) (n := paramP T) |>.symm tk.2
    ((tk.1, gp.1), gp.2)
  invFun p :=
    finProdFinEquiv (m := n) (n := paramK T)
      (p.1.1, finProdFinEquiv (m := paramG T) (n := paramP T) (p.1.2, p.2))
  left_inv idx := by
    dsimp only
    rcases htk : finProdFinEquiv (m := n) (n := paramK T) |>.symm idx with ⟨t, k⟩
    rcases hgp : finProdFinEquiv (m := paramG T) (n := paramP T) |>.symm k with ⟨g, q⟩
    have hk : finProdFinEquiv (m := paramG T) (n := paramP T) (g, q) = k := by
      let k' : Fin (paramG T * paramP T) := k
      have hgp' : (finProdFinEquiv (m := paramG T) (n := paramP T)).symm k' = (g, q) := hgp
      rw [← hgp']
      exact (finProdFinEquiv (m := paramG T) (n := paramP T)).apply_symm_apply k'
    have hidx : finProdFinEquiv (m := n) (n := paramK T) (t, k) = idx := by
      rw [← htk]
      exact (finProdFinEquiv (m := n) (n := paramK T)).apply_symm_apply idx
    simp [hk, hidx]
  right_inv p := by
    rcases p with ⟨⟨t, g⟩, q⟩
    simp

private theorem portEquiv_fst_apply (T : SubgroupTestData) (n : ℕ)
    (t : Fin n) (k : Fin (paramK T)) :
    (portEquiv T n (finProdFinEquiv (t, k))).1 = (t, portGen T k) := by
  change ((finProdFinEquiv (m := n) (n := paramK T) |>.symm (finProdFinEquiv (t, k))).1,
      (finProdFinEquiv (m := paramG T) (n := paramP T) |>.symm
        (finProdFinEquiv (m := n) (n := paramK T) |>.symm (finProdFinEquiv (t, k))).2).1) =
    (t, portGen T k)
  rw [Equiv.symm_apply_apply]
  rfl

/-- Block-level flattening of `n` fresh channel tapes into `Relay.Budget.Tape (n * paramK T)`. -/
def tapeBlockEquiv (T : SubgroupTestData) (n : ℕ) :
    (Fin n → Fin (chanC T)) ≃
      Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) where
  toFun r idxPos :=
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idxPos.1
    (tapeUnitEquiv T).symm (r tk.1) tk.2 idxPos.2
  invFun x t :=
    tapeUnitEquiv T (fun k p => x (finProdFinEquiv (t, k), p))
  left_inv r := by
    funext t
    have hinner : (fun k p =>
        (tapeUnitEquiv T).symm (r (finProdFinEquiv.symm (finProdFinEquiv (t, k))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (t, k))).2 p) =
        (tapeUnitEquiv T).symm (r t) := by
      funext k p
      simp
    simp only [hinner]
    exact (tapeUnitEquiv T).apply_symm_apply (r t)
  right_inv x := by
    funext ⟨idx, p⟩
    rcases htk : finProdFinEquiv (m := n) (n := paramK T) |>.symm idx with ⟨t, k⟩
    have hidx : finProdFinEquiv (t, k) = idx := by
      rw [← htk, Equiv.apply_symm_apply]
    simp [htk, hidx]

private theorem tapeBlockEquiv_apply_pair (T : SubgroupTestData) (n : ℕ)
    (r : Fin n → Fin (chanC T)) (t : Fin n) (k : Fin (paramK T))
    (p : Relay.Budget.Pos (paramM T) (paramW T) (paramJ T)) :
    tapeBlockEquiv T n r (finProdFinEquiv (t, k), p) = (tapeUnitEquiv T).symm (r t) k p := by
  change (tapeUnitEquiv T).symm
    (r (finProdFinEquiv (m := n) (n := paramK T) |>.symm (finProdFinEquiv (t, k))).1)
    (finProdFinEquiv (m := n) (n := paramK T) |>.symm (finProdFinEquiv (t, k))).2 p = _
  rw [Equiv.symm_apply_apply]

/-- Unpacked `Relay.Budget` destination observation word `Y^n = (Z^n, S^n, D^n, U^n ⊕ A^n)`
induced by a length-`n` strictly causal relay code `C` on `relayChannelOfFA T`. -/
def codeY {T : SubgroupTestData} {n M : ℕ} (C : RelayCode (relayChannelOfFA T) n M) :
    Fin M × Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) →
      (Fin n → IC.Registry.Challenge (paramB T)) ×
      Relay.Budget.Word (n * paramK T) ×
      Relay.Budget.Readout (n * paramK T) (paramM T) (paramW T) (paramJ T) ×
      Relay.Budget.Readout (n * paramK T) (paramM T) (paramW T) (paramJ T) :=
  let src (u : Fin M) (t : Fin n) : SrcTuple T := (srcEquiv T).symm (C.enc u t)
  let Z : Fin M → Fin n → IC.Registry.Challenge (paramB T) := fun u t => (src u t).1.1.1.1
  let rReg : Fin M → Fin n → IC.Registry.R (clockTest T) (paramB T) := fun u t => (src u t).1.1.1.2
  let S : Fin M → Relay.Budget.Word (n * paramK T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.1.2 tk.2
  let R : Fin M → Relay.Budget.Word (n * paramK T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.2 tk.2
  let U : Fin M → Relay.Budget.Readout (n * paramK T) (paramM T) (paramW T) (paramJ T) :=
    fun u idx =>
      let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
      (src u tk.1).2 tk.2
  let Λ : Fin M →
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) ×
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) :=
    fun u => (IC.Registry.labels (Z u) (rReg u) false, IC.Registry.labels (Z u) (rReg u) true)
  let expand :
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) →
      Fin (n * paramK T) → ℕ :=
    fun f idx => (f (portEquiv T n idx).1).val + 1
  let F : Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) →
      Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) :=
    fun x => tapeBlockEquiv T n (fun t => C.relayInput ((tapeBlockEquiv T n).symm x) t)
  Relay.Budget.relayY Z S R U (fun u => expand (Λ u).1) (fun u => expand (Λ u).2) F

private theorem code_blockDestOut_factors {T : SubgroupTestData} {n M : ℕ}
    (C : RelayCode (relayChannelOfFA T) n M) (x y : Fin M × (Fin n → Fin (chanC T)))
    (hY : codeY C (x.1, tapeBlockEquiv T n x.2) = codeY C (y.1, tapeBlockEquiv T n y.2)) :
    (relaySpecOfFA T).blockDestOut C x.1 x.2 = (relaySpecOfFA T).blockDestOut C y.1 y.2 := by
  rcases x with ⟨u₁, r₁⟩
  rcases y with ⟨u₂, r₂⟩
  let src (u : Fin M) (t : Fin n) : SrcTuple T := (srcEquiv T).symm (C.enc u t)
  let Z : Fin M → Fin n → IC.Registry.Challenge (paramB T) := fun u t => (src u t).1.1.1.1
  let rReg : Fin M → Fin n → IC.Registry.R (clockTest T) (paramB T) := fun u t => (src u t).1.1.1.2
  let S : Fin M → Relay.Budget.Word (n * paramK T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.1.2 tk.2
  let R : Fin M → Relay.Budget.Word (n * paramK T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.2 tk.2
  let U : Fin M → Relay.Budget.Readout (n * paramK T) (paramM T) (paramW T) (paramJ T) :=
    fun u idx =>
      let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
      (src u tk.1).2 tk.2
  let Λ : Fin M →
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) ×
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) :=
    fun u => (IC.Registry.labels (Z u) (rReg u) false, IC.Registry.labels (Z u) (rReg u) true)
  let expand :
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) →
      Fin (n * paramK T) → ℕ :=
    fun f idx => (f (portEquiv T n idx).1).val + 1
  let relayVec : (Fin n → Fin (chanC T)) → (Fin n → Fin (chanC T)) :=
    fun r t => C.relayInput r t
  let F : Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) →
      Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T) :=
    fun x => tapeBlockEquiv T n (relayVec ((tapeBlockEquiv T n).symm x))
  funext t
  have hZ : Z u₁ = Z u₂ := congrArg Prod.fst hY
  have hS : S u₁ = S u₂ := congrArg (fun p => p.2.1) hY
  have hD : Relay.Budget.read (expand (Λ u₁).2) (R u₁) (F (tapeBlockEquiv T n r₁)) =
      Relay.Budget.read (expand (Λ u₂).2) (R u₂) (F (tapeBlockEquiv T n r₂)) :=
    congrArg (fun p => p.2.2.1) hY
  have hA : Relay.Budget.xorPad (U u₁)
        (Relay.Budget.read (expand (Λ u₁).1) (S u₁) (tapeBlockEquiv T n r₁)) =
      Relay.Budget.xorPad (U u₂)
        (Relay.Budget.read (expand (Λ u₂).1) (S u₂) (tapeBlockEquiv T n r₂)) :=
    congrArg (fun p => p.2.2.2) hY
  change destUnitEquiv T (destOutStruct T (src u₁ t)
      ((tapeUnitEquiv T).symm (relayVec r₁ t)) ((tapeUnitEquiv T).symm (r₁ t))) =
    destUnitEquiv T (destOutStruct T (src u₂ t)
      ((tapeUnitEquiv T).symm (relayVec r₂ t)) ((tapeUnitEquiv T).symm (r₂ t)))
  apply congrArg (destUnitEquiv T)
  have hz_eq : (src u₁ t).1.1.1.1 = (src u₂ t).1.1.1.1 := congrFun hZ t
  have hs_eq : (src u₁ t).1.1.2 = (src u₂ t).1.1.2 := by
    funext k
    have hk := congrFun hS (finProdFinEquiv (t, k))
    simpa only [S, Equiv.symm_apply_apply] using hk
  have hd_eq :
      (fun k => Relay.Budget.probe
          ((IC.Registry.label (src u₁ t).1.1.1.1 (src u₁ t).1.1.1.2 (portGen T k) true).val + 1)
          ((src u₁ t).1.2 k) ((tapeUnitEquiv T).symm (relayVec r₁ t) k)) =
      (fun k => Relay.Budget.probe
          ((IC.Registry.label (src u₂ t).1.1.1.1 (src u₂ t).1.1.1.2 (portGen T k) true).val + 1)
          ((src u₂ t).1.2 k) ((tapeUnitEquiv T).symm (relayVec r₂ t) k)) := by
    funext k sl
    have hk := congrFun (congrFun hD (finProdFinEquiv (t, k))) sl
    have hF : ∀ r : Fin n → Fin (chanC T), ∀ p,
        F (tapeBlockEquiv T n r) (finProdFinEquiv (t, k), p) =
          (tapeUnitEquiv T).symm (relayVec r t) k p := fun r p => by
      dsimp only [F]
      rw [(tapeBlockEquiv T n).symm_apply_apply, tapeBlockEquiv_apply_pair]
    simpa only [Relay.Budget.read, Relay.Budget.probe, expand, Λ, R, Z, rReg,
      portEquiv_fst_apply, IC.Registry.labels, Equiv.symm_apply_apply, hF] using hk
  have ha_eq :
      (fun k sl => xor ((src u₁ t).2 k sl)
          (Relay.Budget.probe
            ((IC.Registry.label (src u₁ t).1.1.1.1 (src u₁ t).1.1.1.2 (portGen T k) false).val + 1)
            ((src u₁ t).1.1.2 k) ((tapeUnitEquiv T).symm (r₁ t) k) sl)) =
      (fun k sl => xor ((src u₂ t).2 k sl)
          (Relay.Budget.probe
            ((IC.Registry.label (src u₂ t).1.1.1.1 (src u₂ t).1.1.1.2 (portGen T k) false).val + 1)
            ((src u₂ t).1.1.2 k) ((tapeUnitEquiv T).symm (r₂ t) k) sl)) := by
    funext k sl
    have hk := congrFun (congrFun hA (finProdFinEquiv (t, k))) sl
    have hr : ∀ r : Fin n → Fin (chanC T), ∀ p,
        tapeBlockEquiv T n r (finProdFinEquiv (t, k), p) =
          (tapeUnitEquiv T).symm (r t) k p := fun r p =>
      tapeBlockEquiv_apply_pair T n r t k p
    simpa only [Relay.Budget.xorPad, Equiv.coe_fn_mk, Relay.Budget.read, Relay.Budget.probe,
      expand, Λ, S, U, Z, rReg, portEquiv_fst_apply, IC.Registry.labels,
      Equiv.symm_apply_apply, hr] using hk
  exact Prod.ext (Prod.ext (Prod.ext hz_eq hs_eq) hd_eq) ha_eq

private theorem code_fano {T : SubgroupTestData} {n M : ℕ} (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) :
    (1 - C.avgError) * Real.logb 2 (M : ℝ) ≤ Relay.Budget.info Prod.fst (codeY C) + 1 :=
  Relay.Budget.tape_fano hM (tapeBlockEquiv T n) (codeY C)
    (fun x => C.dec ((relaySpecOfFA T).blockDestOut C x.1 x.2))
    (fun x y hY => congrArg C.dec (code_blockDestOut_factors C x y hY))
    ((relaySpecOfFA T).avgError_eq hM C)

/-- For a zero-error code on `relayChannelOfFA T`, the message `M` is determined by `Y^n`,
so `log₂ |ℳ| = I(M; Y^n)` with zero Fano slack (Section 8). -/
theorem code_zeroError_log_eq_MI {T : SubgroupTestData} {n M : ℕ} (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) (hZE : C.ZeroError) :
    Real.logb 2 (M : ℝ) = Relay.Budget.info Prod.fst (codeY C) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hdec : ∀ u r, C.dec ((relaySpecOfFA T).blockDestOut C u r) = u :=
    ((relaySpecOfFA T).zeroError_iff C).mp hZE
  have hdet : ∀ p q, codeY C p = codeY C q → p.1 = q.1 := by
    rintro ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ hY
    have hY' : codeY C (u₁, tapeBlockEquiv T n ((tapeBlockEquiv T n).symm x₁)) =
        codeY C (u₂, tapeBlockEquiv T n ((tapeBlockEquiv T n).symm x₂)) := by
      simpa only [Equiv.apply_symm_apply] using hY
    have hout := code_blockDestOut_factors C
      (u₁, (tapeBlockEquiv T n).symm x₁) (u₂, (tapeBlockEquiv T n).symm x₂) hY'
    have h1 := hdec u₁ ((tapeBlockEquiv T n).symm x₁)
    have h2 := hdec u₂ ((tapeBlockEquiv T n).symm x₂)
    rw [← h1, ← h2, hout]
  have hcond : Relay.Budget.condH Prod.fst (codeY C) = 0 := by
    rw [Relay.Budget.condH, Relay.Budget.H_congr (fun p => (p.1, codeY C p)) (codeY C)
      (fun p q => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hdet p q h) h⟩), sub_self]
  rw [Relay.Budget.info_comm, Relay.Budget.info, hcond, sub_zero]
  exact ((Relay.Budget.H_fst
    (T := Relay.Budget.Tape (n * paramK T) (paramM T) (paramW T) (paramJ T))
    (@id (Fin M))).trans (by rw [Relay.Budget.H_id, Fintype.card_fin, Real.logb])).symm

/-- **Universal Section 5 mutual-information upper bound (eq. (6))**:
for any subgroup test `T` and any strictly causal relay code `C` on `relayChannelOfFA T`,
`I(M; Y^n) ≤ n * benchB T`. -/
theorem MI_le_benchB {T : SubgroupTestData} {n M : ℕ} (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) :
    Relay.Budget.info Prod.fst (codeY C) ≤ (n : ℝ) * (benchB T : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let N : ℕ := n * paramK T
  let src (u : Fin M) (t : Fin n) : SrcTuple T := (srcEquiv T).symm (C.enc u t)
  let Z : Fin M → Fin n → IC.Registry.Challenge (paramB T) := fun u t => (src u t).1.1.1.1
  let rReg : Fin M → Fin n → IC.Registry.R (clockTest T) (paramB T) := fun u t => (src u t).1.1.1.2
  let S : Fin M → Relay.Budget.Word N := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.1.2 tk.2
  let R : Fin M → Relay.Budget.Word N := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.2 tk.2
  let U : Fin M → Relay.Budget.Readout N (paramM T) (paramW T) (paramJ T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).2 tk.2
  let Λ : Fin M →
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) ×
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) :=
    fun u => (IC.Registry.labels (Z u) (rReg u) false, IC.Registry.labels (Z u) (rReg u) true)
  let expand :
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) →
      Fin N → ℕ :=
    fun f idx => (f (portEquiv T n idx).1).val + 1
  let F : Relay.Budget.Tape N (paramM T) (paramW T) (paramJ T) →
      Relay.Budget.Tape N (paramM T) (paramW T) (paramJ T) :=
    fun x => tapeBlockEquiv T n (fun t => C.relayInput ((tapeBlockEquiv T n).symm x) t)
  have hZ : Fintype.card (Fin n → IC.Registry.Challenge (paramB T)) ≤ 2 ^ (n * paramB T) := by
    simp only [IC.Registry.Challenge, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
    exact le_rfl
  have hb := Relay.Budget.relay_budget Z S R U
    (fun u => expand (Λ u).1) (fun u => expand (Λ u).2) F hZ
  have hsum := hb.sum_le
  have h1 := hb.public_le
  have h2 := hb.relay_le
  have h3 := hb.extra_nonneg
  have hI : Relay.Budget.info Prod.fst (codeY C) ≤
      ((n * paramB T : ℕ) : ℝ) + 2 * (N : ℝ) +
        ((N * (paramJ T * (paramM T + paramW T)) : ℕ) : ℝ) := by
    change Relay.Budget.info Prod.fst
      (Relay.Budget.relayY Z S R U (fun u => expand (Λ u).1) (fun u => expand (Λ u).2) F) ≤ _
    linarith only [hsum, h1, h2, h3]
  refine hI.trans_eq ?_
  dsimp only [N, benchB, paramH]
  push_cast
  ring

/-- Universal capacity upper bound (Section 5, eq. (6)):
for every subgroup test `T`, `RelayCapacity (relayChannelOfFA T) ≤ benchB T`. -/
theorem capacity_le_benchB (T : SubgroupTestData) :
    RelayCapacity (relayChannelOfFA T) ≤ (benchB T : ℝ) := by
  refine relayCapacity_le_of_fano fun n M C _hn => ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, Real.logb_zero, mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  · exact (code_fano hM C).trans (add_le_add (MI_le_benchB hM C) le_rfl)

/-- Universal zero-error capacity upper bound (zero Fano slack):
for every subgroup test `T`, `RelayZeroErrorCapacity (relayChannelOfFA T) ≤ benchB T`. -/
theorem zeroErrorCapacity_le_benchB (T : SubgroupTestData) :
    RelayZeroErrorCapacity (relayChannelOfFA T) ≤ (benchB T : ℝ) := by
  refine csSup_le ⟨0, zero_mem_relayZeroErrorRates (relayChannelOfFA T)⟩ ?_
  rintro _ ⟨n, M, C, hn, hM, hZE, rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm (benchB T : ℝ) (n : ℝ),
    code_zeroError_log_eq_MI hM C hZE]
  exact MI_le_benchB hM C

/-- Exact YES zero-error capacity identity (eq. (1)):
if `T` has a perfect finite action, then `RelayZeroErrorCapacity (relayChannelOfFA T) = benchB T`. -/
theorem yes_zeroErrorCapacity_eq_benchB {T : SubgroupTestData}
    (hperf : ∃ σ, K2.FA.Perfect T σ) :
    RelayZeroErrorCapacity (relayChannelOfFA T) = (benchB T : ℝ) :=
  le_antisymm (zeroErrorCapacity_le_benchB T) (yes_zero_error_capacity hperf)

/-- **NO-instance strict mutual-information converse (Section 8, eq. (14))**:
for any well-formed subgroup test `T` satisfying the half-gap NO promise and any length-`n`
strictly causal relay code `C` on `relayChannelOfFA T`,
`I(M; Y^n) < n * (benchB T - epsNum T / epsDen T)`. -/
theorem no_MI_lt {T : SubgroupTestData} (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) :
    Relay.Budget.info Prod.fst (codeY C) <
      (n : ℝ) * ((benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let N : ℕ := n * paramK T
  have hN_pos : 0 < N := Nat.mul_pos hn (paramK_pos T)
  have hN_eq : N = paramG T * n * paramP T := by
    dsimp only [N, paramK]; ring
  let src (u : Fin M) (t : Fin n) : SrcTuple T := (srcEquiv T).symm (C.enc u t)
  let Z : Fin M → Fin n → IC.Registry.Challenge (paramB T) := fun u t => (src u t).1.1.1.1
  let rReg : Fin M → Fin n → IC.Registry.R (clockTest T) (paramB T) := fun u t => (src u t).1.1.1.2
  let S : Fin M → Relay.Budget.Word N := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.1.2 tk.2
  let R : Fin M → Relay.Budget.Word N := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).1.2 tk.2
  let U : Fin M → Relay.Budget.Readout N (paramM T) (paramW T) (paramJ T) := fun u idx =>
    let tk := finProdFinEquiv (m := n) (n := paramK T) |>.symm idx
    (src u tk.1).2 tk.2
  let Λ : Fin M →
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) ×
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) :=
    fun u => (IC.Registry.labels (Z u) (rReg u) false, IC.Registry.labels (Z u) (rReg u) true)
  let expand :
      (IC.Registry.Port (clockTest T) n → IC.Registry.Label (clockTest T) (paramB T)) →
      Fin N → ℕ :=
    fun f idx => (f (portEquiv T n idx).1).val + 1
  let F : Relay.Budget.Tape N (paramM T) (paramW T) (paramJ T) →
      Relay.Budget.Tape N (paramM T) (paramW T) (paramJ T) :=
    fun x => tapeBlockEquiv T n (fun t => C.relayInput ((tapeBlockEquiv T n).symm x) t)
  let Y := Relay.Budget.relayY Z S R U (fun u => expand (Λ u).1) (fun u => expand (Λ u).2) F
  change Relay.Budget.info Prod.fst Y < _
  by_contra hge
  push Not at hge
  let α : ℝ := (1 : ℝ) / (paramAlphaDen T : ℝ)
  let τ : ℝ := (1 : ℝ) / (paramTauDen T : ℝ)
  let ρ : ℝ := (1 : ℝ) / (paramRhoDen T : ℝ)
  let ζ : ℝ := (1 : ℝ) / (paramZetaDen T : ℝ)
  let ε : ℝ := (epsNum T : ℝ) / (epsDen T : ℝ)
  have hα_pos : 0 < α := div_pos one_pos (Nat.cast_pos.mpr (paramAlphaDen_pos T))
  have hζ_pos : 0 < ζ := div_pos one_pos (Nat.cast_pos.mpr (paramZetaDen_pos T))
  have h_cardI : Fintype.card (IC.Registry.Port (clockTest T) n) = paramG T * n := by
    simp [IC.Registry.Port, paramG, mul_comm]
  have h_cardL : Fintype.card (IC.Registry.Label (clockTest T) (paramB T)) ≤ 2 ^ paramSmallL T := by
    simpa [IC.Registry.Label, paramSmallL, paramL] using (Nat.lt_two_pow_self (n := paramL T)).le
  have h_bench :
      (paramB T + paramG T * paramP T * (2 + paramJ T * (paramM T + paramW T)) : ℕ) =
        benchB T := rfl
  have hge' :
      (n : ℝ) * (((paramB T + paramG T * paramP T * (2 + paramJ T * (paramM T + paramW T)) : ℕ) : ℝ) - ε) ≤
        Relay.Budget.info Prod.fst Y := by
    rwa [h_bench]
  -- Information budget & product coupling (`Relay.Budget.relay_near_capacity`).
  obtain ⟨hZ_ent, _hS_ent, hβ, ⟨K, hK, h_coup⟩⟩ :=
    Relay.Budget.relay_near_capacity Z S R U Λ expand F
      (paramG_pos T) h_cardI hN_eq h_cardL (paramEps_le_one T) hζ_pos (paramP_ge_ceil T) hge'
  -- Label upper bounds `2 * expand f idx < paramW T`.
  have hexpand_lt : ∀ f idx, 2 * expand f idx < paramW T := by
    intro f idx
    have hlt : (f (portEquiv T n idx).1).val < paramL T := (f (portEquiv T n idx).1).isLt
    have hLpos : 0 < paramL T := paramL_pos T
    dsimp only [expand, paramW]
    omega
  have hexpand_le : ∀ f idx, expand f idx ≤ paramW T := by
    intro f idx; have := hexpand_lt f idx; omega
  -- Coarse eq. (8) and fine eq. (9) pairwise comparisons (`Relay.Budget.message_comparisons`).
  obtain ⟨h_coarse, h_fine_raw⟩ :=
    Relay.Budget.message_comparisons (paramJ_pos T) F S R Λ
      (fun lam => expand lam.1) (fun lam => expand lam.2)
      (fun lam idx => hexpand_le lam.1 idx) (fun lam idx => hexpand_le lam.2 idx)
  let b : Fin M → ℝ := fun u =>
    Relay.Budget.charge F (expand (Λ u).1) (expand (Λ u).2) (S u) (R u)
  -- Budget bound (`Relay.Budget.comparison_budget`).
  have h_budget :
      2 * ((paramM T : ℝ) + (paramW T : ℝ)) * ζ * (N : ℝ) +
        2 * (𝔼 u, b u) / (paramJ T : ℝ) ≤ α * (N : ℝ) :=
    Relay.Budget.comparison_budget hα_pos (paramJ_ge_ceil T) (paramZeta_mul_le T) hβ
  have h_budget_m :
      2 * (paramM T : ℝ) * ζ * (N : ℝ) + 2 * (𝔼 u, b u) / (paramJ T : ℝ) ≤ α * (N : ℝ) := by
    have hw_term : 0 ≤ 2 * (paramW T : ℝ) * ζ * (N : ℝ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hζ_pos.le)
        (Nat.cast_nonneg _)
    linarith
  have hKcol : ∀ v : Word N, (𝔼 u, K u v) = ((4 : ℝ) ^ N)⁻¹ := fun v => by
    simpa using hK.uniform v
  have hKind : ∀ (f : _ → ℝ) (v : Word N),
      (𝔼 u, f (Λ u) * K u v) = (𝔼 u, f (Λ u)) / (4 : ℝ) ^ N := fun f v => by
    simpa using hK.indep f v
  -- Extract a single fixed bijection via `IC.FourColor.four_color` + `extract_fixed_bijection`.
  obtain ⟨i_bij, σ_bij, h_pred⟩ :=
    extract_fixed_bijection hN_pos (paramM_pos T)
      (paramRho_ge T) (paramTau_ge T) (paramRho_le_tau T)
      R K hK.nonneg hK.row hKcol
      (fun K' h0 h1 => by
        simpa [IC.FourColor.error, IC.FourColor.coincidence,
          IC.FourColor.transition, IC.FourColor.step] using
          IC.FourColor.four_color hN_pos K' h0 h1)
      (fun P hP0 hProw hPcol =>
        coarse_coupled_bound S R b K P hK.nonneg hK.row hKcol hP0 hProw hPcol
          (Nat.cast_pos.mpr (paramJ_pos T)) h_coarse h_coup h_budget_m)
  -- Upper bound on expected label mismatch via Section 8 (`equal_label_mismatch_le`).
  have h_fine : ∀ u u', Λ u = Λ u' →
      (∑ i : Fin N, (dVal (paramM T) (paramW T) (expand (Λ u).1 i) (S u i) (S u' i) : ℝ)) ≤
        (∑ j : Fin N, (dVal (paramM T) (paramW T) (expand (Λ u).2 j) (R u j) (R u' j) : ℝ)) +
          (b u + b u') / (paramJ T : ℝ) := by
    intro u u' hlu
    simpa only [dVal_eq_budget_d] using h_fine_raw u u' hlu
  have h_upper := equal_label_mismatch_le S R b Λ
    (fun lam => expand lam.1) (fun lam => expand lam.2)
    (fun lam i => hexpand_lt lam.1 i) (fun lam j => hexpand_lt lam.2 j)
    K hK.nonneg hK.row hKind h_coup h_budget h_fine i_bij σ_bij h_pred
  -- Lower bound on expected label mismatch from the NO promise (`Relay.Clock.no_ports`).
  have hH_eq : Relay.Budget.H Z =
      IC.Registry.entropy (IC.Registry.law (IC.Registry.uniform (Fin M)) Z) := by
    rw [Relay.Budget.H_law]
    rfl
  have hZ_reg :
      (n : ℝ) * (IC.Registry.challengeWidth (Relay.Clock.test T) : ℝ) -
          (n : ℝ) * (1 / (32 * (IC.Registry.s (Relay.Clock.test T) : ℝ)) ^ 2) ≤
        IC.Registry.entropy (IC.Registry.law (IC.Registry.uniform (Fin M)) Z) := by
    rw [← hH_eq]
    simpa only [paramB, clockTest, ← paramEps_eq T] using hZ_ent
  have h_lower := Relay.Clock.no_ports hwf.weight_pos hn hno Z rReg hZ_reg (portEquiv T n) i_bij
  rw [paramAlpha_eq] at h_lower
  -- Contradiction: `16 * α * N ≤ 𝔼 D_bad ≤ (α + 8 * w * τ) * N = 2 * α * N` with `α * N > 0`.
  have hαN_pos : 0 < α * (N : ℝ) := mul_pos hα_pos (Nat.cast_pos.mpr hN_pos)
  have h_eq_bad :
      (𝔼 u, ∑ j : Fin N, if expand (Λ u).1 (i_bij j) = expand (Λ u).2 j then (0 : ℝ) else 1) =
      (𝔼 u, ∑ j : Fin N,
        if (IC.Registry.labels (Z u) (rReg u) false (portEquiv T n (i_bij j)).1).val + 1 =
           (IC.Registry.labels (Z u) (rReg u) true (portEquiv T n j).1).val + 1
        then (0 : ℝ) else 1) := rfl
  rw [h_eq_bad] at h_upper
  have h_upper' :
      (𝔼 u, ∑ j : Fin N,
        if (IC.Registry.labels (Z u) (rReg u) false (portEquiv T n (i_bij j)).1).val + 1 =
           (IC.Registry.labels (Z u) (rReg u) true (portEquiv T n j).1).val + 1
        then (0 : ℝ) else 1) ≤ 2 * α * (N : ℝ) := by
    have hmul : (α + 8 * (paramW T : ℝ) * (1 / (paramTauDen T : ℝ))) * (N : ℝ) =
        2 * α * (N : ℝ) := by
      rw [show 8 * (paramW T : ℝ) * (1 / (paramTauDen T : ℝ)) = α from paramTau_mul_eq T]
      ring
    rwa [hmul] at h_upper
  have h_lower' : 16 * α * (N : ℝ) ≤
      (𝔼 u, ∑ j : Fin N,
        if (IC.Registry.labels (Z u) (rReg u) false (portEquiv T n (i_bij j)).1).val + 1 =
           (IC.Registry.labels (Z u) (rReg u) true (portEquiv T n j).1).val + 1
        then (0 : ℝ) else 1) := h_lower
  linarith [h_upper', h_lower', hαN_pos]

/-- **NO-instance mutual information bound and Fano inequality**:
for any blocklength `n > 0`, message count `M > 0`, and strictly causal relay code `C`
on `relayChannelOfFA T`, when `T` satisfies the half-gap NO promise,
`(1 - C.avgError) * log₂ M ≤ n * (benchB T - epsNum T / epsDen T) + 1`. -/
theorem no_fano_bound {T : SubgroupTestData} (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) :
    (1 - C.avgError) * Real.logb 2 (M : ℝ) ≤
      (n : ℝ) * ((benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ)) + 1 :=
  (code_fano hM C).trans (add_le_add (no_MI_lt hwf hno hn hM C).le le_rfl)

/-- **NO-instance strict zero-error block-rate converse (zero Fano slack)**:
every finite zero-error code on `relayChannelOfFA T` has rate strictly below `B - ε`. -/
theorem no_zero_error_rate_lt {T : SubgroupTestData} (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (C : RelayCode (relayChannelOfFA T) n M) (hZE : C.ZeroError) :
    Real.logb 2 (M : ℝ) / (n : ℝ) < (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hn),
    mul_comm ((benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ)) (n : ℝ),
    code_zeroError_log_eq_MI hM C hZE]
  exact no_MI_lt hwf hno hn hM C

/-- **NO-instance zero-error capacity upper bound (zero Fano slack)**:
`RelayZeroErrorCapacity (relayChannelOfFA T) ≤ benchB T - epsNum T / epsDen T`. -/
theorem no_zero_error_capacity_le {T : SubgroupTestData} (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) :
    RelayZeroErrorCapacity (relayChannelOfFA T) ≤
      (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) := by
  refine csSup_le ⟨0, zero_mem_relayZeroErrorRates (relayChannelOfFA T)⟩ ?_
  rintro _ ⟨n, M, C, hn, hM, hZE, rfl⟩
  exact (no_zero_error_rate_lt hwf hno hn hM C hZE).le

/-- **NO-instance capacity upper bound**:
for any well-formed subgroup test `T` satisfying the half-gap NO promise,
`RelayCapacity (relayChannelOfFA T) ≤ benchB T - epsNum T / epsDen T`. -/
theorem no_capacity_le {T : SubgroupTestData} (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) :
    RelayCapacity (relayChannelOfFA T) ≤ (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) := by
  refine relayCapacity_le_of_fano fun n M C hn => ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, Real.logb_zero, mul_zero]
    have hB1 : (1 : ℝ) ≤ (benchB T : ℝ) := by
      have : 1 ≤ benchB T := Nat.le_trans (paramB_pos T) (Nat.le_add_right _ _)
      exact_mod_cast this
    have heps : (epsNum T : ℝ) / (epsDen T : ℝ) ≤ 1 := paramEps_le_one T
    have hnn : 0 ≤ (n : ℝ) * ((benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  · exact no_fano_bound hwf hno hn hM C

end ConcreteChannel

end Relay.Channel

/-! ## Axiom Audit -/
#print axioms Relay.Channel.relayChannelOfFA
#print axioms Relay.Channel.computable_relayChannelOfFA
#print axioms Relay.Channel.computable_benchB
#print axioms Relay.Channel.computable_epsNum
#print axioms Relay.Channel.computable_epsDen
#print axioms Relay.Channel.yes_code_q
#print axioms Relay.Channel.yes_zero_error_capacity
#print axioms Relay.Channel.capacity_le_benchB
#print axioms Relay.Channel.zeroErrorCapacity_le_benchB
#print axioms Relay.Channel.yes_zeroErrorCapacity_eq_benchB
#print axioms Relay.Channel.extract_fixed_bijection
#print axioms Relay.Channel.equal_label_mismatch_le
#print axioms Relay.Channel.code_zeroError_log_eq_MI
#print axioms Relay.Channel.MI_le_benchB
#print axioms Relay.Channel.no_MI_lt
#print axioms Relay.Channel.no_fano_bound
#print axioms Relay.Channel.no_zero_error_rate_lt
#print axioms Relay.Channel.no_zero_error_capacity_le
#print axioms Relay.Channel.no_capacity_le
