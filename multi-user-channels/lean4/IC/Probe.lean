module

public import K2.BoolAndTransfer.Entropy

/-!
# Section 3: Four-choice overlapping probe and label separation

This module formalizes the four-choice overlapping probe `P_l(X, a)` on `Fin 4`,
its exact union bit-count `h + J * d_l(a, a')`, the constant-sum label separation
property under arbitrary symbol permutations `σ : Equiv.Perm (Fin 4)`, primitive-recursive
bit-packing/probing for channel computability, and the joint-probe Shannon entropy
upper and lower bounds used in Section 5's two-reading comparison.
-/

@[expose] public section

open scoped BigOperators
open Finset K2.BoolAndTransfer

namespace IC.Probe

/-! ## Section 1: Two-bit XOR on `Fin 4` and binary bit-packing -/

/-- Componentwise two-bit XOR on `Fin 4`. -/
def xor4 (a b : Fin 4) : Fin 4 :=
  ⟨a.val ^^^ b.val, by
    have ha := a.isLt; have hb := b.isLt
    interval_cases ha' : a.val <;> interval_cases hb' : b.val <;> decide⟩

theorem xor4_comm (a b : Fin 4) : xor4 a b = xor4 b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem xor4_assoc (a b c : Fin 4) : xor4 (xor4 a b) c = xor4 a (xor4 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem xor4_self (a : Fin 4) : xor4 a a = 0 := by
  fin_cases a <;> decide

theorem xor4_zero (a : Fin 4) : xor4 a 0 = a := by
  fin_cases a <;> decide

theorem xor4_cancel_right (a b : Fin 4) : xor4 (xor4 a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide

theorem xor4_cancel_left (a b : Fin 4) : xor4 a (xor4 a b) = b := by
  fin_cases a <;> fin_cases b <;> decide

def xor4Equiv (b : Fin 4) : Equiv.Perm (Fin 4) where
  toFun a := xor4 a b
  invFun a := xor4 a b
  left_inv a := xor4_cancel_right a b
  right_inv a := xor4_cancel_right a b

/-- Natural-number XOR on `{0, 1, 2, 3}` (implemented explicitly for trivial `Primrec`). -/
def xor4Nat (a b : ℕ) : ℕ :=
  let a0 := a % 2
  let a1 := (a / 2) % 2
  let b0 := b % 2
  let b1 := (b / 2) % 2
  ((a0 + b0) % 2) + 2 * ((a1 + b1) % 2)

theorem xor4Nat_eq (a b : Fin 4) : xor4Nat a.val b.val = (xor4 a b).val := by
  fin_cases a <;> fin_cases b <;> decide

theorem primrec₂_xor4Nat : Primrec₂ xor4Nat := by
  unfold xor4Nat
  have ha0 : Primrec (fun p : ℕ × ℕ => p.1 % 2) := Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)
  have ha1 : Primrec (fun p : ℕ × ℕ => (p.1 / 2) % 2) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) (Primrec.const 2)
  have hb0 : Primrec (fun p : ℕ × ℕ => p.2 % 2) := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have hb1 : Primrec (fun p : ℕ × ℕ => (p.2 / 2) % 2) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 2)
  exact (Primrec.nat_add.comp
    (Primrec.nat_mod.comp (Primrec.nat_add.comp ha0 hb0) (Primrec.const 2))
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mod.comp (Primrec.nat_add.comp ha1 hb1) (Primrec.const 2)))).to₂

/-- Binary packing of a bit vector `Fin k → Bool` into `ℕ`. -/
def bitsToNat {k : ℕ} (v : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if v i then 2 ^ i.val else 0

/-- Binary unpacking of `x : ℕ` into `Fin k → Bool`. -/
def natToBits (k : ℕ) (x : ℕ) : Fin k → Bool :=
  fun i => decide ((x / 2 ^ i.val) % 2 = 1)

theorem bitsToNat_lt {k : ℕ} (v : Fin k → Bool) : bitsToNat v < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin k, if v i.castSucc then 2 ^ i.val else 0) < 2 ^ k :=
      ih (fun i => v i.castSucc)
    have hlast : (if v (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by
      split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

theorem bitsToNat_snoc {k : ℕ} (v : Fin (k + 1) → Bool) :
    bitsToNat v = bitsToNat (fun i : Fin k => v i.castSucc) +
      if v (Fin.last k) then 2 ^ k else 0 := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp

theorem bitsToNat_natToBits {k x : ℕ} (hx : x < 2 ^ k) :
    bitsToNat (natToBits k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat_snoc]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hmod_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (by positivity)
    have hdiv_lt : x / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hlow : (fun i : Fin k => natToBits (k + 1) x i.castSucc) = natToBits k (x % 2 ^ k) := by
      funext i
      simp only [natToBits, Fin.val_castSucc]
      congr 1
      have hdecomp : x = (x / 2 ^ k) * 2 ^ k + x % 2 ^ k := (Nat.div_add_mod' x (2 ^ k)).symm
      have h2k : 2 ^ k = 2 ^ i.val * (2 * 2 ^ (k - (i.val + 1))) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hq : x / 2 ^ i.val = (x / 2 ^ k) * (2 * 2 ^ (k - (i.val + 1))) + (x % 2 ^ k) / 2 ^ i.val := by
        have hstep : x = 2 ^ i.val * ((x / 2 ^ k) * (2 * 2 ^ (k - (i.val + 1)))) + x % 2 ^ k := by
          conv_lhs => rw [hdecomp]
          rw [h2k]; ring
        conv_lhs => rw [hstep]
        rw [Nat.mul_add_div (Nat.two_pow_pos i.val)]
      rw [hq]
      have heven : (x / 2 ^ k) * (2 * 2 ^ (k - (i.val + 1))) % 2 = 0 := by
        rw [show (x / 2 ^ k) * (2 * 2 ^ (k - (i.val + 1))) =
            2 * ((x / 2 ^ k) * 2 ^ (k - (i.val + 1))) by ring]
        exact Nat.mul_mod_right 2 _
      rw [Nat.add_mod, heven, zero_add, Nat.mod_mod]
    rw [hlow, ih hmod_lt]
    have hdm : x / 2 ^ k * 2 ^ k + x % 2 ^ k = x := Nat.div_add_mod' x (2 ^ k)
    match hq : x / 2 ^ k with
    | 0 =>
      simp only [natToBits, Fin.val_last, hq, Nat.zero_mod, zero_ne_one, decide_false,
        Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hq, zero_mul, zero_add] at hdm; exact hdm
    | 1 =>
      simp only [natToBits, Fin.val_last, hq, Nat.one_mod, decide_true, ↓reduceIte]
      rw [hq, one_mul] at hdm; omega
    | n + 2 => omega

theorem natToBits_bitsToNat {k : ℕ} (v : Fin k → Bool) :
    natToBits k (bitsToNat v) = v := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    rw [bitsToNat_snoc]
    set lo := bitsToNat (fun j : Fin k => v j.castSucc)
    have hlo : lo < 2 ^ k := bitsToNat_lt _
    refine Fin.lastCases ?_ ?_ i
    · simp only [natToBits, Fin.val_last]
      cases hv : v (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlo]; decide
      · simp only [↓reduceIte]
        have hdiv : (lo + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlo]
        rw [hdiv]; decide
    · intro j
      have hj := congrFun (ih (fun j' : Fin k => v j'.castSucc)) j
      simp only [natToBits, Fin.val_castSucc] at hj ⊢
      cases hv : v (Fin.last k)
      · simpa using hj
      · simp only [↓reduceIte]
        have h2k : 2 ^ k = 2 ^ j.val * (2 * 2 ^ (k - (j.val + 1))) := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        have hdiv : (lo + 2 ^ k) / 2 ^ j.val = lo / 2 ^ j.val + 2 * 2 ^ (k - (j.val + 1)) := by
          rw [h2k, add_comm, Nat.mul_add_div (Nat.two_pow_pos j.val), add_comm]
        rw [hdiv, show (lo / 2 ^ j.val + 2 * 2 ^ (k - (j.val + 1))) % 2 = (lo / 2 ^ j.val) % 2 by omega]
        exact hj

/-- Canonical computable equivalence `(Fin k → Bool) ≃ Fin (2 ^ k)`. -/
def bitsEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun v := ⟨bitsToNat v, bitsToNat_lt v⟩
  invFun x := natToBits k x.val
  left_inv v := natToBits_bitsToNat v
  right_inv x := Fin.ext (bitsToNat_natToBits x.isLt)

/-- Pointwise XOR on bit vectors `Fin k → Bool`. -/
def xorBits {k : ℕ} (u v : Fin k → Bool) : Fin k → Bool :=
  fun i => Bool.xor (u i) (v i)

theorem xorBits_cancel_right {k : ℕ} (u v : Fin k → Bool) :
    xorBits (xorBits u v) v = u := by
  funext i; unfold xorBits; cases u i <;> cases v i <;> rfl

def xorBitsEquiv {k : ℕ} (v : Fin k → Bool) : Equiv.Perm (Fin k → Bool) where
  toFun u := xorBits u v
  invFun u := xorBits u v
  left_inv u := xorBits_cancel_right u v
  right_inv u := xorBits_cancel_right u v

/-- List-foldl bit packer matching `bitsToNat`, convenient for `Primrec`. -/
def packBits (k : ℕ) (f : ℕ → Bool) : ℕ :=
  (List.range k).foldl (fun acc i => if f i then acc + 2 ^ i else acc) 0

theorem packBits_eq_bitsToNat (k : ℕ) (f : ℕ → Bool) :
    packBits k f = bitsToNat (fun i : Fin k => f i.val) := by
  unfold packBits
  suffices ∀ (n : ℕ) (acc : ℕ),
      (List.range n).foldl (fun a i => if f i then a + 2 ^ i else a) acc =
        acc + bitsToNat (fun i : Fin n => f i.val) by
    simpa using this k 0
  intro n
  induction n with
  | zero => intro acc; simp [bitsToNat]
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, bitsToNat_snoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

lemma primrec_packBits {α : Type*} [Primcodable α] {fk : α → ℕ} {ff : α → ℕ → Bool}
    (hk : Primrec fk) (hf : Primrec₂ ff) :
    Primrec (fun a => packBits (fk a) (ff a)) := by
  unfold packBits
  have hcond : PrimrecPred (fun p : α × ℕ × ℕ => ff p.1 p.2.2 = true) :=
    Primrec.eq.comp (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => if ff a p.2 then p.1 + 2 ^ p.2 else p.1) := by
    refine Primrec₂.of_eq
      (Primrec.ite hcond
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (primrec_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd)).to₂ fun a p => ?_
    cases ff a p.2 <;> simp
  exact Primrec.list_foldl (Primrec.list_range.comp hk) (Primrec.const 0) hstep

/-- Natural-number bit test `(x / 2^i) % 2 == 1`. -/
def testBitNat (x i : ℕ) : Bool := decide ((x / 2 ^ i) % 2 = 1)

lemma primrec_testBitNat : Primrec₂ testBitNat := by
  have hpred : PrimrecPred (fun p : ℕ × ℕ => (p.1 / 2 ^ p.2) % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)
  refine Primrec₂.of_eq (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).to₂ fun x i => ?_
  unfold testBitNat
  by_cases h : (x / 2 ^ i) % 2 = 1 <;> simp [h]

/-- Natural-number pointwise XOR on `k`-bit integers. -/
def xorBitsNat (k x y : ℕ) : ℕ :=
  packBits k (fun i => Bool.xor (testBitNat x i) (testBitNat y i))

theorem xorBitsNat_eq {k : ℕ} (u v : Fin k → Bool) :
    xorBitsNat k (bitsToNat u) (bitsToNat v) = bitsToNat (xorBits u v) := by
  unfold xorBitsNat
  rw [packBits_eq_bitsToNat]
  congr 1; funext i
  have hu := congrFun (natToBits_bitsToNat u) i
  have hv := congrFun (natToBits_bitsToNat v) i
  simp only [testBitNat, natToBits] at hu hv ⊢
  rw [hu, hv]; rfl

lemma primrec_bool_xor : Primrec₂ Bool.xor := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = p.2 then false else true) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const false) (Primrec.const true)
  refine Primrec₂.of_eq h.to₂ fun a b => ?_
  cases a <;> cases b <;> rfl

lemma primrec_xorBitsNat {α : Type*} [Primcodable α] {fk fx fy : α → ℕ}
    (hk : Primrec fk) (hx : Primrec fx) (hy : Primrec fy) :
    Primrec (fun a => xorBitsNat (fk a) (fx a) (fy a)) := by
  unfold xorBitsNat
  refine primrec_packBits hk ?_
  exact (primrec_bool_xor.comp
    (primrec_testBitNat.comp (hx.comp Primrec.fst) Primrec.snd)
    (primrec_testBitNat.comp (hy.comp Primrec.fst) Primrec.snd)).to₂

/-! ## Section 2: Three perfect matchings on `Fin 4` and constant-sum label separation -/

/-- The three perfect matchings on `Fin 4`:
`r = 0`: `01 | 23`, `r = 1`: `02 | 13`, `r = 2`: `03 | 12`. -/
def partnerFun (r : Fin 3) (a : Fin 4) : Fin 4 :=
  match r with
  | 0 => xor4 a 1
  | 1 => xor4 a 2
  | 2 => xor4 a 3

theorem partnerFun_involutive (r : Fin 3) (a : Fin 4) :
    partnerFun r (partnerFun r a) = a := by
  fin_cases r <;> fin_cases a <;> decide

theorem partnerFun_ne (r : Fin 3) (a : Fin 4) : partnerFun r a ≠ a := by
  fin_cases r <;> fin_cases a <;> decide

/-- Each perfect matching as a fixed-point-free involution on `Fin 4`. -/
def partner (r : Fin 3) : Equiv.Perm (Fin 4) where
  toFun := partnerFun r
  invFun := partnerFun r
  left_inv := partnerFun_involutive r
  right_inv := partnerFun_involutive r

theorem partner_ne (r : Fin 3) (a : Fin 4) : partner r a ≠ a :=
  partnerFun_ne r a

theorem partner_self (r : Fin 3) (a : Fin 4) : partner r (partner r a) = a :=
  partnerFun_involutive r a

/-- The matching pairing two distinct symbols `a ≠ b` (returns `0` on the diagonal). -/
def matchOf (a b : Fin 4) : Fin 3 :=
  match xor4 a b with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

theorem matchOf_comm (a b : Fin 4) : matchOf a b = matchOf b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem partner_matchOf {a b : Fin 4} (h : a ≠ b) : partner (matchOf a b) a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [partner, partnerFun, matchOf, xor4]

theorem matchOf_partner (r : Fin 3) (a : Fin 4) : matchOf a (partner r a) = r := by
  fin_cases r <;> fin_cases a <;> decide

/-- Pair index `0` or `1` of symbol `a` in matching `r`. -/
def pairId (r : Fin 3) (a : Fin 4) : Fin 2 :=
  match r, a with
  | 0, 0 | 0, 1 => 0
  | 0, 2 | 0, 3 => 1
  | 1, 0 | 1, 2 => 0
  | 1, 1 | 1, 3 => 1
  | 2, 0 | 2, 3 => 0
  | 2, 1 | 2, 2 => 1

theorem pairId_eq_iff (r : Fin 3) (a b : Fin 4) :
    pairId r a = pairId r b ↔ a = b ∨ b = partner r a := by
  fin_cases r <;> fin_cases a <;> fin_cases b <;> decide

/-- The permutation of the three matchings induced by any `σ : Equiv.Perm (Fin 4)`. -/
def permMatchingFun (σ : Equiv.Perm (Fin 4)) (r : Fin 3) : Fin 3 :=
  matchOf (σ 0) (σ (partner r 0))

theorem permMatchingFun_partner (σ : Equiv.Perm (Fin 4)) (r : Fin 3) (a : Fin 4) :
    partner (permMatchingFun σ r) (σ a) = σ (partner r a) := by
  -- Both `{σ 0, σ (partner r 0)}` and its complement are the two pairs of `permMatchingFun σ r`.
  set r' := permMatchingFun σ r
  have hne0 : σ 0 ≠ σ (partner r 0) := fun h => partner_ne r 0 (σ.injective h.symm)
  have h0 : partner r' (σ 0) = σ (partner r 0) := partner_matchOf hne0
  have h1 : partner r' (σ (partner r 0)) = σ 0 := by rw [← h0, partner_self]
  by_cases ha0 : a = 0
  · subst ha0; exact h0
  by_cases ha1 : a = partner r 0
  · subst ha1; rw [partner_self]; exact h1
  -- Otherwise `a` and `partner r a` are the two elements of `Fin 4 \ {0, partner r 0}`.
  set x := partner r' (σ a)
  have hx_ne_a : x ≠ σ a := partner_ne r' (σ a)
  have hx_ne_0 : x ≠ σ 0 := by
    intro h
    have : σ a = partner r' (σ 0) := by rw [← h, partner_self]
    rw [h0] at this
    exact ha1 (σ.injective this)
  have hx_ne_1 : x ≠ σ (partner r 0) := by
    intro h
    have : σ a = partner r' (σ (partner r 0)) := by rw [← h, partner_self]
    rw [h1] at this
    exact ha0 (σ.injective this)
  -- Since `σ` is surjective, `x = σ y` for some `y ∉ {0, partner r 0, a}`, so `y = partner r a`.
  have hy : σ.symm x = partner r a := by
    have hy0 : σ.symm x ≠ 0 := fun h => hx_ne_0 (by simpa using congrArg σ h)
    have hy1 : σ.symm x ≠ partner r 0 := fun h => hx_ne_1 (by simpa using congrArg σ h)
    have hya : σ.symm x ≠ a := fun h => hx_ne_a (by simpa using congrArg σ h)
    generalize hsy : σ.symm x = y at hy0 hy1 hya
    fin_cases r <;> fin_cases a <;> fin_cases y <;> simp_all [partner, partnerFun, xor4]
  simpa using congrArg σ hy

theorem permMatchingFun_matchOf (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (h : a ≠ b) :
    matchOf (σ a) (σ b) = permMatchingFun σ (matchOf a b) := by
  have hb : b = partner (matchOf a b) a := (partner_matchOf h).symm
  conv_lhs => rw [hb, ← permMatchingFun_partner]
  exact matchOf_partner _ _

theorem permMatchingFun_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (permMatchingFun σ) := by
  intro r₁ r₂ heq
  have h1 := permMatchingFun_partner σ r₁ 0
  have h2 := permMatchingFun_partner σ r₂ 0
  rw [heq] at h1
  have h3 : partner r₁ 0 = partner r₂ 0 := σ.injective (h1.symm.trans h2)
  fin_cases r₁ <;> fin_cases r₂ <;> simp_all [partner, partnerFun, xor4]

/-- Induced bijection on `Fin 3` from any symbol permutation `σ : Equiv.Perm (Fin 4)`. -/
def permMatching (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 3) where
  toFun := permMatchingFun σ
  invFun := permMatchingFun σ.symm
  left_inv r := by
    apply permMatchingFun_injective σ
    have h1 := permMatchingFun_partner σ.symm (permMatchingFun σ r) (σ 0)
    rw [Equiv.symm_apply_apply, permMatchingFun_partner, Equiv.symm_apply_apply] at h1
    have h2 : partner (permMatchingFun σ.symm (permMatchingFun σ r)) 0 = partner r 0 := h1
    have h3 : permMatchingFun σ.symm (permMatchingFun σ r) = r := by
      generalize permMatchingFun σ.symm (permMatchingFun σ r) = q at h2
      fin_cases q <;> fin_cases r <;> simp_all [partner, partnerFun, xor4]
    rw [h3]
  right_inv r := by
    have h1 := permMatchingFun_partner σ (permMatchingFun σ.symm r) (σ.symm 0)
    rw [Equiv.apply_symm_apply, permMatchingFun_partner, Equiv.apply_symm_apply] at h1
    generalize permMatchingFun σ (permMatchingFun σ.symm r) = q at h1
    fin_cases q <;> fin_cases r <;> simp_all [partner, partnerFun, xor4]

theorem permMatching_partner (σ : Equiv.Perm (Fin 4)) (r : Fin 3) (a : Fin 4) :
    partner (permMatching σ r) (σ a) = σ (partner r a) :=
  permMatchingFun_partner σ r a

theorem permMatching_matchOf (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (h : a ≠ b) :
    matchOf (σ a) (σ b) = permMatching σ (matchOf a b) :=
  permMatchingFun_matchOf σ h

/-- Matching weight `w_{l, r}` for label `l : Fin L` (1-based `ℓ = l.val + 1`) and `w = 4 * L`. -/
def matchWeight (L : ℕ) (l : Fin L) (r : Fin 3) : ℕ :=
  match r with
  | 0 => 0
  | 1 => l.val + 1
  | 2 => 4 * L - (l.val + 1)

/-- Off-diagonal term `t_l(r) = w - w_{l, r}` for label `l : Fin L` and matching `r : Fin 3`. -/
def tVal (L : ℕ) (l : Fin L) (r : Fin 3) : ℕ :=
  match r with
  | 0 => 4 * L
  | 1 => 4 * L - (l.val + 1)
  | 2 => l.val + 1

theorem tVal_eq_sub_matchWeight {L : ℕ} (l : Fin L) (r : Fin 3) :
    tVal L l r = 4 * L - matchWeight L l r := by
  have hl : l.val + 1 ≤ 4 * L := by omega
  fin_cases r <;> (simp [tVal, matchWeight]; try omega)

theorem tVal_le_w {L : ℕ} (l : Fin L) (r : Fin 3) : tVal L l r ≤ 4 * L := by
  fin_cases r <;> (simp [tVal]; try omega)

theorem tVal_sum {L : ℕ} (l : Fin L) : ∑ r : Fin 3, (tVal L l r : ℤ) = 8 * (L : ℤ) := by
  have hl : l.val + 1 ≤ L := l.isLt
  rw [Fin.sum_univ_three]
  simp only [tVal]
  omega

/-- Constant-sum label separation (Section 3):
under ANY symbol permutation `σ : Equiv.Perm (Fin 4)`, some matching `r` gives
`t_l(r) - t_{l'}(permMatching σ r) ≥ 1_{l ≠ l'}`. -/
theorem exists_separating_matching {L : ℕ} (l l' : Fin L) (σ : Equiv.Perm (Fin 4)) :
    ∃ r : Fin 3, (if l ≠ l' then (1 : ℤ) else 0) ≤
      (tVal L l r : ℤ) - (tVal L l' (permMatching σ r) : ℤ) := by
  let π := permMatching σ
  let Δ : Fin 3 → ℤ := fun r => (tVal L l r : ℤ) - (tVal L l' (π r) : ℤ)
  have hsum : ∑ r : Fin 3, Δ r = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, tVal_sum]
    have hperm : ∑ r : Fin 3, (tVal L l' (π r) : ℤ) = ∑ r : Fin 3, (tVal L l' r : ℤ) :=
      Equiv.sum_comp π (fun r => (tVal L l' r : ℤ))
    rw [hperm, tVal_sum, sub_self]
  have h012 : Δ 0 + Δ 1 + Δ 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
  by_cases hne : l ≠ l'
  · rw [ite_eq_left hne]
    by_contra hall
    push Not at hall
    have hle0 : ∀ r : Fin 3, Δ r ≤ 0 := fun r => by dsimp only [Δ]; linarith [hall r]
    have hzero : Δ 2 = 0 := by
      have := hle0 0; have := hle0 1; have := hle0 2; omega
    have h2 : tVal L l 2 = tVal L l' (π 2) := by
      dsimp only [Δ] at hzero; omega
    have hl : l.val + 1 ≤ L := l.isLt
    have hl' : l'.val + 1 ≤ L := l'.isLt
    have hpi2 : π 2 = 2 := by
      generalize hp : π 2 = q at h2
      fin_cases q
      · simp [tVal] at h2; omega
      · simp [tVal] at h2; omega
      · rfl
    rw [hpi2] at h2
    simp only [tVal] at h2
    exact hne (Fin.ext (by omega))
  · rw [ite_eq_right hne]
    by_contra hall
    push Not at hall
    have hlt : ∀ r : Fin 3, Δ r < 0 := fun r => hall r
    have := hlt 0; have := hlt 1; have := hlt 2
    omega

/-- Quantitative constant-sum label separation (Section 3):
under ANY symbol permutation `σ : Equiv.Perm (Fin 4)`, some matching `r` achieves at least
the full label distance `|(l.val : ℤ) - (l'.val : ℤ)| ≤ t_l(r) - t_{l'}(permMatching σ r)`. -/
theorem exists_separating_matching_abs {L : ℕ} (l l' : Fin L) (σ : Equiv.Perm (Fin 4)) :
    ∃ r : Fin 3, |(l.val : ℤ) - (l'.val : ℤ)| ≤
      (tVal L l r : ℤ) - (tVal L l' (permMatching σ r) : ℤ) := by
  let π := permMatching σ
  let Δ : Fin 3 → ℤ := fun r => (tVal L l r : ℤ) - (tVal L l' (π r) : ℤ)
  have hsum : ∑ r : Fin 3, Δ r = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, tVal_sum]
    have hperm : ∑ r : Fin 3, (tVal L l' (π r) : ℤ) = ∑ r : Fin 3, (tVal L l' r : ℤ) :=
      Equiv.sum_comp π (fun r => (tVal L l' r : ℤ))
    rw [hperm, tVal_sum, sub_self]
  have h012 : Δ 0 + Δ 1 + Δ 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
  have hl : l.val + 1 ≤ L := l.isLt
  have hl' : l'.val + 1 ≤ L := l'.isLt
  by_cases h2 : π 2 = 2
  · by_cases h0 : π 0 = 0
    · have h1 : π 1 = 1 := by
        generalize hp1 : π 1 = q
        have hne0 : q ≠ 0 := by
          rw [← hp1, ← h0]; exact fun h => absurd (π.injective h) (by decide)
        have hne2 : q ≠ 2 := by
          rw [← hp1, ← h2]; exact fun h => absurd (π.injective h) (by decide)
        fin_cases q <;> simp_all
      have hΔ1 : (tVal L l 1 : ℤ) - (tVal L l' (π 1) : ℤ) = (l'.val : ℤ) - (l.val : ℤ) := by
        simp only [h1, tVal]; omega
      have hΔ2 : (tVal L l 2 : ℤ) - (tVal L l' (π 2) : ℤ) = (l.val : ℤ) - (l'.val : ℤ) := by
        simp only [h2, tVal]; omega
      by_cases hle : (l'.val : ℤ) ≤ (l.val : ℤ)
      · exact ⟨2, by change |(l.val : ℤ) - (l'.val : ℤ)| ≤ (tVal L l 2 : ℤ) - (tVal L l' (π 2) : ℤ); rw [hΔ2, abs_of_nonneg (by omega)]⟩
      · exact ⟨1, by change |(l.val : ℤ) - (l'.val : ℤ)| ≤ (tVal L l 1 : ℤ) - (tVal L l' (π 1) : ℤ); rw [hΔ1, abs_of_neg (by omega)]; omega⟩
    · have h01 : π 0 = 1 := by
        generalize hp0 : π 0 = q at h0
        have hne2 : q ≠ 2 := by
          rw [← hp0, ← h2]; exact fun h => absurd (π.injective h) (by decide)
        fin_cases q <;> simp_all
      have hΔ0 : (tVal L l 0 : ℤ) - (tVal L l' (π 0) : ℤ) = (l'.val : ℤ) + 1 := by
        simp only [h01, tVal]; omega
      have hΔ2 : (tVal L l 2 : ℤ) - (tVal L l' (π 2) : ℤ) = (l.val : ℤ) - (l'.val : ℤ) := by
        simp only [h2, tVal]; omega
      by_cases hle : (l'.val : ℤ) ≤ (l.val : ℤ)
      · exact ⟨2, by change |(l.val : ℤ) - (l'.val : ℤ)| ≤ (tVal L l 2 : ℤ) - (tVal L l' (π 2) : ℤ); rw [hΔ2, abs_of_nonneg (by omega)]⟩
      · exact ⟨0, by change |(l.val : ℤ) - (l'.val : ℤ)| ≤ (tVal L l 0 : ℤ) - (tVal L l' (π 0) : ℤ); rw [hΔ0, abs_of_neg (by omega)]; omega⟩
  · have hΔ2 : Δ 2 ≤ -(2 * (L : ℤ)) := by
      dsimp only [Δ]
      generalize hp2 : π 2 = q at h2
      fin_cases q
      · simp only [tVal]; omega
      · simp only [tVal]; omega
      · exact absurd rfl h2
    by_cases h01 : Δ 1 ≤ Δ 0
    · refine ⟨0, ?_⟩
      change |(l.val : ℤ) - (l'.val : ℤ)| ≤ Δ 0
      have hL : (L : ℤ) ≤ Δ 0 := by omega
      rw [abs_le]; constructor <;> omega
    · refine ⟨1, ?_⟩
      change |(l.val : ℤ) - (l'.val : ℤ)| ≤ Δ 1
      have hL : (L : ℤ) ≤ Δ 1 := by omega
      rw [abs_le]; constructor <;> omega

/-- Pairwise off-diagonal distance `t_l(a, a')` and full distance `d_l(a, a')` from eq. (3). -/
def tDist (L : ℕ) (l : Fin L) (a a' : Fin 4) : ℕ :=
  if a = a' then 0 else tVal L l (matchOf a a')

def dDist (L m : ℕ) (l : Fin L) (a a' : Fin 4) : ℕ :=
  (if a = a' then 0 else m) + tDist L l a a'

@[simp] theorem tDist_self {L : ℕ} (l : Fin L) (a : Fin 4) : tDist L l a a = 0 := by
  simp [tDist]

@[simp] theorem dDist_self {L m : ℕ} (l : Fin L) (a : Fin 4) : dDist L m l a a = 0 := by
  simp [dDist]

theorem tDist_le_w {L : ℕ} (l : Fin L) (a a' : Fin 4) : tDist L l a a' ≤ 4 * L := by
  unfold tDist; split_ifs
  · exact Nat.zero_le _
  · exact tVal_le_w l _

theorem dDist_le {L m : ℕ} (l : Fin L) (a a' : Fin 4) : dDist L m l a a' ≤ m + 4 * L := by
  unfold dDist
  have ht := tDist_le_w l a a'
  split_ifs <;> omega

theorem dDist_le_ite_add_w {L m : ℕ} (l : Fin L) (a a' : Fin 4) :
    dDist L m l a a' ≤ (if a = a' then 0 else m) + 4 * L :=
  Nat.add_le_add_left (tDist_le_w l a a') _

theorem m_le_dDist_of_ne {L m : ℕ} (l : Fin L) {a a' : Fin 4} (h : a ≠ a') :
    m ≤ dDist L m l a a' := by
  simp [dDist, h]

theorem dDist_partner {L m : ℕ} (l : Fin L) (r : Fin 3) (a : Fin 4) :
    dDist L m l a (partner r a) = m + tVal L l r := by
  have hne : a ≠ partner r a := (partner_ne r a).symm
  simp [dDist, tDist, hne, matchOf_partner]

theorem dDist_partner_perm {L m : ℕ} (l : Fin L) (σ : Equiv.Perm (Fin 4)) (r : Fin 3) (a : Fin 4) :
    dDist L m l (σ a) (σ (partner r a)) = m + tVal L l (permMatching σ r) := by
  rw [← permMatching_partner, dDist_partner]

/-- Constant total distance sum over all ordered symbol pairs `(a, a') : Fin 4 × Fin 4`:
`∑_{a, a'} d_l(a, a') = 12 * m + 32 * L`, independent of the label `l`. -/
theorem dDist_sum_all {L m : ℕ} (l : Fin L) :
    ∑ a : Fin 4, ∑ a' : Fin 4, (dDist L m l a a' : ℤ) = 12 * (m : ℤ) + 32 * (L : ℤ) := by
  have hrow : ∀ a : Fin 4,
      ∑ a' : Fin 4, (dDist L m l a a' : ℤ) = 3 * (m : ℤ) + 8 * (L : ℤ) := by
    intro a
    have hl : l.val + 1 ≤ L := l.isLt
    have hsum : (tVal L l 0 : ℤ) + (tVal L l 1 : ℤ) + (tVal L l 2 : ℤ) = 8 * (L : ℤ) := by
      simpa [Fin.sum_univ_three] using tVal_sum l
    have h01 : matchOf (0 : Fin 4) 1 = 0 := by decide
    have h02 : matchOf (0 : Fin 4) 2 = 1 := by decide
    have h03 : matchOf (0 : Fin 4) 3 = 2 := by decide
    have h10 : matchOf (1 : Fin 4) 0 = 0 := by decide
    have h12 : matchOf (1 : Fin 4) 2 = 2 := by decide
    have h13 : matchOf (1 : Fin 4) 3 = 1 := by decide
    have h20 : matchOf (2 : Fin 4) 0 = 1 := by decide
    have h21 : matchOf (2 : Fin 4) 1 = 2 := by decide
    have h23 : matchOf (2 : Fin 4) 3 = 0 := by decide
    have h30 : matchOf (3 : Fin 4) 0 = 2 := by decide
    have h31 : matchOf (3 : Fin 4) 1 = 1 := by decide
    have h32 : matchOf (3 : Fin 4) 2 = 0 := by decide
    fin_cases a <;>
      simp [Fin.sum_univ_four, dDist, tDist, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32] <;>
      omega
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Section 3: Overlapping bit-position layout and probe `P_l(X, a)` -/

/-- Number of base slots per table (multiplied by `J` to get `F = J * (4*m + 2*w)`). -/
def slotCount (L m : ℕ) : ℕ := 4 * m + 2 * (4 * L)

/-- Number of base slots read per probe (multiplied by `J` to get `h = J * (m + w)`). -/
def readCount (L m : ℕ) : ℕ := m + 4 * L

/-- Full table bit width `F = J * (4*m + 2*w)`. -/
def tableBits (L m J : ℕ) : ℕ := J * slotCount L m

/-- Full probe bit width `h = J * (m + w)`. -/
def probeBits (L m J : ℕ) : ℕ := J * readCount L m

/-- Raw natural-number pair index for matching `1` (`02 | 13`) and matching `2` (`03 | 12`). -/
def pairId1Nat (a : ℕ) : ℕ := if a = 0 ∨ a = 2 then 0 else 1
def pairId2Nat (a : ℕ) : ℕ := if a = 0 ∨ a = 3 then 0 else 1

theorem pairId1Nat_eq (a : Fin 4) : pairId1Nat a.val = (pairId 1 a).val := by
  fin_cases a <;> decide

theorem pairId2Nat_eq (a : Fin 4) : pairId2Nat a.val = (pairId 2 a).val := by
  fin_cases a <;> decide

/-- Raw natural-number base slot position read at index `k < m + 4*L` for label `l < L`, symbol `a < 4`. -/
def probePosNat (L m l a k : ℕ) : ℕ :=
  let ell := l + 1
  if k < m then
    a * m + k
  else if k < m + ell then
    4 * m + pairId1Nat a * ell + (k - m)
  else
    4 * m + 2 * ell + pairId2Nat a * (4 * L - ell) + (k - (m + ell))

theorem probePosNat_lt {L m : ℕ} (l : Fin L) (a : Fin 4) (k : Fin (readCount L m)) :
    probePosNat L m l.val a.val k.val < slotCount L m := by
  dsimp only [probePosNat, slotCount, readCount]
  have hl : l.val + 1 ≤ L := l.isLt
  have ha : a.val < 4 := a.isLt
  have hk : k.val < m + 4 * L := k.isLt
  have hp1 : pairId1Nat a.val ≤ 1 := by unfold pairId1Nat; split_ifs <;> omega
  have hp2 : pairId2Nat a.val ≤ 1 := by unfold pairId2Nat; split_ifs <;> omega
  split_ifs with h1 h2
  · have : a.val * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
    omega
  · have : pairId1Nat a.val * (l.val + 1) ≤ l.val + 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with h | h <;> simp [h]
    omega
  · have : pairId2Nat a.val * (4 * L - (l.val + 1)) ≤ 4 * L - (l.val + 1) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2 with h | h <;> simp [h]
    omega

/-- Base slot position map `Fin (m + w) → Fin (4*m + 2*w)`. -/
def probePos (L m : ℕ) (l : Fin L) (a : Fin 4) (k : Fin (readCount L m)) :
    Fin (slotCount L m) :=
  ⟨probePosNat L m l.val a.val k.val, probePosNat_lt l a k⟩

theorem probePos_injective {L m : ℕ} (l : Fin L) (a : Fin 4) :
    Function.Injective (probePos L m l a) := by
  intro k₁ k₂ heq
  have h := congrArg Fin.val heq
  simp only [probePos, probePosNat] at h
  have hl : l.val + 1 ≤ L := l.isLt
  have ha : a.val < 4 := a.isLt
  have hk1 : k₁.val < m + 4 * L := k₁.isLt
  have hk2 : k₂.val < m + 4 * L := k₂.isLt
  have hp1 : pairId1Nat a.val ≤ 1 := by unfold pairId1Nat; split_ifs <;> omega
  have hp2 : pairId2Nat a.val ≤ 1 := by unfold pairId2Nat; split_ifs <;> omega
  have ham : a.val * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
  have hpm1 : pairId1Nat a.val * (l.val + 1) ≤ l.val + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with h' | h' <;> simp [h']
  apply Fin.ext
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> omega

/-- Base slot set read by `(l, a)`. -/
def probeSet (L m : ℕ) (l : Fin L) (a : Fin 4) : Finset (Fin (slotCount L m)) :=
  Finset.univ.image (probePos L m l a)

theorem card_probeSet {L m : ℕ} (l : Fin L) (a : Fin 4) :
    (probeSet L m l a).card = readCount L m := by
  unfold probeSet
  rw [Finset.card_image_of_injective _ (probePos_injective l a), Finset.card_fin]

/-- Exact characterization of the intersection `probeSet l a ∩ probeSet l a'` for `a ≠ a'`. -/
theorem card_probeSet_inter_of_ne {L m : ℕ} (l : Fin L) {a a' : Fin 4} (hne : a ≠ a') :
    (probeSet L m l a ∩ probeSet L m l a').card = matchWeight L l (matchOf a a') := by
  have hl : l.val + 1 ≤ L := l.isLt
  have ha : a.val < 4 := a.isLt
  have ha' : a'.val < 4 := a'.isLt
  have hane : a.val ≠ a'.val := fun h => hne (Fin.ext h)
  have hp1 : pairId1Nat a.val ≤ 1 := by unfold pairId1Nat; split_ifs <;> omega
  have hp1' : pairId1Nat a'.val ≤ 1 := by unfold pairId1Nat; split_ifs <;> omega
  have hp2 : pairId2Nat a.val ≤ 1 := by unfold pairId2Nat; split_ifs <;> omega
  have hp2' : pairId2Nat a'.val ≤ 1 := by unfold pairId2Nat; split_ifs <;> omega
  -- Helper: when does `probePos l a k ∈ probeSet l a'`?
  have hmem_iff : ∀ k : Fin (readCount L m),
      probePos L m l a k ∈ probeSet L m l a' ↔
        (m ≤ k.val ∧ k.val < m + (l.val + 1) ∧ pairId 1 a = pairId 1 a') ∨
        (m + (l.val + 1) ≤ k.val ∧ pairId 2 a = pairId 2 a') := by
    intro k
    constructor
    · intro hm
      rcases Finset.mem_image.mp hm with ⟨k', _, hk'⟩
      have h := congrArg Fin.val hk'
      simp only [probePos, probePosNat] at h
      have hk : k.val < m + 4 * L := k.isLt
      have hk'_lt : k'.val < m + 4 * L := k'.isLt
      have ham : a.val * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
      have ham' : a'.val * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
      have hpm1 : pairId1Nat a.val * (l.val + 1) ≤ l.val + 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with h' | h' <;> simp [h']
      have hpm1' : pairId1Nat a'.val * (l.val + 1) ≤ l.val + 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1' with h' | h' <;> simp [h']
      split_ifs at h with h1' h2' h3' h4' h5' h6'
      · -- Both in private chunks: `a'*m + k' = a*m + k` with `k, k' < m` forces `a' = a`.
        exfalso
        have hq : a'.val = a.val := by
          have := congrArg (· / m) h
          have hmpos : 0 < m := by omega
          rw [mul_comm a'.val m, mul_comm a.val m, Nat.mul_add_div hmpos, Nat.mul_add_div hmpos,
            Nat.div_eq_of_lt h1', Nat.div_eq_of_lt h2'] at this
          omega
        exact hane hq.symm
      · omega
      · omega
      · omega
      · -- Both in matching-1 chunks: forces `pairId 1 a = pairId 1 a'`.
        left
        refine ⟨by omega, by omega, ?_⟩
        apply Fin.ext
        rw [← pairId1Nat_eq, ← pairId1Nat_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with h1v | h1v <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1' with h1v' | h1v' <;>
          simp only [h1v, h1v'] at h ⊢ <;> omega
      · omega
      · omega
      · omega
      · -- Both in matching-2 chunks: forces `pairId 2 a = pairId 2 a'`.
        right
        refine ⟨by omega, ?_⟩
        apply Fin.ext
        rw [← pairId2Nat_eq, ← pairId2Nat_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2 with h2v | h2v <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2' with h2v' | h2v' <;>
          simp only [h2v, h2v'] at h ⊢ <;> omega
    · rintro (⟨h1, h2, hp⟩ | ⟨h1, hp⟩)
      · refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        apply Fin.ext
        simp only [probePos, probePosNat]
        have hp' : pairId1Nat a'.val = pairId1Nat a.val := by
          rw [pairId1Nat_eq, pairId1Nat_eq, hp]
        simp only [hp', show ¬(k.val < m) by omega, h2, ↓reduceIte]
      · refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        apply Fin.ext
        simp only [probePos, probePosNat]
        have hp' : pairId2Nat a'.val = pairId2Nat a.val := by
          rw [pairId2Nat_eq, pairId2Nat_eq, hp]
        simp only [hp', show ¬(k.val < m) by omega, show ¬(k.val < m + (l.val + 1)) by omega,
          ↓reduceIte]
  -- Map the intersection back to `Fin (readCount L m)` via injective `probePos L m l a`.
  have hinter_eq : probeSet L m l a ∩ probeSet L m l a' =
      (Finset.univ.filter (fun k : Fin (readCount L m) =>
        probePos L m l a k ∈ probeSet L m l a')).image (probePos L m l a) := by
    ext x
    simp only [Finset.mem_inter, probeSet, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, rfl⟩, hx⟩; exact ⟨k, hx, rfl⟩
    · rintro ⟨k, hx, rfl⟩; exact ⟨⟨k, rfl⟩, hx⟩
  rw [hinter_eq, Finset.card_image_of_injective _ (probePos_injective l a)]
  have h1iff : pairId 1 a = pairId 1 a' ↔ matchOf a a' = 1 := by
    rw [pairId_eq_iff, or_iff_right hne]
    constructor
    · intro h; rw [h, matchOf_partner]
    · intro h; rw [← h, partner_matchOf hne]
  have h2iff : pairId 2 a = pairId 2 a' ↔ matchOf a a' = 2 := by
    rw [pairId_eq_iff, or_iff_right hne]
    constructor
    · intro h; rw [h, matchOf_partner]
    · intro h; rw [← h, partner_matchOf hne]
  generalize hr : matchOf a a' = r
  fin_cases r
  · -- `r = 0`: neither matching 1 nor matching 2 agrees, so intersection is empty (`matchWeight = 0`).
    have hfilt : Finset.univ.filter (fun k : Fin (readCount L m) =>
        probePos L m l a k ∈ probeSet L m l a') = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hmem_iff, h1iff, h2iff, hr]; simp
    rw [hfilt, Finset.card_empty]; rfl
  · -- `r = 1`: `m ≤ k < m + (l + 1)`, cardinality `l + 1`.
    have hfilt : Finset.univ.filter (fun k : Fin (readCount L m) =>
        probePos L m l a k ∈ probeSet L m l a') =
        Finset.univ.filter (fun k : Fin (readCount L m) => m ≤ k.val ∧ k.val < m + (l.val + 1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, h1iff, h2iff, hr]
      simp
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun k : Fin (readCount L m) =>
        m ≤ k.val ∧ k.val < m + (l.val + 1))).card = l.val + 1 := by
      let f : Fin (l.val + 1) → Fin (readCount L m) := fun t => ⟨m + t.val, by unfold readCount; omega⟩
      have hfinj : Function.Injective f := fun t₁ t₂ ht => Fin.ext (by
        have := congrArg Fin.val ht; dsimp [f] at this; omega)
      have himg : Finset.univ.filter (fun k : Fin (readCount L m) =>
          m ≤ k.val ∧ k.val < m + (l.val + 1)) = Finset.univ.image f := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨k.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; exact ⟨by omega, by omega⟩
      rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    rw [hcard]; rfl
  · -- `r = 2`: `m + (l + 1) ≤ k < m + 4*L`, cardinality `4*L - (l + 1)`.
    have hfilt : Finset.univ.filter (fun k : Fin (readCount L m) =>
        probePos L m l a k ∈ probeSet L m l a') =
        Finset.univ.filter (fun k : Fin (readCount L m) => m + (l.val + 1) ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, h1iff, h2iff, hr]
      simp
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun k : Fin (readCount L m) =>
        m + (l.val + 1) ≤ k.val)).card = 4 * L - (l.val + 1) := by
      let f : Fin (4 * L - (l.val + 1)) → Fin (readCount L m) :=
        fun t => ⟨m + (l.val + 1) + t.val, by unfold readCount; omega⟩
      have hfinj : Function.Injective f := fun t₁ t₂ ht => Fin.ext (by
        have := congrArg Fin.val ht; dsimp [f] at this; omega)
      have himg : Finset.univ.filter (fun k : Fin (readCount L m) =>
          m + (l.val + 1) ≤ k.val) = Finset.univ.image f := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        have hk : k.val < m + 4 * L := k.isLt
        constructor
        · intro h1; exact ⟨⟨k.val - (m + (l.val + 1)), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; omega
      rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    rw [hcard]; rfl

/-- Exact union size for base slots: `|probeSet l a ∪ probeSet l a'| = (m + w) + d_l(a, a')`. -/
theorem card_probeSet_union {L m : ℕ} (l : Fin L) (a a' : Fin 4) :
    (probeSet L m l a ∪ probeSet L m l a').card = readCount L m + dDist L m l a a' := by
  by_cases h : a = a'
  · subst h
    rw [Finset.union_idempotent, card_probeSet, dDist_self, add_zero]
  · have hinc := Finset.card_union_add_card_inter (probeSet L m l a) (probeSet L m l a')
    rw [card_probeSet, card_probeSet, card_probeSet_inter_of_ne l h] at hinc
    have htw := tVal_eq_sub_matchWeight l (matchOf a a')
    have hmw : matchWeight L l (matchOf a a') ≤ 4 * L := by
      have hl : l.val + 1 ≤ L := l.isLt
      generalize matchOf a a' = r
      fin_cases r <;> (simp [matchWeight]; try omega)
    simp only [dDist, tDist, h, ↓reduceIte, readCount] at hinc ⊢
    omega

/-- Full bit position map `Fin h → Fin F` repeating the base slots `J` times. -/
def fullProbePosNat (L m l a idx : ℕ) : ℕ :=
  (idx / readCount L m) * slotCount L m + probePosNat L m l a (idx % readCount L m)

theorem fullProbePosNat_lt {L m J : ℕ} (l : Fin L) (a : Fin 4) (idx : Fin (probeBits L m J)) :
    fullProbePosNat L m l.val a.val idx.val < tableBits L m J := by
  have hrc_pos : 0 < readCount L m := by
    have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
    unfold readCount; omega
  have hq : idx.val / readCount L m < J := by
    have hi : idx.val < J * readCount L m := idx.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : idx.val % readCount L m < readCount L m := Nat.mod_lt _ hrc_pos
  have hp : probePosNat L m l.val a.val (idx.val % readCount L m) < slotCount L m :=
    probePosNat_lt l a ⟨idx.val % readCount L m, hr⟩
  unfold fullProbePosNat tableBits
  have hmul : (idx.val / readCount L m + 1) * slotCount L m ≤ J * slotCount L m :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
  rw [add_mul, one_mul] at hmul
  omega

def fullProbePos (L m J : ℕ) (l : Fin L) (a : Fin 4) (idx : Fin (probeBits L m J)) :
    Fin (tableBits L m J) :=
  ⟨fullProbePosNat L m l.val a.val idx.val, fullProbePosNat_lt l a idx⟩

theorem fullProbePos_injective {L m J : ℕ} (l : Fin L) (a : Fin 4) :
    Function.Injective (fullProbePos L m J l a) := by
  intro i₁ i₂ heq
  have hrc_pos : 0 < readCount L m := by
    have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
    unfold readCount; omega
  have hsc_pos : 0 < slotCount L m := by
    have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
    unfold slotCount; omega
  have h := congrArg Fin.val heq
  simp only [fullProbePos, fullProbePosNat] at h
  have hp1 : probePosNat L m l.val a.val (i₁.val % readCount L m) < slotCount L m :=
    probePosNat_lt l a ⟨i₁.val % readCount L m, Nat.mod_lt _ hrc_pos⟩
  have hp2 : probePosNat L m l.val a.val (i₂.val % readCount L m) < slotCount L m :=
    probePosNat_lt l a ⟨i₂.val % readCount L m, Nat.mod_lt _ hrc_pos⟩
  have hq : i₁.val / readCount L m = i₂.val / readCount L m := by
    have hd := congrArg (· / slotCount L m) h
    rw [mul_comm (i₁.val / readCount L m), mul_comm (i₂.val / readCount L m),
      Nat.mul_add_div hsc_pos, Nat.mul_add_div hsc_pos,
      Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hp2] at hd
    omega
  have hr_pos : probePos L m l a ⟨i₁.val % readCount L m, Nat.mod_lt _ hrc_pos⟩ =
      probePos L m l a ⟨i₂.val % readCount L m, Nat.mod_lt _ hrc_pos⟩ := by
    apply Fin.ext
    simp only [probePos]
    rw [hq] at h
    omega
  have hr : i₁.val % readCount L m = i₂.val % readCount L m :=
    congrArg Fin.val (probePos_injective l a hr_pos)
  apply Fin.ext
  have h1 := Nat.div_add_mod' i₁.val (readCount L m)
  have h2 := Nat.div_add_mod' i₂.val (readCount L m)
  rw [hq, hr] at h1
  exact h1.symm.trans h2

/-- Full bit-position set read by `P_l(X, a)`. -/
def fullProbeSet (L m J : ℕ) (l : Fin L) (a : Fin 4) : Finset (Fin (tableBits L m J)) :=
  Finset.univ.image (fullProbePos L m J l a)

theorem card_fullProbeSet {L m J : ℕ} (l : Fin L) (a : Fin 4) :
    (fullProbeSet L m J l a).card = probeBits L m J := by
  unfold fullProbeSet
  rw [Finset.card_image_of_injective _ (fullProbePos_injective l a), Finset.card_fin]

/-- Exact full union size: `|fullProbeSet l a ∪ fullProbeSet l a'| = h + J * d_l(a, a')`. -/
theorem card_fullProbeSet_union {L m J : ℕ} (l : Fin L) (a a' : Fin 4) :
    (fullProbeSet L m J l a ∪ fullProbeSet L m J l a').card =
      probeBits L m J + J * dDist L m l a a' := by
  have hrc_pos : 0 < readCount L m := by
    have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
    unfold readCount; omega
  have hsc_pos : 0 < slotCount L m := by
    have hL : 0 < L := Nat.zero_lt_of_lt l.isLt
    unfold slotCount; omega
  let e : Fin J × Fin (slotCount L m) ≃ Fin (tableBits L m J) := finProdFinEquiv
  have he_val : ∀ (q : Fin J) (u : Fin (slotCount L m)),
      (e (q, u)).val = q.val * slotCount L m + u.val := by
    intro q u
    change u.val + slotCount L m * q.val = q.val * slotCount L m + u.val
    ring
  have himg : fullProbeSet L m J l a ∪ fullProbeSet L m J l a' =
      (Finset.univ ×ˢ (probeSet L m l a ∪ probeSet L m l a')).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, fullProbeSet, probeSet, Finset.mem_image]
    constructor
    · rintro (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · refine ⟨(⟨idx.val / readCount L m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.isLt)⟩,
          probePos L m l a ⟨idx.val % readCount L m, Nat.mod_lt _ hrc_pos⟩),
          Or.inl ⟨_, rfl⟩, ?_⟩
        apply Fin.ext; rw [he_val]; rfl
      · refine ⟨(⟨idx.val / readCount L m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.isLt)⟩,
          probePos L m l a' ⟨idx.val % readCount L m, Nat.mod_lt _ hrc_pos⟩),
          Or.inr ⟨_, rfl⟩, ?_⟩
        apply Fin.ext; rw [he_val]; rfl
    · rintro ⟨⟨q, u⟩, (⟨k, rfl⟩ | ⟨k, rfl⟩), rfl⟩
      · left
        let idx : Fin (probeBits L m J) := ⟨q.val * readCount L m + k.val, by
          unfold probeBits
          have hmul : (q.val + 1) * readCount L m ≤ J * readCount L m :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
          rw [add_mul, one_mul] at hmul; omega⟩
        refine ⟨idx, ?_⟩
        apply Fin.ext
        rw [he_val]
        simp only [fullProbePos, fullProbePosNat, probePos, idx]
        rw [mul_comm q.val (readCount L m), Nat.mul_add_div hrc_pos, Nat.div_eq_of_lt k.isLt,
          add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      · right
        let idx : Fin (probeBits L m J) := ⟨q.val * readCount L m + k.val, by
          unfold probeBits
          have hmul : (q.val + 1) * readCount L m ≤ J * readCount L m :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
          rw [add_mul, one_mul] at hmul; omega⟩
        refine ⟨idx, ?_⟩
        apply Fin.ext
        rw [he_val]
        simp only [fullProbePos, fullProbePosNat, probePos, idx]
        rw [mul_comm q.val (readCount L m), Nat.mul_add_div hrc_pos, Nat.div_eq_of_lt k.isLt,
          add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  rw [himg, Finset.card_map, Finset.card_product, Finset.card_fin, card_probeSet_union]
  unfold probeBits
  ring

/-- The 4-choice overlapping probe `P_l(X, a)` returning `h = J * (m + 4*L)` bits. -/
def probe (L m J : ℕ) (l : Fin L) (X : Fin (tableBits L m J) → Bool) (a : Fin 4) :
    Fin (probeBits L m J) → Bool :=
  fun idx => X (fullProbePos L m J l a idx)

/-- Raw natural-number version of `probe` on packed `F`-bit tables, returning packed `h`-bit integer. -/
def rawProbe (L m J l X a : ℕ) : ℕ :=
  packBits (probeBits L m J) (fun idx => testBitNat X (fullProbePosNat L m l a idx))

theorem rawProbe_eq {L m J : ℕ} (l : Fin L) (X : Fin (tableBits L m J) → Bool) (a : Fin 4) :
    rawProbe L m J l.val (bitsToNat X) a.val = bitsToNat (probe L m J l X a) := by
  unfold rawProbe
  rw [packBits_eq_bitsToNat]
  congr 1; funext idx
  exact congrFun (natToBits_bitsToNat X) (fullProbePos L m J l a idx)

lemma primrec_pairId1Nat : Primrec pairId1Nat := by
  unfold pairId1Nat
  exact Primrec.ite
    ((Primrec.eq.comp Primrec.id (Primrec.const 0)).or (Primrec.eq.comp Primrec.id (Primrec.const 2)))
    (Primrec.const 0) (Primrec.const 1)

lemma primrec_pairId2Nat : Primrec pairId2Nat := by
  unfold pairId2Nat
  exact Primrec.ite
    ((Primrec.eq.comp Primrec.id (Primrec.const 0)).or (Primrec.eq.comp Primrec.id (Primrec.const 3)))
    (Primrec.const 0) (Primrec.const 1)

lemma primrec_probePosNat {α : Type*} [Primcodable α] {fL fm fl fa fk : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) (hl : Primrec fl) (ha : Primrec fa) (hk : Primrec fk) :
    Primrec (fun x => probePosNat (fL x) (fm x) (fl x) (fa x) (fk x)) := by
  unfold probePosNat
  have hell : Primrec (fun x => fl x + 1) := Primrec.nat_add.comp hl (Primrec.const 1)
  have h4m : Primrec (fun x => 4 * fm x) := Primrec.nat_mul.comp (Primrec.const 4) hm
  have h4L : Primrec (fun x => 4 * fL x) := Primrec.nat_mul.comp (Primrec.const 4) hL
  have hmell : Primrec (fun x => fm x + (fl x + 1)) := Primrec.nat_add.comp hm hell
  exact Primrec.ite (Primrec.nat_lt.comp hk hm)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hm) hk)
    (Primrec.ite (Primrec.nat_lt.comp hk hmell)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp h4m (Primrec.nat_mul.comp (primrec_pairId1Nat.comp ha) hell))
        (Primrec.nat_sub.comp hk hm))
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp h4m (Primrec.nat_mul.comp (Primrec.const 2) hell))
          (Primrec.nat_mul.comp (primrec_pairId2Nat.comp ha) (Primrec.nat_sub.comp h4L hell)))
        (Primrec.nat_sub.comp hk hmell)))

lemma primrec_readCount {α : Type*} [Primcodable α] {fL fm : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) :
    Primrec (fun x => readCount (fL x) (fm x)) :=
  Primrec.nat_add.comp hm (Primrec.nat_mul.comp (Primrec.const 4) hL)

lemma primrec_slotCount {α : Type*} [Primcodable α] {fL fm : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) :
    Primrec (fun x => slotCount (fL x) (fm x)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 4) hL))

lemma primrec_probeBits {α : Type*} [Primcodable α] {fL fm fJ : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) (hJ : Primrec fJ) :
    Primrec (fun x => probeBits (fL x) (fm x) (fJ x)) :=
  Primrec.nat_mul.comp hJ (primrec_readCount hL hm)

lemma primrec_tableBits {α : Type*} [Primcodable α] {fL fm fJ : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) (hJ : Primrec fJ) :
    Primrec (fun x => tableBits (fL x) (fm x) (fJ x)) :=
  Primrec.nat_mul.comp hJ (primrec_slotCount hL hm)

lemma primrec_fullProbePosNat {α : Type*} [Primcodable α] {fL fm fl fa fidx : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) (hl : Primrec fl) (ha : Primrec fa) (hidx : Primrec fidx) :
    Primrec (fun x => fullProbePosNat (fL x) (fm x) (fl x) (fa x) (fidx x)) := by
  unfold fullProbePosNat
  have hrc := primrec_readCount hL hm
  have hsc := primrec_slotCount hL hm
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_div.comp hidx hrc) hsc)
    (primrec_probePosNat hL hm hl ha (Primrec.nat_mod.comp hidx hrc))

lemma primrec_rawProbe {α : Type*} [Primcodable α] {fL fm fJ fl fX fa : α → ℕ}
    (hL : Primrec fL) (hm : Primrec fm) (hJ : Primrec fJ)
    (hl : Primrec fl) (hX : Primrec fX) (ha : Primrec fa) :
    Primrec (fun x => rawProbe (fL x) (fm x) (fJ x) (fl x) (fX x) (fa x)) := by
  unfold rawProbe
  refine primrec_packBits (primrec_probeBits hL hm hJ) ?_
  exact (primrec_testBitNat.comp (hX.comp Primrec.fst)
    (primrec_fullProbePosNat (hL.comp Primrec.fst) (hm.comp Primrec.fst)
      (hl.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)).to₂

/-! ## Section 4: Joint-probe Shannon entropy upper and lower bounds -/

noncomputable section EntropyBounds

/-- Base-2 log of `2 ^ k` equals `k`. -/
theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one]

/-- Entropy of any distribution on a bit-string indexed by `β` is at most `|β|`. -/
theorem H_bits_le_card {β : Type*} [Fintype β] [DecidableEq β] (μ : FinDist (β → Bool)) :
    H μ ≤ (Fintype.card β : ℝ) := by
  have h := H_le_logb_card μ
  rw [Fintype.card_fun, Fintype.card_bool, logb_two_pow] at h
  exact h

/-- Splitting a bit string `α → Bool` into `S` and `Sᶜ` is an equivalence. -/
def bitsSplitEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (α → Bool) ≃ (S → Bool) × ({a : α // a ∉ S} → Bool) where
  toFun X := (fun u => X u.1, fun u => X u.1)
  invFun p a := if h : a ∈ S then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
  left_inv X := by
    funext a
    by_cases h : a ∈ S <;> simp [h]
  right_inv p := by
    ext ⟨a, ha⟩
    · simp [ha]
    · simp [ha]

/-- Upper bound: restricting a bit string to `S` has entropy at most `|S|`. -/
theorem H_restrict_le_card {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (μ : FinDist (α → Bool)) :
    H (μ.map (fun X => fun u : S => X u.1)) ≤ (S.card : ℝ) := by
  have h := H_bits_le_card (μ.map (fun X => fun u : S => X u.1))
  simpa [Fintype.card_coe] using h

/-- Lower bound: discarding the bits outside `S` loses at most `|α| - |S|` bits of entropy. -/
theorem H_le_H_restrict_add_compl {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (μ : FinDist (α → Bool)) :
    H μ ≤ H (μ.map (fun X => fun u : S => X u.1)) + ((Fintype.card α - S.card : ℕ) : ℝ) := by
  let ν := μ.mapEquiv (bitsSplitEquiv S)
  have h1 : H μ = H ν := (H_mapEquiv μ (bitsSplitEquiv S)).symm
  have hsub := H_le_H_fst_add_H_snd ν
  have hfst : ν.fst = μ.map (fun X => fun u : S => X u.1) := by
    dsimp only [ν]
    rw [← FinDist.map_fst_eq_fst, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]
    rfl
  have hsnd_le : H ν.snd ≤ ((Fintype.card α - S.card : ℕ) : ℝ) := by
    have hb := H_bits_le_card ν.snd
    have hcard : Fintype.card {a : α // a ∉ S} = Fintype.card α - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rwa [hcard] at hb
  rw [hfst] at hsub
  linarith

/-- Vector of probes across a finite port index type `ι`. -/
def probeVec {ι : Type*} (L m J : ℕ) (l : ι → Fin L)
    (X : ι → Fin (tableBits L m J) → Bool) (s : ι → Fin 4) :
    ι → Fin (probeBits L m J) → Bool :=
  fun i => probe L m J (l i) (X i) (s i)

/-- The union of bit positions read across all ports `i : ι` by two selector words `s, s'`. -/
def unionBitSet {ι : Type*} [Fintype ι] (L m J : ℕ) (l : ι → Fin L) (s s' : ι → Fin 4) :
    Finset (ι × Fin (tableBits L m J)) :=
  Finset.univ.sigma (fun i => fullProbeSet L m J (l i) (s i) ∪ fullProbeSet L m J (l i) (s' i))
    |>.map ⟨fun p => (p.1, p.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩

theorem mem_unionBitSet {ι : Type*} [Fintype ι] {L m J : ℕ} {l : ι → Fin L} {s s' : ι → Fin 4}
    {p : ι × Fin (tableBits L m J)} :
    p ∈ unionBitSet L m J l s s' ↔
      p.2 ∈ fullProbeSet L m J (l p.1) (s p.1) ∨ p.2 ∈ fullProbeSet L m J (l p.1) (s' p.1) := by
  simp only [unionBitSet, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨i, u⟩, hu, rfl⟩; exact hu
  · intro hp; exact ⟨⟨p.1, p.2⟩, hp, rfl⟩

theorem card_unionBitSet {ι : Type*} [Fintype ι] (L m J : ℕ) (l : ι → Fin L) (s s' : ι → Fin 4) :
    (unionBitSet L m J l s s').card =
      Fintype.card ι * probeBits L m J + J * ∑ i : ι, dDist L m (l i) (s i) (s' i) := by
  unfold unionBitSet
  rw [Finset.card_map, Finset.card_sigma]
  simp_rw [card_fullProbeSet_union, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.mul_sum]

/-- If two functions `f : α → β` and `g : α → γ` determine each other (`f = φ ∘ g` and `g = ψ ∘ f`),
then `H (μ.map f) = H (μ.map g)`. -/
theorem H_map_eq_of_factors {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist α) (f : α → β) (g : α → γ)
    (φ : γ → β) (ψ : β → γ)
    (h1 : ∀ a, φ (g a) = f a) (h2 : ∀ a, ψ (f a) = g a) :
    H (μ.map f) = H (μ.map g) := by
  have hle1 : H (μ.map f) ≤ H (μ.map g) := by
    have : μ.map f = (μ.map g).map φ := by
      rw [FinDist.map_map]; congr 1; funext a; exact (h1 a).symm
    rw [this]; exact H_map_le _ _
  have hle2 : H (μ.map g) ≤ H (μ.map f) := by
    have : μ.map g = (μ.map f).map ψ := by
      rw [FinDist.map_map]; congr 1; funext a; exact (h2 a).symm
    rw [this]; exact H_map_le _ _
  linarith

/-- Two readings `(A_s(X), A_{s'}(X))` have the exact same entropy as the restriction of `X`
to `unionBitSet L m J l s s'`. -/
theorem H_probePair_eq_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L m J : ℕ) (l : ι → Fin L)
    (s s' : ι → Fin 4) (μ : FinDist (ι → Fin (tableBits L m J) → Bool)) :
    let U := unionBitSet L m J l s s'
    let μflat := μ.mapEquiv (Equiv.curry ι (Fin (tableBits L m J)) Bool).symm
    H (μ.map (fun X => (probeVec L m J l X s, probeVec L m J l X s'))) =
      H (μflat.map (fun X => fun u : U => X u.1)) := by
  intro U μflat
  have hflat : μflat.map (fun X => fun u : U => X u.1) =
      μ.map (fun X => fun u : U => X u.1.1 u.1.2) := by
    dsimp only [μflat]
    rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]
    rfl
  rw [hflat]
  let φ : (U → Bool) → (ι → Fin (probeBits L m J) → Bool) × (ι → Fin (probeBits L m J) → Bool) :=
    fun r =>
      (fun i idx => r ⟨(i, fullProbePos L m J (l i) (s i) idx),
        mem_unionBitSet.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ idx)))⟩,
       fun i idx => r ⟨(i, fullProbePos L m J (l i) (s' i) idx),
        mem_unionBitSet.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ idx)))⟩)
  let ψ : (ι → Fin (probeBits L m J) → Bool) × (ι → Fin (probeBits L m J) → Bool) → (U → Bool) :=
    fun p u =>
      if h : u.1.2 ∈ fullProbeSet L m J (l u.1.1) (s u.1.1) then
        p.1 u.1.1 (Classical.choose (Finset.mem_image.mp h))
      else
        have h' : u.1.2 ∈ fullProbeSet L m J (l u.1.1) (s' u.1.1) :=
          (mem_unionBitSet.mp u.2).resolve_left h
        p.2 u.1.1 (Classical.choose (Finset.mem_image.mp h'))
  refine H_map_eq_of_factors μ _ _ φ ψ (fun X => rfl) (fun X => ?_)
  funext u
  dsimp only [ψ, probeVec, probe]
  split_ifs with h
  · have hc := (Classical.choose_spec (Finset.mem_image.mp h)).2
    rw [hc]
  · have h' : u.1.2 ∈ fullProbeSet L m J (l u.1.1) (s' u.1.1) :=
      (mem_unionBitSet.mp u.2).resolve_left h
    have hc := (Classical.choose_spec (Finset.mem_image.mp h')).2
    rw [hc]

/-- **Upper bound on joint two-reading entropy** (used for negative probes in Section 5, eq. (7)):
`H(D_r, D_{r'}) ≤ |ι| * h + J * ∑ i, d_{l_i}(r_i, r'_i)`. -/
theorem H_probePair_le {ι : Type*} [Fintype ι] [DecidableEq ι] (L m J : ℕ) (l : ι → Fin L)
    (s s' : ι → Fin 4) (μ : FinDist (ι → Fin (tableBits L m J) → Bool)) :
    H (μ.map (fun X => (probeVec L m J l X s, probeVec L m J l X s'))) ≤
      (Fintype.card ι * probeBits L m J : ℝ) +
        (J : ℝ) * ∑ i : ι, (dDist L m (l i) (s i) (s' i) : ℝ) := by
  rw [H_probePair_eq_restrict]
  have hle := H_restrict_le_card (unionBitSet L m J l s s')
    (μ.mapEquiv (Equiv.curry ι (Fin (tableBits L m J)) Bool).symm)
  rw [card_unionBitSet] at hle
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hle

/-- **Lower bound on joint two-reading entropy** (used for positive probes in Section 5, eq. (7)):
`|ι| * h + J * ∑ i, d_{l_i}(s_i, s'_i) - (|ι| * F - H(X)) ≤ H(A_s, A_{s'})`. -/
theorem H_probePair_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (L m J : ℕ) (l : ι → Fin L)
    (s s' : ι → Fin 4) (μ : FinDist (ι → Fin (tableBits L m J) → Bool)) :
    (Fintype.card ι * probeBits L m J : ℝ) +
        (J : ℝ) * ∑ i : ι, (dDist L m (l i) (s i) (s' i) : ℝ) -
        ((Fintype.card ι * tableBits L m J : ℝ) - H μ) ≤
      H (μ.map (fun X => (probeVec L m J l X s, probeVec L m J l X s'))) := by
  let μflat := μ.mapEquiv (Equiv.curry ι (Fin (tableBits L m J)) Bool).symm
  have hH : H μ = H μflat := (H_mapEquiv μ _).symm
  rw [H_probePair_eq_restrict]
  have hle := H_le_H_restrict_add_compl (unionBitSet L m J l s s') μflat
  have hcardU : (unionBitSet L m J l s s').card ≤ Fintype.card (ι × Fin (tableBits L m J)) :=
    Finset.card_le_univ _
  have hcast : ((Fintype.card (ι × Fin (tableBits L m J)) - (unionBitSet L m J l s s').card : ℕ) : ℝ) =
      (Fintype.card ι * tableBits L m J : ℝ) -
        ((Fintype.card ι * probeBits L m J : ℝ) +
          (J : ℝ) * ∑ i : ι, (dDist L m (l i) (s i) (s' i) : ℝ)) := by
    rw [Nat.cast_sub hcardU, card_unionBitSet, Fintype.card_prod, Fintype.card_fin]
    simp [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  rw [hcast] at hle
  linarith

end EntropyBounds

end IC.Probe

/-! ## Axiom Checks for Section 3 Four-Choice Overlapping Probe -/
#print axioms IC.Probe.tVal_sum
#print axioms IC.Probe.exists_separating_matching
#print axioms IC.Probe.exists_separating_matching_abs
#print axioms IC.Probe.dDist_sum_all
#print axioms IC.Probe.card_probeSet_union
#print axioms IC.Probe.card_fullProbeSet_union
#print axioms IC.Probe.card_unionBitSet
#print axioms IC.Probe.rawProbe_eq
#print axioms IC.Probe.primrec_rawProbe
#print axioms IC.Probe.H_probePair_le
#print axioms IC.Probe.H_probePair_ge
