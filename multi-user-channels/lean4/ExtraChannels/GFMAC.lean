module

public import K2.ZPCtoFA
public import K2.Defs
public import Relay.ClockAndReplication
public import Relay.BudgetAndCoupling
public import IC.FourColor
public import IC.Registry
public import ExtraChannels.ZInterference
public import Relay.MainTheorem
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Multiple access with private, strictly causal generalized feedback

The rational table has two inputs and outputs `(r,y)`. The integer `r` packs
the two local observations in mixed radix, with the first digit least
significant. Thus a table with `c = z₁ * z₂` and radix `z₁` represents any
joint law on `(Z₁,Z₂,Y)`. Unused high digits of the second alphabet are
harmless. No encoder is given the packed observation.
-/

@[expose] public section

namespace ExtraChannels

open Relay

/-- The second field is the first feedback alphabet size minus one. -/
abbrev GFMAC2 := RationalRelayChannel × ℕ

namespace GFMAC2

abbrev oneSided (W : RationalRelayChannel) : GFMAC2 := (W, 0)

theorem computable_oneSided : Computable oneSided :=
  Computable.id.pair (Computable.const 0)

/-- The full channel input is a rational transition table plus the radix.
The program need not return anything on a malformed table. -/
theorem computable_iff_program {α : Type} [Primcodable α] (f : GFMAC2 → α) :
    Computable f ↔ ∃ c : Nat.Partrec.Code, ∀ V : GFMAC2,
      Encodable.encode (f V) ∈ c.eval (Encodable.encode (V.1.toRaw,V.2)) := by
  constructor
  · intro hf
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c,fun V => ?_⟩
    change Encodable.encode (f V) ∈ c.eval (Encodable.encode V)
    rw [hc]
    simp
  · rintro ⟨c,hc⟩
    exact Computable.encode_iff.mp
      ((Nat.Partrec.Code.eval_part.comp (.const c) Computable.encode).of_eq_tot hc)

def obs₁ (V : GFMAC2) (r : Fin V.1.c) : Fin (V.2 + 1) :=
  ⟨r.val % (V.2 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def obs₂ (V : GFMAC2) (r : Fin V.1.c) : Fin V.1.c :=
  match V.2 with
  | 0 => r
  | k + 1 => ⟨r.val / (k + 2), lt_of_le_of_lt (Nat.div_le_self ..) r.isLt⟩

/-- For product alphabets the two history symbols are exactly the two
coordinates of the joint feedback letter, including a singleton factor. -/
theorem feedback_coordinates (V : GFMAC2) {t : ℕ} (hc : V.1.c = t * (V.2 + 1)) :
    ∃ e : Fin V.1.c ≃ Fin (V.2 + 1) × Fin t,
      ∀ r, (e r).1 = obs₁ V r ∧ (e r).2.val = (obs₂ V r).val := by
  refine ⟨((finCongr hc).trans finProdFinEquiv.symm).trans (Equiv.prodComm ..),
    fun r => ⟨rfl,?_⟩⟩
  change r.val / (V.2 + 1) = (obs₂ V r).val
  rcases V with ⟨W,_|k⟩
  · exact Nat.div_one _
  · rfl

@[simp] theorem obs₁_oneSided (W : RationalRelayChannel) (r : Fin W.c) :
    obs₁ (oneSided W) r = 0 := by
  apply Fin.ext
  simp [obs₁, oneSided]

@[simp] theorem obs₂_oneSided (W : RationalRelayChannel) (r : Fin W.c) :
    obs₂ (oneSided W) r = r := rfl

structure Code (V : GFMAC2) (n M N : ℕ) where
  enc₁ : Fin M → (t : Fin n) → (Fin t.val → Fin (V.2 + 1)) → Fin V.1.a
  enc₂ : Fin N → (t : Fin n) → (Fin t.val → Fin V.1.c) → Fin V.1.b
  dec : (Fin n → Fin V.1.d) → Fin M × Fin N

variable {V : GFMAC2} {W : RationalRelayChannel} {n M N : ℕ}

namespace Code

/-- One column per *local* history, including the empty history at time zero. -/
def equivTables (V : GFMAC2) (n M N : ℕ) : Code V n M N ≃
    (Fin M → Fin (∑ t : Fin n, (V.2 + 1) ^ t.val) → Fin V.1.a) ×
    (Fin N → Fin (∑ t : Fin n, V.1.c ^ t.val) → Fin V.1.b) ×
    (Fin (V.1.d ^ n) → Fin M × Fin N) where
  toFun C := (fun i => Sigma.uncurry (C.enc₁ i) ∘ (RelayCode.historyEquiv n (V.2 + 1)).symm,
    fun j => Sigma.uncurry (C.enc₂ j) ∘ (RelayCode.historyEquiv n V.1.c).symm,
    C.dec ∘ finFunctionFinEquiv.symm)
  invFun p := ⟨fun i t r => p.1 i (RelayCode.historyEquiv n (V.2 + 1) ⟨t,r⟩),
    fun j t r => p.2.1 j (RelayCode.historyEquiv n V.1.c ⟨t,r⟩),
    fun y => p.2.2 (finFunctionFinEquiv y)⟩
  left_inv C := by simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl
  right_inv p := by simp [Function.comp_def, Sigma.uncurry]

instance : Fintype (Code V n M N) := Fintype.ofEquiv _ (equivTables V n M N).symm
instance : Primcodable (Code V n M N) := Primcodable.ofEquiv _ (equivTables V n M N)

def rows {m k b : ℕ} (f : Fin m → Fin k → Fin b) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (f i j).val

abbrev Raw := List (List ℕ) × List (List ℕ) × List (ℕ × ℕ)

def toRaw (C : Code V n M N) : Raw :=
  let t := equivTables V n M N C
  (rows t.1, rows t.2.1, List.ofFn fun y => ((t.2.2 y).1.val, (t.2.2 y).2.val))

private theorem encode_table {A B : Type} [Primcodable A] [Encodable B] {k : ℕ}
    (f : Fin k → A) (g : A → B) (hg : ∀ x, Encodable.encode x = Encodable.encode (g x)) :
    @Encodable.encode _ Primcodable.toEncodable f = Encodable.encode (List.ofFn fun i => g (f i)) := by
  have h (l : List A) : Encodable.encode l = Encodable.encode (l.map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, hg, ih]
  change Encodable.encode (List.Vector.ofFn f).toList = _
  rw [List.Vector.toList_ofFn, h, List.map_ofFn]
  rfl

private theorem encode_rows {m k b : ℕ} (f : Fin m → Fin k → Fin b) :
    @Encodable.encode _ Primcodable.toEncodable f = Encodable.encode (rows f) :=
  encode_table f (fun u => List.ofFn fun i => (u i).val)
    (fun u => encode_table u Fin.val (fun _ => rfl))

theorem encode_eq (C : Code V n M N) : Encodable.encode C = Encodable.encode C.toRaw := by
  let t := equivTables V n M N C
  rw [toRaw, Encodable.encode_prod_val, Encodable.encode_prod_val]
  exact congrArg₂ Nat.pair (encode_rows t.1) (congrArg₂ Nat.pair (encode_rows t.2.1)
    (encode_table t.2.2 (fun p => (p.1.val,p.2.val)) (fun _ => rfl)))

theorem primrec_toRaw : Primrec (@toRaw V n M N) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq encode_eq)

def letterProb (C : Code V n M N) (i : Fin M) (j : Fin N)
    (r : Fin n → Fin V.1.c) (y : Fin n → Fin V.1.d) (t : Fin n) : ℚ :=
  V.1.W
    (C.enc₁ i t (fun k => obs₁ V (r (k.castLT (lt_trans k.isLt t.isLt)))))
    (C.enc₂ j t (fun k => obs₂ V (r (k.castLT (lt_trans k.isLt t.isLt)))))
    (r t) (y t)

def blockProb (C : Code V n M N) (i : Fin M) (j : Fin N)
    (r : Fin n → Fin V.1.c) (y : Fin n → Fin V.1.d) : ℝ :=
  ∏ t, (C.letterProb i j r y t : ℝ)

noncomputable def conditionalError (C : Code V n M N) (j : Fin N) : ℝ :=
  (∑ i, ∑ r, ∑ y, if C.dec y = (i,j) then 0 else C.blockProb i j r y) / M

noncomputable def avgJointError (C : Code V n M N) : ℝ :=
  (∑ j, C.conditionalError j) / N

def avgJointErrorRat (C : Code V n M N) : ℚ :=
  (∑ j, (∑ i, ∑ r, ∑ y, if C.dec y = (i,j) then 0 else
    ∏ t, C.letterProb i j r y t) / (M : ℚ)) / N

theorem cast_avgJointErrorRat (C : Code V n M N) : (C.avgJointErrorRat : ℝ) = C.avgJointError := by
  simp only [avgJointErrorRat, avgJointError, conditionalError, blockProb, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, Rat.cast_prod]

def ZeroError (C : Code V n M N) : Prop :=
  ∀ i j r y, 0 < C.blockProb i j r y → C.dec y = (i,j)

theorem prob_nonneg (C : Code V n M N) (i j r y) : 0 ≤ C.blockProb i j r y :=
  Finset.prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (V.1.W_nonneg ..)

private lemma sum_last {α : Type} [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, f w = ∑ w : Fin n → α, ∑ u, f (Fin.snoc (α := fun _ => α) w u) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => α)), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Both inputs are fixed before the last random pair is sampled. -/
theorem sum_blockProb (C : Code V n M N) (i j) : ∑ r, ∑ y, C.blockProb i j r y = 1 := by
  induction n with
  | zero => simp [blockProb]
  | succ n ih =>
    let D : Code V n M N :=
      ⟨fun a t => C.enc₁ a t.castSucc, fun b t => C.enc₂ b t.castSucc, fun _ => (i,j)⟩
    have hp (r : Fin n → Fin V.1.c) (y : Fin n → Fin V.1.d) (u : Fin V.1.c) (v : Fin V.1.d) :
        C.blockProb i j (Fin.snoc r u) (Fin.snoc y v) = D.blockProb i j r y *
          (V.1.W (C.enc₁ i (Fin.last n) (fun k => obs₁ V (r k)))
            (C.enc₂ j (Fin.last n) (fun k => obs₂ V (r k))) u v : ℝ) := by
      have h (k : ℕ) (hk : k < n) :
          Fin.snoc (α := fun _ => Fin V.1.c) r u ⟨k, hk.trans (Nat.lt_succ_self _)⟩ =
            r ⟨k, hk⟩ := Fin.snoc_castSucc (α := fun _ => Fin V.1.c) u r ⟨k, hk⟩
      rw [blockProb, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        have hh (k : Fin t.val) :
            Fin.snoc (α := fun _ => Fin V.1.c) r u
              (k.castLT (k.isLt.trans t.castSucc.isLt)) =
            r (k.castLT (k.isLt.trans t.isLt)) := h k (k.isLt.trans t.isLt)
        simp only [letterProb, hh, Fin.snoc_castSucc]
        rfl
      · have hl (k : Fin n) :
            Fin.snoc (α := fun _ => Fin V.1.c) r u
              (k.castLT (k.isLt.trans (Fin.last n).isLt)) = r k := h k k.isLt
        simp only [letterProb, hl, Fin.snoc_last]
    simp_rw [sum_last, hp]
    rw [← ih D]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Rat.cast_sum, V.1.W_sum_one, Rat.cast_one, mul_one]

theorem zeroError_iff (C : Code V n M N) : C.ZeroError ↔ C.avgJointError = 0 := by
  let p := C.dec (fun _ => ⟨0, V.1.d_pos⟩)
  have hm := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.zero_lt_of_lt p.1.isLt).ne'
  have hn := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.zero_lt_of_lt p.2.isLt).ne'
  have hp (i j r y) : 0 ≤ if C.dec y = (i,j) then 0 else C.blockProb i j r y :=
    ite_nonneg le_rfl (C.prob_nonneg ..)
  have hr (i j r) := Finset.sum_nonneg (s := Finset.univ) fun y _ => hp i j r y
  have hi (i j) := Finset.sum_nonneg (s := Finset.univ) fun r _ => hr i j r
  have hj (j) : 0 ≤ C.conditionalError j :=
    div_nonneg (Finset.sum_nonneg fun i _ => hi i j) (Nat.cast_nonneg _)
  rw [avgJointError, div_eq_zero_iff, or_iff_left hn,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => hj j]
  simp only [conditionalError, div_eq_zero_iff, hm, or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hi i _),
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hr _ _ r),
    Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp _ _ _ y), Finset.mem_univ,
    forall_const]
  constructor
  · intro h j i r y
    split
    · rfl
    · rename_i he
      exact le_antisymm (le_of_not_gt fun hpos => he (h i j r y hpos)) (C.prob_nonneg ..)
  · intro h i j r y hpos
    by_contra he
    exact hpos.ne' (by simpa only [ite_eq_right he] using h j i r y)

theorem zeroError_iff_rat (C : Code V n M N) : C.ZeroError ↔ C.avgJointErrorRat = 0 := by
  rw [C.zeroError_iff, ← C.cast_avgJointErrorRat, Rat.cast_eq_zero]

instance (C : Code V n M N) : Decidable C.ZeroError :=
  decidable_of_iff (C.avgJointErrorRat = 0) C.zeroError_iff_rat.symm

theorem zeroError_iff_le_zero (C : Code V n M N) : C.ZeroError ↔ C.avgJointError ≤ 0 := by
  have h : 0 ≤ C.avgJointError := div_nonneg (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ite_nonneg le_rfl (C.prob_nonneg ..)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  exact C.zeroError_iff.trans ⟨Eq.le, fun he => le_antisymm he h⟩

/-! ### A uniform finite-block evaluator for the two and three sender tables -/

namespace Eval

open RationalRelayChannel Primrec
open IC.Probe (primrec_nat_pow)

variable {A : Type} [Primcodable A]

private theorem pr_sum {k : A → ℕ} {f : A → ℕ → ℕ} (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => ∑ i ∈ Finset.range (k a), f a i := by
  refine (nat_rec' hk (const 0) (nat_add.comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ]; exact congrArg (· + f a l) ih

private theorem pr_prod {k : A → ℕ} {f : A → ℕ → ℕ} (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => ∏ i ∈ Finset.range (k a), f a i := by
  refine (nat_rec' hk (const 1) (nat_mul.comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ]; exact congrArg (· * f a l) ih

private theorem get_ofFn {B : Type} {k : ℕ} (f : Fin k → B) (i : Fin k) (d : B) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private def read (s : List (List ℕ)) (i k : ℕ) := (s.getD i []).getD k 0

private theorem read_rows {m k b : ℕ} (f : Fin m → Fin k → Fin b) (i j) :
    read (rows f) i.val j.val = (f i j).val := by
  rw [read, rows, get_ofFn, get_ofFn]

private theorem pr_read {s : A → List (List ℕ)} {i k : A → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hk : Primrec k) :
    Primrec fun a => read (s a) (i a) (k a) :=
  (list_getD 0).comp ((list_getD []).comp hs hi) hk

-- Skip the shorter histories, then pack only the projected digits before t.
private def index (b t : ℕ) (g : ℕ → ℕ) :=
  (∑ k ∈ Finset.range t, b ^ k) + ∑ k ∈ Finset.range t, g k * b ^ k

private theorem pr_index {b t : A → ℕ} {g : A → ℕ → ℕ}
    (hb : Primrec b) (ht : Primrec t) (hg : Primrec₂ g) :
    Primrec fun a => index (b a) (t a) (g a) := by
  have hp := primrec_nat_pow.comp (hb.comp fst) (snd (β := ℕ))
  exact nat_add.comp (pr_sum ht hp.to₂) (pr_sum ht (nat_mul.comp (hg.comp fst snd) hp).to₂)

private theorem read_history {m b d : ℕ}
    (f : Fin m → (t : Fin n) → (Fin t.val → Fin b) → Fin d)
    (i : Fin m) (t : Fin n) (r : Fin t.val → Fin b) (g : ℕ → ℕ)
    (hg : ∀ k : Fin t.val, g k.val = (r k).val) :
    read (rows (fun j => Sigma.uncurry (f j) ∘ (RelayCode.historyEquiv n b).symm))
      i.val (index b t.val g) = (f i t r).val := by
  have he : index b t.val g = (RelayCode.historyEquiv n b ⟨t,r⟩).val := by
    simp only [index, Finset.sum_range, hg, RelayCode.historyEquiv, Equiv.trans_apply,
      Equiv.sigmaCongrRight_apply, finSigmaFinEquiv_apply, finFunctionFinEquiv_apply]
    rfl
  rw [he, read_rows, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

-- The product of the printed denominators clears every row simultaneously.
private def den (W : RationalRelayChannel) := (W.toRaw.2.2.2.2.map Prod.snd).prod

private theorem den_pos (W : RationalRelayChannel) : 0 < den W := by
  apply List.prod_pos
  intro d hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
  exact (W.valid_toRaw.2.2.2.2.2.1 p hp).1

private theorem pr_den : Primrec den := by
  have hs := snd.comp (snd.comp (snd.comp (snd.comp RationalRelayChannel.primrec_toRaw)))
  unfold den
  simp only [List.prod_eq_foldr]
  exact list_foldr (list_map hs (snd.comp₂ .right)) (const 1)
    (nat_mul.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

private def weight (W : RationalRelayChannel) (a : ℕ × ℕ) (r y : ℕ) :=
  let p := (W.lookup (a.1,a.2,r,y)).getD (0,1)
  p.1 * (den W / p.2)

private theorem weight_eq (W : RationalRelayChannel) (x u r y) :
    (weight W (x.val,u.val) r.val y.val : ℚ) = W.W x u r y * den W := by
  let q := W.W x u r y
  let p := ratToPair q
  have hd : p.2 ∣ den W := by
    have he := W.lookup_fin x u r y
    rw [lookup, ite_eq_left ⟨x.isLt,u.isLt,r.isLt,y.isLt⟩] at he
    exact List.dvd_prod (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_getElem? he))
  simp only [weight, lookup_fin, Option.getD_some]
  change ((p.1 * (den W / p.2) : ℕ) : ℚ) = q * den W
  have h₀ : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
  rw [Nat.cast_mul, Nat.cast_div hd h₀, ← mul_div_assoc, mul_comm (p.1 : ℚ), mul_div_assoc]
  exact (congrArg ((den W : ℚ) * ·) (pairToRat_ratToPair q (W.W_nonneg ..))).trans (mul_comm ..)

private abbrev Query := ℕ × ℕ × ℕ × ℕ

private def mass (W : RationalRelayChannel) (n M N : ℕ)
    (act : Query → ℕ × ℕ) (dec : ℕ → ℕ × ℕ) :=
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range (W.c ^ n),
    ∑ y ∈ Finset.range (W.d ^ n), if dec y = (i,j) then 0 else
      ∏ t ∈ Finset.range n, weight W (act (i,j,r,t))
        (IC.digitNat W.c r t) (IC.digitNat W.d y t)

private def evaluate (W : RationalRelayChannel) (n M N : ℕ)
    (act : Query → ℕ × ℕ) (dec : ℕ → ℕ × ℕ) : RatRep :=
  let p := reduceFraction (mass W n M N act dec, den W ^ n * (M * N))
  ⟨false, p.1, p.2 - 1⟩

private theorem evaluate_eq (C : Code V n M N) (W : RationalRelayChannel)
    (hc : W.c = V.1.c) (hd : W.d = V.1.d)
    (act : Query → ℕ × ℕ) (dec : ℕ → ℕ × ℕ)
    (hdec : ∀ y : Fin (V.1.d ^ n), dec y.val =
      ((C.dec (finFunctionFinEquiv.symm y)).1.val, (C.dec (finFunctionFinEquiv.symm y)).2.val))
    (ha : ∀ (i : Fin M) (j : Fin N) (r : Fin (V.1.c ^ n)) (y : Fin (V.1.d ^ n)) (t : Fin n),
      (weight W (act (i.val,j.val,r.val,t.val))
        (IC.digitNat V.1.c r.val t.val) (IC.digitNat V.1.d y.val t.val) : ℚ) =
        C.letterProb i j (finFunctionFinEquiv.symm r) (finFunctionFinEquiv.symm y) t * den W) :
    evaluate W n M N act dec = RatRep.ofRat C.avgJointErrorRat := by
  let p := C.dec (fun _ => ⟨0,V.1.d_pos⟩)
  have hm : 0 < M * N := Nat.mul_pos (Nat.zero_lt_of_lt p.1.isLt) (Nat.zero_lt_of_lt p.2.isLt)
  have hD := pow_pos (den_pos W) n
  have he : pairToRat (mass W n M N act dec, den W ^ n * (M * N)) = C.avgJointErrorRat := by
    simp only [pairToRat, avgJointErrorRat, ← Finset.sum_div, div_div, Nat.cast_mul]
    rw [← div_div]
    refine congrArg (· / ((M : ℚ) * N)) ?_
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hD.ne')]
    simp only [mass, hc, hd, Finset.sum_range, Finset.prod_range, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (finFunctionFinEquiv (m := V.1.c) (n := n)).symm _ _ fun r => ?_
    refine Fintype.sum_equiv (finFunctionFinEquiv (m := V.1.d) (n := n)).symm _ _ fun y => ?_
    simp only [hdec, Prod.ext_iff, Fin.val_inj]
    split
    · simp
    · simp only [Nat.cast_prod, ha, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hq : 0 ≤ C.avgJointErrorRat.num := Rat.num_nonneg.mpr (by rw [← he, pairToRat]; positivity)
  rw [evaluate, reduceFraction_eq _ (Nat.mul_pos hD hm), he]
  simp [RatRep.ofRat, ratToPair, not_lt.mpr hq,
    show C.avgJointErrorRat.num.toNat = C.avgJointErrorRat.num.natAbs by omega]

private theorem pr_evaluate {w : A → RationalRelayChannel} {n m l : A → ℕ}
    {act : A → Query → ℕ × ℕ} {dec : A → ℕ → ℕ × ℕ}
    (hw : Primrec w) (hn : Primrec n) (hm : Primrec m) (hl : Primrec l)
    (ha : Primrec₂ act) (hd : Primrec₂ dec) :
    Primrec fun a => evaluate (w a) (n a) (m a) (l a) (act a) (dec a) := by
  have ho := snd.comp (snd.comp (primrec_dims.comp hw))
  have hc := fst.comp ho
  have hy := snd.comp ho
  have hmass : Primrec fun a => mass (w a) (n a) (m a) (l a) (act a) (dec a) := by
    unfold mass
    refine pr_sum hl (Primrec₂.mk ?_)
    refine pr_sum (hm.comp fst) (Primrec₂.mk ?_)
    refine pr_sum ((primrec_nat_pow.comp hc hn).comp (fst.comp fst)) (Primrec₂.mk ?_)
    refine pr_sum ((primrec_nat_pow.comp hy hn).comp (fst.comp (fst.comp fst))) (Primrec₂.mk ?_)
    have h : Primrec fun p : (((A × ℕ) × ℕ) × ℕ) × ℕ => p.1.1 := fst.comp fst
    have h₀ := fst.comp (fst.comp h)
    have hi := snd.comp h
    have hj := snd.comp (fst.comp h)
    refine Primrec.ite (Primrec.eq.comp (hd.comp h₀ snd) (hi.pair hj)) (const 0)
      (pr_prod (hn.comp h₀) (Primrec₂.mk ?_))
    have hb := h₀.comp (fst (β := ℕ))
    have hr := snd.comp (fst.comp (fst (α := (((A × ℕ) × ℕ) × ℕ) × ℕ) (β := ℕ)))
    have hu := ha.comp hb ((hi.comp fst).pair ((hj.comp fst).pair (hr.pair snd)))
    have hr' := IC.primrec_digitNat (hc.comp hb) hr snd
    have hy' := IC.primrec_digitNat (hy.comp hb) (snd.comp fst) snd
    have hp := option_getD.comp (primrec₂_lookup.comp (hw.comp hb)
      ((fst.comp hu).pair ((snd.comp hu).pair (hr'.pair hy')))) (const (0,1))
    exact nat_mul.comp (fst.comp hp) (nat_div.comp (pr_den.comp (hw.comp hb)) (snd.comp hp))
  have hD := nat_mul.comp (primrec_nat_pow.comp (pr_den.comp hw) hn) (nat_mul.comp hm hl)
  have hp := primrec_reduceFraction.comp (hmass.pair hD)
  exact RatRep.primrec_mk.comp ((const false).pair
    ((fst.comp hp).pair (nat_sub.comp (snd.comp hp) (const 1))))

private theorem program {f : A → RatRep} (hf : Primrec f) :
    ∃ c : Nat.Partrec.Code, ∀ a q, f a = RatRep.ofRat q →
      Encodable.encode (q, decide (q = 0)) ∈ c.eval (Encodable.encode a) := by
  have h := (RatRep.primrec_encode_toRat.comp hf).pair
    (Primrec.eq.comp (RatRep.primrec_num.comp hf) (const 0)).decide
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h.to_comp
  refine ⟨c,fun a q he => ?_⟩
  simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some,
    he, RatRep.toRat_ofRat]
  simp [RatRep.ofRat, Encodable.encode_prod_val]

private def actions (V : GFMAC2) (s : Raw) (p : Query) :=
  let b := V.2 + 1
  let r := IC.digitNat V.1.c p.2.2.1
  (read s.1 p.1 (index b p.2.2.2 fun k => r k % b),
    read s.2.1 p.2.1 (index V.1.c p.2.2.2 fun k => r k / b))

private theorem pr_actions {v : A → GFMAC2} {s : A → Raw} (hv : Primrec v) (hs : Primrec s) :
    Primrec₂ fun a => actions (v a) (s a) := by
  have hp := snd (α := A) (β := Query)
  have hu := snd.comp hp
  have hr := fst.comp (snd.comp hu)
  have ht := snd.comp (snd.comp hu)
  have hv' := hv.comp (fst (β := Query))
  have hb := succ.comp (snd.comp hv')
  have hc := fst.comp (snd.comp (snd.comp (primrec_dims.comp (fst.comp hv'))))
  have hx := IC.primrec_digitNat (hc.comp fst) (hr.comp fst) (snd (β := ℕ))
  exact (pr_read (fst.comp (hs.comp fst)) (fst.comp hp)
    (pr_index hb ht (nat_mod.comp hx (hb.comp fst)).to₂)).pair
      (pr_read (fst.comp (snd.comp (hs.comp fst))) (fst.comp hu)
        (pr_index hc ht (nat_div.comp hx (hb.comp fst)).to₂))

private theorem obs₂_val (V : GFMAC2) (x : Fin V.1.c) :
    (obs₂ V x).val = x.val / (V.2 + 1) := by
  rcases V with ⟨W,_|k⟩
  · exact (Nat.div_one _).symm
  · rfl

end Eval

open Eval in
/-- A single evaluator on the channel and the printed local code tables.
Neither the channel, the blocklength nor either message size is fixed. -/
theorem exists_primrec_avgJointErrorRat :
    ∃ f : GFMAC2 × ℕ × ℕ × ℕ × Raw → RatRep, Primrec f ∧
      ∀ {V : GFMAC2} {n M N : ℕ} (C : Code V n M N),
        f (V,n,M,N,C.toRaw) = RatRep.ofRat C.avgJointErrorRat := by
  refine ⟨fun p => evaluate p.1.1 p.2.1 p.2.2.1 p.2.2.2.1 (actions p.1 p.2.2.2.2)
    (fun y => p.2.2.2.2.2.2.getD y (0,0)), ?_, ?_⟩
  · open Primrec in
      have h := snd (α := GFMAC2) (β := ℕ × ℕ × ℕ × Raw)
      have u := snd.comp (snd.comp h)
      have s := snd.comp u
      exact pr_evaluate (fst.comp fst) (fst.comp h) (fst.comp (snd.comp h)) (fst.comp u)
        (pr_actions fst s) ((list_getD (0,0)).comp ((snd.comp (snd.comp s)).comp fst) snd).to₂
  · intro V n M N C
    refine evaluate_eq C V.1 rfl rfl _ _ (fun y => get_ofFn _ y _) ?_
    intro i j r y t
    let x := finFunctionFinEquiv.symm r
    let a := C.enc₁ i t (fun k => obs₁ V (x (k.castLT (k.isLt.trans t.isLt))))
    let b := C.enc₂ j t (fun k => obs₂ V (x (k.castLT (k.isLt.trans t.isLt))))
    have h : actions V C.toRaw (i.val,j.val,r.val,t.val) = (a.val,b.val) := by
      refine Prod.ext ?_ ?_
      · exact read_history C.enc₁ i t _ _ (fun _ => rfl)
      · exact read_history C.enc₂ j t _ _ (fun k =>
          (obs₂_val V (x (k.castLT (k.isLt.trans t.isLt)))).symm)
    rw [h]
    exact weight_eq V.1 a b (x t) (finFunctionFinEquiv.symm y t)

theorem primrec_avgJointErrorRat (V : GFMAC2) (n M N : ℕ) :
    Primrec fun C : Code V n M N => RatRep.ofRat C.avgJointErrorRat := by
  obtain ⟨_,hf,he⟩ := exists_primrec_avgJointErrorRat
  exact (hf.comp ((Primrec.const V).pair ((Primrec.const n).pair
    ((Primrec.const M).pair ((Primrec.const N).pair primrec_toRaw))))).of_eq he

theorem error_program :
    ∃ c : Nat.Partrec.Code, ∀ {V : GFMAC2} {n M N : ℕ} (C : Code V n M N),
      Encodable.encode (C.avgJointErrorRat, decide C.ZeroError) ∈
        c.eval (Encodable.encode ((V.1.toRaw,V.2),n,M,N,C.toRaw)) := by
  obtain ⟨_,hf,he⟩ := exists_primrec_avgJointErrorRat
  obtain ⟨c,hc⟩ := Eval.program hf
  refine ⟨c,fun {V n M N} C => ?_⟩
  have hraw : Encodable.encode ((V.1.toRaw,V.2),n,M,N,C.toRaw) =
      Encodable.encode (V,n,M,N,C.toRaw) := rfl
  rw [hraw, decide_eq_decide.mpr C.zeroError_iff_rat]
  exact hc (V,n,M,N,C.toRaw) C.avgJointErrorRat (he C)

/-- One summand per received word: the common decoder chooses only one pair. -/
theorem success_mass (C : Code V n M N) (hm : 0 < M) (hn : 0 < N) :
    (1 - C.avgJointError) * ((M : ℝ) * N) =
      ∑ y, ∑ r, C.blockProb (C.dec y).1 (C.dec y).2 r y := by
  have ht : (∑ j, ∑ i, ∑ r, ∑ y, C.blockProb i j r y) = (M : ℝ) * N := by
    simp [C.sum_blockProb, mul_comm]
  have hd (i j r y) :
      C.blockProb i j r y - (if C.dec y = (i,j) then 0 else C.blockProb i j r y) =
        if C.dec y = (i,j) then C.blockProb i j r y else 0 := by split <;> simp
  rw [sub_mul, one_mul, avgJointError, ← mul_assoc, mul_right_comm _ (M : ℝ),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  simp only [conditionalError, ← Finset.sum_div]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), ← ht]
  simp only [← Finset.sum_sub_distrib, hd]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let f := fun (p : Fin M × Fin N) r y =>
    if C.dec y = p then C.blockProb p.1 p.2 r y else 0
  change (∑ p, ∑ r, ∑ y, f p r y) = _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun y r => C.blockProb (C.dec y).1 (C.dec y).2 r y)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp [f]

theorem success_mass_le (C : Code V n M N) (hm : 0 < M) (hn : 0 < N) :
    (1 - C.avgJointError) * ((M : ℝ) * N) ≤ (V.1.d : ℝ)^n := by
  rw [C.success_mass hm hn]
  calc
    _ ≤ ∑ _ : Fin n → Fin V.1.d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← C.sum_blockProb (C.dec y).1 (C.dec y).2]
      exact Finset.sum_le_sum fun r _ => Finset.single_le_sum
        (f := C.blockProb (C.dec y).1 (C.dec y).2 r) (fun _ _ => C.prob_nonneg ..)
        (Finset.mem_univ y)
    _ = _ := by simp

def lift (C : RelayCode W n M) : Code (oneSided W) n M 1 where
  enc₁ i t _ := C.enc i t
  enc₂ _ := C.relay
  dec y := (C.dec y, 0)

def freeze (C : Code (oneSided W) n M N) (j : Fin N) : RelayCode W n M where
  enc i t := C.enc₁ i t (fun _ => 0)
  relay := C.enc₂ j
  dec y := (C.dec y).1

theorem lift_error (C : RelayCode W n M) : (lift C).avgJointError = C.avgError := by
  simp [avgJointError, conditionalError, blockProb, letterProb, lift, RelayCode.avgError,
    RelayCode.blockProb, RelayCode.relayInput, obs₂, oneSided]

theorem freeze_prob (C : Code (oneSided W) n M N) (i : Fin M) (j : Fin N) (r y) :
    (C.freeze j).blockProb i r y = C.blockProb i j r y := by
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [letterProb, freeze, RelayCode.relayInput, obs₁_oneSided, obs₂_oneSided]

/-- Conditioning the helper message does not require shared randomness. -/
theorem exists_freeze (C : Code (oneSided W) n M N) (hN : 0 < N) :
    ∃ j, (C.freeze j).avgError ≤ C.avgJointError := by
  have h : ∑ j, C.conditionalError j ≤ ∑ _j : Fin N, C.avgJointError := by
    simp [avgJointError, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩ h
  refine ⟨j, le_trans ?_ hj⟩
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
  rw [← C.freeze_prob]
  split_ifs with hi hij hij
  · exact le_rfl
  · exact (C.freeze j).nonneg_blockProb ..
  · exact (hi (congrArg Prod.fst hij)).elim
  · exact le_rfl

end Code

def Block (V : GFMAC2) (R : ℝ × ℝ) (δ e : ℝ) (n : ℕ) : Prop :=
  ∃ (M N : ℕ) (C : Code V n M N), 0 < M ∧ 0 < N ∧
    R.1 - δ ≤ Real.logb 2 (M : ℝ) / n ∧ R.2 - δ ≤ Real.logb 2 (N : ℝ) / n ∧
    C.avgJointError ≤ e

/-- `true` takes the closure of finite zero-error rates; `false` requires
vanishing joint average error at all sufficiently large blocklengths. -/
def Operational (zero : Bool) (P : ℝ → ℝ → ℕ → Prop) : Prop :=
 ∀ δ : ℝ, 0 < δ →
   if zero then ∃ n, 0 < n ∧ P δ 0 n
   else ∃ k, ∀ n ≥ k, 0 < n → P δ δ n

theorem Operational.mono {z : Bool} {P Q : ℝ → ℝ → ℕ → Prop} (h : Operational z P)
   (f : ∀ δ e n, 0 < δ → P δ e n → Q δ e n) : Operational z Q := by
 intro δ hd
 have hp := h δ hd
 by_cases hz : z = true
 · rw [ite_eq_left hz] at hp ⊢
   obtain ⟨n,hn,hb⟩ := hp
   exact ⟨n,hn,f _ _ _ hd hb⟩
 · rw [ite_eq_right hz] at hp ⊢
   obtain ⟨k,hk⟩ := hp
   exact ⟨k,fun n hkn hn => f _ _ _ hd (hk n hkn hn)⟩

theorem Operational.witness {z : Bool} {P : ℝ → ℝ → ℕ → Prop} (h : Operational z P)
   {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) :
   ∃ (n : ℕ) (e : ℝ), 0 < n ∧ e ≤ 1/2 ∧ (e ≤ 0 ∨ 1 ≤ n * δ) ∧ P δ e n := by
 have hb := h δ hd
 split at hb
 · obtain ⟨n,hn,hb⟩ := hb
   exact ⟨n,0,hn,by norm_num,Or.inl le_rfl,hb⟩
 · obtain ⟨k,hk⟩ := hb
   obtain ⟨n,hn⟩ := exists_nat_gt (max (k : ℝ) (1/δ))
   obtain ⟨hkn,hl⟩ := max_lt_iff.mp hn
   have hkn' : k < n := by exact_mod_cast hkn
   have hn' := Nat.zero_lt_of_lt hkn'
   exact ⟨n,δ,hn',hu,Or.inr ((div_le_iff₀ hd).mp hl.le),hk n hkn'.le hn'⟩

def Region (V : GFMAC2) (zero : Bool) : Set (ℝ × ℝ) :=
 {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ Operational zero (Block V R)}

noncomputable def C₁ (V : GFMAC2) (zero : Bool) : ℝ :=
  sSup (Prod.fst '' Region V zero)

noncomputable def tilted (V : GFMAC2) (zero : Bool) (K : ℝ) : ℝ :=
  sSup ((fun R => K * R.1 + R.2) '' Region V zero)

theorem project {R : ℝ × ℝ} (h : R ∈ Region (oneSided W) false) :
    RelayAchievable W R.1 := by
  refine ⟨h.1, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := h.2.2 δ hδ
  refine ⟨k, fun n hkn hn => ?_⟩
  obtain ⟨M, N, C, hM, hN, hr, _, he⟩ := hk n hkn hn
  obtain ⟨j, hj⟩ := C.exists_freeze hN
  exact ⟨M, C.freeze j, hM, hr, hj.trans he⟩

theorem lift_rate {R : ℝ} (h : RelayAchievable W R) : (R, 0) ∈ Region (oneSided W) false := by
  refine ⟨h.1, le_rfl, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := h.2 δ hδ
  refine ⟨k, fun n hkn hn => ?_⟩
  obtain ⟨M, C, hM, hr, he⟩ := hk n hkn hn
  exact ⟨M, 1, Code.lift C, hM, one_pos, hr, by simpa using hδ.le,
    (Code.lift_error C).le.trans he⟩

theorem C₁_oneSided (W : RationalRelayChannel) :
    C₁ (oneSided W) false = RelayCapacity W := by
  apply congrArg sSup
  ext R
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact project hp
  · exact fun h => ⟨(R, 0), lift_rate h, rfl⟩

theorem project_zero {R : ℝ × ℝ} (h : R ∈ Region (oneSided W) true) :
    R.1 ≤ RelayZeroErrorCapacity W := by
  refine le_of_forall_pos_le_add fun δ hδ => sub_le_iff_le_add.mp ?_
  obtain ⟨n, hn, M, N, C, hM, hN, hr, _, he⟩ := h.2.2 δ hδ
  obtain ⟨j, hj⟩ := C.exists_freeze hN
  have hz := (C.freeze j).zeroError_iff_avgError_zero.mpr
    (le_antisymm (hj.trans he) (C.freeze j).avgError_nonneg)
  exact hr.trans (le_csSup (relayZeroErrorRates_bddAbove W) ⟨n, M, C.freeze j, hn, hM, hz, rfl⟩)

theorem lift_zero {R : ℝ} (h : R ∈ relayZeroErrorRates W) :
    (R, 0) ∈ Region (oneSided W) true := by
  obtain ⟨n, M, C, hn, hM, hz, rfl⟩ := h
  refine ⟨(relayAchievable_of_zeroErrorCode C hn hM hz).1, le_rfl, fun δ hδ =>
    ⟨n, hn, M, 1, Code.lift C, hM, one_pos, sub_le_self _ hδ.le, by simpa using hδ.le, ?_⟩⟩
  rw [Code.lift_error, C.zeroError_iff_avgError_zero.mp hz]

theorem C₁_zero_oneSided (W : RationalRelayChannel) :
    C₁ (oneSided W) true = RelayZeroErrorCapacity W := by
  have h : ∀ r ∈ Prod.fst '' Region (oneSided W) true, r ≤ RelayZeroErrorCapacity W := by
    rintro _ ⟨p, hp, rfl⟩
    exact project_zero hp
  refine le_antisymm (csSup_le ⟨0, (0,0), lift_zero (zero_mem_relayZeroErrorRates W), rfl⟩ h)
    (csSup_le (relayZeroError_nonempty W) fun r hr => ?_)
  exact le_csSup ⟨_, h⟩ ⟨(r,0), lift_zero hr, rfl⟩

/-- Uniform fixed-additive-error approximation fails even with a singleton
first feedback alphabet. -/
def OneSidedHard (f : GFMAC2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ g : GFMAC2 → RatRep, Computable g ∧
    ∀ W, |(g (oneSided W)).toReal - f (oneSided W)| ≤ ε

/-- In this one-sided subclass the private observation `X` consists of
fresh fair bits. The public output is deterministic given the two inputs
and `X`, but is not fed back to either sender. -/
def FreshTape (W : RationalRelayChannel) : Prop :=
  (∃ e : ℕ, W.c = 2 ^ e) ∧
  ∃ out : Fin W.a → Fin W.b → Fin W.c → Fin W.d,
    ∀ s u x y, W.W s u x y = if y = out s u x then (1 : ℚ) / W.c else 0

theorem FreshTape.marginal (h : FreshTape W) (s u x) :
    ∑ y, W.W s u x y = (1 : ℚ) / W.c := by
  obtain ⟨_,out,ho⟩ := h
  simp [ho]

theorem FreshTape.parallel (h : FreshTape W) (t : ℕ) : FreshTape (W.parallel t) := by
  obtain ⟨⟨e,he⟩,out,ho⟩ := h
  let a := finPowEquiv W.a W.a_pos t
  let b := finPowEquiv W.b W.b_pos t
  let c := finPowEquiv W.c W.c_pos t
  let d := finPowEquiv W.d W.d_pos t
  let f := fun s u x j => out (a s j) (b u j) (c x j)
  unfold RationalRelayChannel.parallel
  refine ⟨⟨e*t, by change W.c ^ t = _; rw [he, pow_mul]⟩,
    fun s u x => d.symm (f s u x), fun s u x y => ?_⟩
  change (∏ j, W.W (a s j) (b u j) (c x j) (d y j)) =
    if y = d.symm (f s u x) then (1 : ℚ) / ↑(W.c ^ t) else 0
  split
  · rename_i hy
    rw [hy]
    simp [ho, f, one_div]
  · rename_i hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (mt d.eq_symm_apply.mpr hy)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ho, ite_eq_right hj])

theorem toy_fresh (h : ℕ) : FreshTape (toyRelayChannel h) :=
  ⟨⟨h+h,(pow_add 2 h h).symm⟩,toyDestOut h,fun _ _ _ _ => rfl⟩

/-- Even allowing a different estimator on each computable family of
promised tables is insufficient. No test for the promise is needed. -/
def TapeHard (f : GFMAC2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∀ A : Nat.Partrec.Code → RationalRelayChannel, Computable A →
    (∀ i, FreshTape (A i)) → ∃ g : Nat.Partrec.Code → RatRep, Computable g ∧
      ∀ i, |(g i).toReal - f (oneSided (A i))| ≤ ε

theorem TapeHard.oneSidedHard {f : GFMAC2 → ℝ} (h : TapeHard f) : OneSidedHard f := by
  rintro ε hε ⟨g,hg,ha⟩
  exact h ε hε fun A hA _ => ⟨_,hg.comp (computable_oneSided.comp hA),fun i => ha (A i)⟩

theorem TapeHard.no_program {f : GFMAC2 → ℝ} (h : TapeHard f)
    {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code)
    {α β : Type} [Primcodable α] [Primcodable β]
    {input : RationalRelayChannel → α} {post : β → RatRep}
    (hi : Computable input) (hp : Computable post) :
    ¬ ∀ W, FreshTape W → ∃ y : β,
      Encodable.encode y ∈ c.eval (Encodable.encode (input W)) ∧
      |(post y).toReal - f (oneSided W)| ≤ ε := by
  intro hc
  refine h ε hε fun A hA hf => ?_
  choose g hg he using fun i => hc (A i) (hf i)
  have hg' : Computable g := Computable.encode_iff.mp
    ((Nat.Partrec.Code.eval_part.comp (.const c)
      (Computable.encode.comp (hi.comp hA))).of_eq_tot hg)
  exact ⟨_,hp.comp hg',he⟩

/-- On the one-sided subclass the alphabet radix is fixed. A program only
has to return a rational on valid tables; it may diverge elsewhere. -/
theorem OneSidedHard.no_program {f : GFMAC2 → ℝ} (h : OneSidedHard f)
    {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - f (oneSided W)| ≤ ε := by
  intro hc
  choose g hg hq using hc
  have hcomp := (RationalRelayChannel.computable_iff_program g).mpr ⟨c,hg⟩
  exact h ε hε ⟨fun V => g V.1, hcomp.comp .fst, hq⟩

theorem axis_of_relay (h : RelayCapacityUncomputable) :
    OneSidedHard (fun V => C₁ V false) := by
  rintro ε hε ⟨g, hg, hs⟩
  exact h ε hε ⟨_, hg.comp computable_oneSided, fun W => by
    simpa only [Function.comp_apply, C₁_oneSided] using hs W⟩

theorem zero_axis_of_relay (h : RelayZeroErrorUncomputable) :
    OneSidedHard (fun V => C₁ V true) := by
  rintro ε hε ⟨g, hg, hs⟩
  exact h ε hε ⟨_, hg.comp computable_oneSided, fun W => by
    simpa only [Function.comp_apply, C₁_zero_oneSided] using hs W⟩

theorem axis_of_gap (h : RelayPointwiseFAGap) (z : Bool) :
    OneSidedHard (fun V => C₁ V z) := by
  cases z
  · exact axis_of_relay (relay_capacity_uncomputable_of_pointwiseFAGap h)
  · exact zero_axis_of_relay (relay_zero_error_uncomputable_of_pointwiseFAGap h)

/-! ## Attainment for arbitrary private feedback tables -/

variable {B : ℕ}

private theorem log_count {a e δ : ℝ} (ha : 0 < a) (hn : 0 < n) (hδ : 0 < δ)
    (h : (1-e) * a ≤ ((2 : ℝ)^B)^n) (he : e ≤ 1/2) (hl : e ≤ 0 ∨ 1 ≤ n * δ) :
    Real.logb 2 a / n ≤ B + δ := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  rcases hl with h0 | hlarge
  · have hc : a ≤ ((2 : ℝ)^B)^n := by nlinarith
    have hh := Real.logb_le_logb_of_le h₂ ha hc
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h₂] at hh
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have hc : a ≤ 2 * ((2 : ℝ)^B)^n := by nlinarith
    have hh := Real.logb_le_logb_of_le h₂ ha hc
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one h₂] at hh
    linarith

private theorem sum_le_of_count {R : ℝ × ℝ} {z : Bool} (h : R ∈ Region V z)
    (hc : ∀ {n M N} (C : Code V n M N), 0 < M → 0 < N →
      (1 - C.avgJointError) * ((M : ℝ) * N) ≤ ((2 : ℝ)^B)^n) : R.1 + R.2 ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (ε/3) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ ε/3 := min_le_left ..
  obtain ⟨n,e,hn,hu,ht,m,l,C,hm,hl,hr,hs,he⟩ := h.2.2.witness hd (min_le_right ..)
  have hu := log_count (by positivity) hn hd (hc C hm hl) (he.trans hu)
    (ht.imp_left he.trans)
  rw [Real.logb_mul (by positivity) (by positivity), add_div] at hu
  linarith

theorem zero_mem_region (V : GFMAC2) (z : Bool) : (0,0) ∈ Region V z := by
  refine ⟨le_rfl,le_rfl,fun δ hδ => ?_⟩
  have hb (n : ℕ) {e : ℝ} (he : 0 ≤ e) : Block V (0,0) δ e n := by
    let C : Code V n 1 1 := ⟨fun _ _ _ => ⟨0,V.1.a_pos⟩, fun _ _ _ => ⟨0,V.1.b_pos⟩,
      fun _ => (0,0)⟩
    have hz : C.ZeroError := fun _ _ _ _ _ => Subsingleton.elim ..
    exact ⟨1,1,C,one_pos,one_pos,by simpa using hδ.le,by simpa using hδ.le,
      (C.zeroError_iff_le_zero.mp hz).trans he⟩
  split
  · exact ⟨1,one_pos,hb _ le_rfl⟩
  · exact ⟨0,fun n _ _ => hb n hδ.le⟩

theorem isClosed_region (V : GFMAC2) (z : Bool) : IsClosed (Region V z) := by
  rw [← closure_subset_iff_isClosed]
  intro R hR
  have hpos : Region V z ⊆ Set.Ici (0,0) := fun _ h => ⟨h.1,h.2.1⟩
  have hR0 := closure_minimal hpos isClosed_Ici hR
  refine ⟨hR0.1,hR0.2,fun δ hδ => ?_⟩
  obtain ⟨S,hS,hd⟩ := Metric.mem_closure_iff.mp hR (δ/2) (half_pos hδ)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at hd
  have weaken {e e' : ℝ} {n : ℕ} (he : e ≤ e') :
      Block V S (δ/2) e n → Block V R δ e' n := by
    rintro ⟨M,N,C,hm,hn,h₁,h₂,herr⟩
    exact ⟨M,N,C,hm,hn,by linarith [hd.1.2],by linarith [hd.2.2],herr.trans he⟩
  have hs := hS.2.2 (δ/2) (half_pos hδ)
  cases z
  · obtain ⟨k,hk⟩ := hs
    exact ⟨k,fun n hkn hn => weaken (half_le_self hδ.le) (hk n hkn hn)⟩
  · obtain ⟨n,hn,hb⟩ := hs
    exact ⟨n,hn,weaken le_rfl hb⟩

theorem isCompact_region (V : GFMAC2) (z : Bool) : IsCompact (Region V z) := by
  let d := (V.1.d : ℝ)
  refine (isCompact_Icc (a := (0,0)) (b := (d,d))).of_isClosed_subset (isClosed_region V z) ?_
  intro R h
  have hu : R.1 + R.2 ≤ (V.1.d : ℝ) := by
    refine sum_le_of_count h fun C hm hn => (C.success_mass_le hm hn).trans ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.lt_two_pow_self (n := V.1.d)).le) _
  exact ⟨⟨h.1,h.2.1⟩,(le_add_of_nonneg_right h.2.1).trans hu,
    (le_add_of_nonneg_left h.1).trans hu⟩

theorem C₁_max (V : GFMAC2) (z : Bool) :
    IsGreatest (Prod.fst '' Region V z) (C₁ V z) :=
  ((isCompact_region V z).image continuous_fst).isGreatest_sSup
    ⟨_,(0,0),zero_mem_region V z,rfl⟩

theorem tilted_max (V : GFMAC2) (z : Bool) (K : ℝ) :
    IsGreatest ((fun R => K * R.1 + R.2) '' Region V z) (tilted V z K) := by
  have hc : Continuous (fun R : ℝ × ℝ => K * R.1 + R.2) :=
    (continuous_const.mul continuous_fst).add continuous_snd
  exact ((isCompact_region V z).image hc).isGreatest_sSup ⟨_,(0,0),zero_mem_region V z,rfl⟩

theorem axis_max (W : RationalRelayChannel) (z : Bool) :
    IsGreatest (Prod.fst '' Region (oneSided W) z) (C₁ (oneSided W) z) :=
  C₁_max _ _

abbrev Net := List (K2.RatRep × K2.RatRep)

/-- Both directions of the Hausdorff approximation in the sup norm. -/
def Covers (S : Set (ℝ × ℝ)) (L : Net) (ε : ℝ) : Prop :=
  (∀ R ∈ S, ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L, ∃ R ∈ S, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

def RegionHard (z : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : GFMAC2 → Net, Computable f ∧
    ∀ W, Covers (Region (oneSided W) z) (f (oneSided W)) ε

private def strip : Net → Net := List.map fun p => (p.1, K2.RatRep.ofNat 0)

private def netMax₁ : Net → RatRep :=
  (RatRep.equivTriple.symm ∘ K2.RatRep.equivTriple) ∘ K2.RatRep.maxPairSum ∘ strip

private theorem computable_netMax₁ : Computable netMax₁ := by
  have hstrip : Primrec strip :=
    Primrec.list_map .id ((Primrec.fst.comp .snd).pair (.const _))
  let convert := RatRep.equivTriple.symm ∘ K2.RatRep.equivTriple
  have hconvert : Primrec convert := Primrec.of_equiv_symm.comp Primrec.of_equiv
  exact (hconvert.comp (K2.RatRep.primrec_maxPairSum.comp hstrip)).to_comp

private theorem netMax₁_spec {z : Bool} {L : Net} {ε : ℝ} (hs : Covers (Region V z) L ε) :
    |(netMax₁ L).toReal - C₁ V z| ≤ ε := by
  have hg := C₁_max V z
  obtain ⟨R,hR,he⟩ := hg.1
  obtain ⟨p,hp,hp',_⟩ := hs.1 R hR
  have hmem : (p.1, K2.RatRep.ofNat 0) ∈ strip L := List.mem_map.mpr ⟨p,hp,rfl⟩
  have hlo := K2.RatRep.le_toReal_maxPairSum hmem
  obtain ⟨q,hq,hmax⟩ := K2.RatRep.exists_eq_toReal_maxPairSum (List.ne_nil_of_mem hmem)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  obtain ⟨T,hT,ht,_⟩ := hs.2 u hu
  have hhi : T.1 ≤ C₁ V z := hg.2 ⟨T,hT,rfl⟩
  simp only [K2.RatRep.toReal_ofNat, Nat.cast_zero, add_zero] at hlo hmax
  change |(K2.RatRep.maxPairSum (strip L)).toReal - C₁ V z| ≤ ε
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp').2], by linarith [(abs_le.mp ht).1]⟩

theorem region_of_axis {z : Bool} (ha : OneSidedHard (fun V => C₁ V z)) :
    RegionHard z := by
  rintro ε hε ⟨f,hf,hs⟩
  exact ha ε hε ⟨_,computable_netMax₁.comp hf,fun W => netMax₁_spec (hs W)⟩

theorem region_of_gap (h : RelayPointwiseFAGap) (z : Bool) : RegionHard z :=
  region_of_axis (axis_of_gap h z)

/-! ## The joint output bound and inclined supporting lines -/

/-- For a fixed pair of input letters no particular public letter has
probability greater than `2^B / |Y|`. This is a condition on one table row,
not a bound assumed on the operational capacity. -/
def RowBound (W : RationalRelayChannel) (B : ℕ) : Prop :=
  ∀ x u y, (∑ r, (W.W x u r y : ℝ)) ≤ (2 : ℝ)^B / W.d

theorem RowBound.of_card (h : W.d ≤ 2^B) : RowBound W B := by
  intro x u y
  have hrow : (∑ r, ∑ v, (W.W x u r v : ℝ)) = 1 := by exact_mod_cast W.W_sum_one x u
  calc
    _ ≤ ∑ r, ∑ v, (W.W x u r v : ℝ) :=
      Finset.sum_le_sum fun r _ => Finset.single_le_sum
        (f := fun v => (W.W x u r v : ℝ)) (fun _ _ => Rat.cast_nonneg.mpr (W.W_nonneg ..))
        (Finset.mem_univ y)
    _ = 1 := hrow
    _ ≤ _ := (one_le_div (Nat.cast_pos.mpr W.d_pos)).mpr (by exact_mod_cast h)

theorem RowBound.parallel (h : RowBound W B) (t : ℕ) : RowBound (W.parallel t) (t * B) := by
  intro x u y
  let f (k : Fin t) (r : Fin W.c) : ℝ :=
    W.W (finPowEquiv _ W.a_pos t x k) (finPowEquiv _ W.b_pos t u k)
      r (finPowEquiv _ W.d_pos t y k)
  have hp : (∏ k, ∑ r, f k r) ≤ ∏ _k : Fin t, (2 : ℝ)^B / W.d :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Rat.cast_nonneg.mpr (W.W_nonneg ..)) (fun _ _ => h ..)
  rw [Fintype.prod_sum f, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_pow, ← pow_mul, mul_comm B t] at hp
  unfold RationalRelayChannel.parallel
  rw [← Equiv.sum_comp (finPowEquiv W.c W.c_pos t).symm]
  simp only [Rat.cast_prod, Equiv.apply_symm_apply, Nat.cast_pow]
  exact hp

theorem RowBound.word (h : RowBound W B) (C : RelayCode W n M) (i : Fin M)
    (y : Fin n → Fin W.d) :
    ∑ r, C.blockProb i r y ≤ ((2 : ℝ)^B / W.d)^n := by
  induction n with
  | zero => simp [RelayCode.blockProb]
  | succ n ih =>
    let D : RelayCode W n M :=
      ⟨fun m t => C.enc m t.castSucc, fun t => C.relay t.castSucc, fun _ => i⟩
    have hp (r : Fin n → Fin W.c) (u : Fin W.c) :
        C.blockProb i (Fin.snoc r u) y = D.blockProb i r (Fin.init y) *
          (W.W (C.enc i (Fin.last n)) (C.relay (Fin.last n) r) u (y (Fin.last n)) : ℝ) := by
      have hr (t : Fin n) : C.relayInput (Fin.snoc r u) t.castSucc = D.relayInput r t := by
        apply congrArg (C.relay t.castSucc)
        funext k
        exact Fin.snoc_castSucc (α := fun _ => Fin W.c) u r (k.castLT (k.isLt.trans t.isLt))
      have hl : C.relayInput (Fin.snoc r u) (Fin.last n) = C.relay (Fin.last n) r := by
        apply congrArg (C.relay (Fin.last n))
        funext k
        exact Fin.snoc_castSucc (α := fun _ => Fin W.c) u r k
      rw [RelayCode.blockProb, Fin.prod_univ_castSucc]
      simp only [hr, hl, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [Code.sum_last, pow_succ]
    simp_rw [hp, ← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih D (Fin.init y)) (by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h ..) (D.nonneg_blockProb ..)

theorem RowBound.count (h : RowBound W B) (C : Code (oneSided W) n M N)
    (hm : 0 < M) (hn : 0 < N) :
    (1 - C.avgJointError) * ((M : ℝ) * N) ≤ ((2 : ℝ)^B)^n := by
  rw [C.success_mass hm hn]
  have hd : (W.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr W.d_pos.ne'
  calc
    _ ≤ ∑ _ : Fin n → Fin W.d, ((2 : ℝ)^B / W.d)^n := by
      refine Finset.sum_le_sum fun y _ => ?_
      simp_rw [← C.freeze_prob]
      exact h.word ..
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hd)]

theorem sum_le {R : ℝ × ℝ} {z : Bool} (h : R ∈ Region (oneSided W) z)
    (hc : RowBound W B) : R.1 + R.2 ≤ B :=
  sum_le_of_count h hc.count

theorem RowBound.axis_le (hc : RowBound W B) (z : Bool) : C₁ (oneSided W) z ≤ B := by
  obtain ⟨R,hR,he⟩ := (axis_max W z).1
  rw [← he]
  exact (le_add_of_nonneg_right hR.2.1).trans (sum_le hR hc)

def points (L : Net) : Set (ℝ × ℝ) :=
  (fun p : K2.RatRep × K2.RatRep => (p.1.toReal,p.2.toReal)) '' {p | p ∈ L}

/-- Nonemptiness matters: Mathlib's real Hausdorff distance to the empty
set is zero. The product metric here is the maximum of coordinate distances. -/
def HausdorffHard (z : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : GFMAC2 → Net, Computable f ∧
    ∀ W, (points (f (oneSided W))).Nonempty ∧
      Metric.hausdorffDist (Region (oneSided W) z) (points (f (oneSided W))) ≤ ε

theorem covers_of_hausdorff {z : Bool} {L : Net} {ε : ℝ} (hn : (points L).Nonempty)
    (hd : Metric.hausdorffDist (Region V z) (points L) ≤ ε) : Covers (Region V z) L ε := by
  have ht : (points L).Finite := L.finite_toSet.image _
  have hr : (Region V z).Nonempty := ⟨(0,0),zero_mem_region V z⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hr hn (isCompact_region _ _).isBounded ht.isBounded
  constructor
  · intro p hp
    obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := ht.isCompact.exists_infDist_eq_dist hn p
    have hu := (Metric.infDist_le_hausdorffDist_of_mem hp hfin).trans hd
    exact ⟨q,hq,by simpa only [he, Prod.dist_eq, Real.dist_eq, max_le_iff] using hu⟩
  · intro q hq
    have hq' : (q.1.toReal,q.2.toReal) ∈ points L := ⟨q,hq,rfl⟩
    obtain ⟨p,hp,he⟩ := (isCompact_region V z).exists_infDist_eq_dist hr (q.1.toReal,q.2.toReal)
    rw [Metric.hausdorffEDist_comm] at hfin
    rw [Metric.hausdorffDist_comm] at hd
    have hu := (Metric.infDist_le_hausdorffDist_of_mem hq' hfin).trans hd
    rw [he, dist_comm] at hu
    exact ⟨p,hp,by simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using hu⟩

theorem covers_iff_hausdorff {z : Bool} {L : Net} {ε : ℝ} :
    Covers (Region V z) L ε ↔ (points L).Nonempty ∧
      Metric.hausdorffDist (Region V z) (points L) ≤ ε := by
  refine ⟨fun h => ?_, fun h => covers_of_hausdorff h.1 h.2⟩
  obtain ⟨q,hq,he,_⟩ := h.1 _ (zero_mem_region V z)
  refine ⟨⟨_,q,hq,rfl⟩,Metric.hausdorffDist_le_of_mem_dist ((abs_nonneg _).trans he) ?_ ?_⟩
  · intro R hR
    obtain ⟨p,hp,hd⟩ := h.1 R hR
    exact ⟨_,⟨p,hp,rfl⟩,by simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using hd⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨R,hR,hd⟩ := h.2 p hp
    refine ⟨R,hR,?_⟩
    rw [dist_comm]
    simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using hd

theorem hausdorff_of_region {z : Bool} (h : RegionHard z) : HausdorffHard z := by
  rintro ε hε ⟨f,hf,ha⟩
  exact h ε hε ⟨f,hf,fun W => covers_iff_hausdorff.mpr (ha W)⟩

theorem tilted_bounds (hc : RowBound W B) (z : Bool) {K : ℝ} (hK : 1 < K) :
    K * C₁ (oneSided W) z ≤ tilted (oneSided W) z K ∧
    tilted (oneSided W) z K ≤ (K - 1) * C₁ (oneSided W) z + B := by
  have hg := axis_max W z
  have ht := tilted_max (oneSided W) z K
  obtain ⟨p,hp,he⟩ := hg.1
  constructor
  · rw [← he]
    exact (le_add_of_nonneg_right hp.2.1).trans (ht.2 ⟨p,hp,rfl⟩)
  · obtain ⟨R,hR,hmax⟩ := ht.1
    rw [← hmax]
    have hl : R.1 ≤ C₁ (oneSided W) z := hg.2 ⟨R,hR,rfl⟩
    linarith only [sum_le hR hc, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hK.le)]

theorem toy_axis (b : ℕ) (hb : 0 < b) (z : Bool) :
    C₁ (oneSided ((toyRelayChannel 0).parallel b)) z = b := by
  cases z
  · rw [C₁_oneSided, relayCapacity_parallel _ hb, toyRelayChannel_capacity]; simp
  · rw [C₁_zero_oneSided, relayZeroErrorCapacity_parallel _ hb, toyRelayChannel_zeroErrorCapacity]
    simp

theorem toy_tilted (b : ℕ) (hb : 0 < b) (z : Bool) {K : ℝ} (hK : 1 < K) :
    tilted (oneSided ((toyRelayChannel 0).parallel b)) z K = K * b := by
  have hc : RowBound (toyRelayChannel 0) 1 := RowBound.of_card (by decide)
  have ht := tilted_bounds (hc.parallel b) z hK
  rw [toy_axis b hb z, Nat.mul_one] at ht
  exact le_antisymm (by linarith [ht.2]) ht.1

open SubgroupTestValue (SubgroupTestData)

/-- The marginal row condition is needed for tilted supports but not for
projection. The NO bound refers only to a single message at the source. -/
structure Reduction where
  channel : SubgroupTestData → RationalRelayChannel
  bench : SubgroupTestData → ℕ
  den : SubgroupTestData → ℕ
  computable_channel : Computable channel
  computable_bench : Computable bench
  computable_den : Computable den
  positive : ∀ T, 0 < bench T ∧ 0 < den T
  tape : ∀ T, FreshTape (channel T)
  cut : ∀ T, RowBound (channel T) (bench T)
  yes : ∀ T, K2.FA.WellFormed T → (∃ σ, K2.FA.Perfect T σ) →
    (bench T : ℝ) ≤ RelayZeroErrorCapacity (channel T)
  no : ∀ T, K2.FA.WellFormed T → (∀ σ, (1/2 : ℝ) ≤ 1 - T.value σ) →
    RelayCapacity (channel T) ≤ (bench T : ℝ) - 1 / den T

theorem Reduction.gap (D : Reduction) : RelayPointwiseFAGap :=
  ⟨D.channel, D.bench, fun _ => 1, D.den, D.computable_channel, D.computable_bench,
    Computable.const _, D.computable_den, fun T hw =>
      ⟨one_pos, (D.positive T).2, D.yes T hw, by simpa only [Nat.cast_one] using D.no T hw⟩⟩

/-- One compiler for both error criteria. The clock length used in the
zero-error codes is not needed to print either the table or its threshold. -/
theorem Reduction.amplified_gap (D : Reduction) {k : ℕ} (hk : 0 < k) :
    ∃ (test : Nat.Partrec.Code → RationalRelayChannel) (b : Nat.Partrec.Code → ℕ),
      Computable test ∧ Computable b ∧ ∀ c,
        0 < b c ∧ FreshTape (test c) ∧ RowBound (test c) (b c) ∧ ∀ z,
          ((c.eval 0).Dom → C₁ (oneSided (test c)) z = b c) ∧
          (¬ (c.eval 0).Dom → C₁ (oneSided (test c)) z ≤ (b c : ℝ) - k) := by
  obtain ⟨run,hrun,hs⟩ :=
    K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  let t := fun c => k * D.den (run c)
  let b := fun c => t c * D.bench (run c)
  let test := fun c => (D.channel (run c)).parallel (t c)
  have ht : Computable t :=
    Primrec.nat_mul.to_comp.comp (.const k) (D.computable_den.comp hrun)
  refine ⟨test,b,RationalRelayChannel.computable_parallel.comp (D.computable_channel.comp hrun) ht,
    Primrec.nat_mul.to_comp.comp ht (D.computable_bench.comp hrun),fun c => ?_⟩
  obtain ⟨hw,hy,hn⟩ := hs c
  obtain ⟨hB,hD⟩ := D.positive (run c)
  have ht0 : 0 < t c := Nat.mul_pos hk hD
  have hc : RowBound (test c) (b c) := (D.cut (run c)).parallel (t c)
  refine ⟨Nat.mul_pos ht0 hB,(D.tape (run c)).parallel (t c),hc,fun z => ?_⟩
  have hx : RelayZeroErrorCapacity (test c) ≤ C₁ (oneSided (test c)) z ∧
      C₁ (oneSided (test c)) z ≤ RelayCapacity (test c) := by
    cases z
    · rw [C₁_oneSided]; exact ⟨relayZeroErrorCapacity_le_relayCapacity _,le_rfl⟩
    · rw [C₁_zero_oneSided]; exact ⟨le_rfl,relayZeroErrorCapacity_le_relayCapacity _⟩
  have hb' : (b c : ℝ) = (t c : ℝ) * D.bench (run c) := Nat.cast_mul ..
  have ht' : (0 : ℝ) < t c := Nat.cast_pos.mpr ht0
  constructor
  · intro hyes
    refine le_antisymm (hc.axis_le z) (le_trans ?_ hx.1)
    rw [show test c = (D.channel (run c)).parallel (t c) from rfl,
      relayZeroErrorCapacity_parallel _ ht0, hb']
    exact mul_le_mul_of_nonneg_left (D.yes _ hw (hy hyes)) ht'.le
  · intro hno
    apply hx.2.trans
    rw [show test c = (D.channel (run c)).parallel (t c) from rfl,
      relayCapacity_parallel _ ht0, hb']
    refine (mul_le_mul_of_nonneg_left (D.no _ hw (hn hno)) ht'.le).trans_eq ?_
    rw [mul_sub, show (t c : ℝ) = k * (D.den (run c) : ℝ) from Nat.cast_mul ..]
    have : (D.den (run c) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    field_simp

private def asRat := K2.RatRep.equivTriple.symm ∘ RatRep.equivTriple

private theorem computable_asRat : Computable asRat :=
  ((Primrec.of_equiv_symm (e := K2.RatRep.equivTriple)).comp
    (Primrec.of_equiv (e := RatRep.equivTriple))).to_comp

/-- Comparing with a noiseless first axis removes the need to compute `K`.
The first-axis gap is multiplied by `s = 1` for projection,
and `s = K - 1` for the tilted sum. Both queries use only fresh tapes. -/
theorem Reduction.support_hard (D : Reduction) (z : Bool) {f : GFMAC2 → ℝ} {K s : ℝ}
    (hK : 0 < K) (hpos : 0 < s)
    (bounds : ∀ {W B}, RowBound W B →
      K * C₁ (oneSided W) z ≤ f (oneSided W) ∧
      f (oneSided W) ≤ s * C₁ (oneSided W) z + (K-s) * B) : TapeHard f := by
  intro ε hε oracle
  let m := ⌈2*ε⌉₊
  have hm : 2*ε ≤ (m : ℝ) := Nat.le_ceil _
  obtain ⟨k,hk⟩ := exists_nat_gt (((m : ℝ) + 2*ε) / s)
  have hk' := (div_lt_iff₀ hpos).mp hk
  have hk0 : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < ((m : ℝ) + 2*ε) / s).trans hk)
  obtain ⟨test,b,hTest,hb,hgap⟩ := D.amplified_gap hk0
  let ref := fun c => (toyRelayChannel 0).parallel (b c)
  obtain ⟨g,hg,hg'⟩ := oracle test hTest (fun c => (hgap c).2.1)
  obtain ⟨r,hr,hr'⟩ := oracle ref
    (RationalRelayChannel.computable_parallel.comp (.const (toyRelayChannel 0)) hb)
    (fun c => (toy_fresh 0).parallel (b c))
  let dec := fun c => (asRat (r c)).leBool ((asRat (g c)).add (K2.RatRep.ofNat m))
  have hd : Computable dec := K2.RatRep.primrec₂_leBool.to_comp.comp (computable_asRat.comp hr)
    (K2.RatRep.primrec₂_add.to_comp.comp (computable_asRat.comp hg) (.const _))
  have hiff (c : Nat.Partrec.Code) : dec c = true ↔ (c.eval 0).Dom := by
    obtain ⟨hb0,_,hrow,hz⟩ := hgap c
    obtain ⟨hy,hn⟩ := hz z
    have hqr : |(asRat (r c)).toReal - K * b c| ≤ ε := by
      have hc : RowBound (toyRelayChannel 0) 1 := RowBound.of_card (by decide)
      have hh := bounds (hc.parallel (b c))
      rw [toy_axis _ hb0 z, Nat.mul_one] at hh
      have he : f (oneSided (ref c)) = K * b c := le_antisymm (by linarith [hh.2]) hh.1
      rw [← he]
      exact hr' c
    have hqt : |(asRat (g c)).toReal - f (oneSided (test c))| ≤ ε := hg' c
    have htlt := bounds hrow
    simp only [dec, K2.RatRep.leBool_eq_true_iff, K2.RatRep.toReal_add, K2.RatRep.toReal_ofNat]
    constructor
    · intro hge
      by_contra hno
      linarith only [hge, hk', (abs_le.mp hqr).1, (abs_le.mp hqt).2, htlt.2,
        mul_le_mul_of_nonneg_left (hn hno) hpos.le]
    · intro hyes
      linarith only [hm, (abs_le.mp hqr).2, (abs_le.mp hqt).1, htlt.1,
        mul_le_mul_of_nonneg_left (hy hyes).ge hK.le]
  exact ComputablePred.halting_problem 0
    ((Computable.computablePred (p := fun c => dec c = true)
      (hd.of_eq fun c => by cases dec c <;> rfl)).of_eq hiff)

theorem Reduction.axis_tape_hard (D : Reduction) (z : Bool) : TapeHard (fun V => C₁ V z) :=
  D.support_hard z (K := 1) (s := 1) one_pos one_pos (by intros; simp)

theorem Reduction.tilted_tape_hard (D : Reduction) (z : Bool) {K : ℝ} (hK : 1 < K) :
    TapeHard (fun V => tilted V z K) := by
  refine D.support_hard z (zero_lt_one.trans hK) (sub_pos.mpr hK) fun {_ _} h => ?_
  simpa only [sub_sub_cancel, one_mul] using tilted_bounds h z hK

theorem Reduction.tilted_hard (D : Reduction) (z : Bool) {K : ℝ} (hK : 1 < K) :
    OneSidedHard (fun V => tilted V z K) :=
  (D.tilted_tape_hard z hK).oneSidedHard

/-- The two-mask delay-one example has a genuine nonzero axis in both regimes. -/
theorem toy :
    C₁ (oneSided (toyRelayChannel 2)) true = 3 ∧
    C₁ (oneSided (toyRelayChannel 2)) false = 3 := by
  rw [C₁_zero_oneSided, C₁_oneSided]
  exact toyRelayChannel_two_capacities

#print axioms C₁_oneSided
#print axioms C₁_zero_oneSided
#print axioms computable_iff_program
#print axioms feedback_coordinates
#print axioms Code.sum_blockProb
#print axioms Code.cast_avgJointErrorRat
#print axioms Code.encode_eq
#print axioms Code.exists_primrec_avgJointErrorRat
#print axioms Code.primrec_avgJointErrorRat
#print axioms Code.error_program
#print axioms Code.zeroError_iff_le_zero
#print axioms Code.success_mass
#print axioms FreshTape.marginal
#print axioms FreshTape.parallel
#print axioms isCompact_region
#print axioms C₁_max
#print axioms tilted_max
#print axioms covers_iff_hausdorff
#print axioms axis_of_gap
#print axioms region_of_gap
#print axioms Reduction.amplified_gap
#print axioms Reduction.support_hard
#print axioms Reduction.tilted_hard
#print axioms toy_tilted
#print axioms toy

end GFMAC2

/-! ## Three senders: two independent helpers with a common private observation

The first sender has no feedback. The other two see the same past `r`.
The agreement table below is a memoryless transformation, not a restriction
on admissible codes. Given either helper's strategy, the other can only
choose between that strategy's symbol and a fixed symbol in each slot.
-/

structure GFMAC3 where
  base : RationalRelayChannel
  b : ℕ
  c : ℕ
  b_pos : 0 < b
  c_pos : 0 < c
  combine : Fin b → Fin c → Fin base.b

namespace GFMAC3

open GFMAC2 (oneSided Operational)

/-- Flatten the two auxiliary inputs. The common private observation is
the first output of this joint table, not the public output. -/
abbrev table (V : GFMAC3) : RationalRelayChannel where
  a := V.base.a
  b := V.b * V.c
  c := V.base.c
  d := V.base.d
  a_pos := V.base.a_pos
  b_pos := Nat.mul_pos V.b_pos V.c_pos
  c_pos := V.base.c_pos
  d_pos := V.base.d_pos
  W x p := V.base.W x (V.combine (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  W_nonneg _ _ _ _ := V.base.W_nonneg ..
  W_sum_one _ _ := V.base.W_sum_one ..

abbrev gate (W : RationalRelayChannel) : GFMAC3 where
  base := W
  b := W.b
  c := W.b
  b_pos := W.b_pos
  c_pos := W.b_pos
  combine u v := if u = v then u else ⟨0,W.b_pos⟩

theorem gate_fresh {W : RationalRelayChannel} (h : GFMAC2.FreshTape W) :
    GFMAC2.FreshTape (gate W).table := by
  obtain ⟨he,out,ho⟩ := h
  exact ⟨he,fun s p => out s ((gate W).combine (finProdFinEquiv.symm p).1
    (finProdFinEquiv.symm p).2),fun _ _ _ _ => ho ..⟩

abbrev Input := ℕ × ℕ × RationalRelayChannel

def input (V : GFMAC3) : Input := (V.b, V.c, V.table)

theorem computable_gate : Computable (fun W => (gate W).input) := by
  have ha := Primrec.fst.comp RationalRelayChannel.primrec_dims
  have hs := Primrec.snd.comp RationalRelayChannel.primrec_dims
  have hb := Primrec.fst.comp hs
  refine hb.to_comp.pair (hb.to_comp.pair ?_)
  let f (W : RationalRelayChannel) (p : ℕ × ℕ × ℕ × ℕ) :=
    let i := p.2.1 / W.b
    let j := p.2.1 % W.b
    (W.lookup (p.1, (if i = j then i else 0), p.2.2)).getD (0,0)
  have hf : Computable₂ f := by
    have ht : Primrec fun p : RationalRelayChannel × ℕ × ℕ × ℕ × ℕ => p.2 := .snd
    have hu := Primrec.fst.comp (Primrec.snd.comp ht)
    have hi := Primrec.nat_div.comp hu (hb.comp Primrec.fst)
    have hj := Primrec.nat_mod.comp hu (hb.comp Primrec.fst)
    have hg := Primrec.ite (Primrec.eq.comp hi hj) hi (Primrec.const 0)
    have hl := RationalRelayChannel.primrec₂_lookup.comp .fst
      ((Primrec.fst.comp ht).pair (hg.pair (Primrec.snd.comp (Primrec.snd.comp ht))))
    exact (Primrec.option_getD.comp hl (.const (0,0))).to_comp
  refine RationalRelayChannel.computable_of_table (fun W => (gate W).table)
    (ha.pair ((Primrec.nat_mul.comp hb hb).pair (Primrec.snd.comp hs))).to_comp hf ?_
  intro W x p r y
  let uv : Fin W.b × Fin W.b := finProdFinEquiv.symm p
  have hu : (if p.val / W.b = p.val % W.b then p.val / W.b else 0) =
      ((gate W).combine uv.1 uv.2).val := by
    change (if uv.1.val = uv.2.val then uv.1.val else 0) = _
    simp [gate, Fin.val_inj, apply_ite Fin.val]
  unfold f
  dsimp only
  rw [hu, W.lookup_fin]
  rfl

structure Code (V : GFMAC3) (n M N P : ℕ) where
  enc₁ : Fin M → Fin n → Fin V.base.a
  enc₂ : Fin N → (t : Fin n) → (Fin t.val → Fin V.base.c) → Fin V.b
  enc₃ : Fin P → (t : Fin n) → (Fin t.val → Fin V.base.c) → Fin V.c
  dec : (Fin n → Fin V.base.d) → Fin M × Fin N × Fin P

variable {V : GFMAC3} {W : RationalRelayChannel} {n M N P : ℕ}

namespace Code

def equivTables (V : GFMAC3) (n M N P : ℕ) : Code V n M N P ≃
    (Fin M → Fin n → Fin V.base.a) ×
    (Fin N → Fin (∑ t : Fin n, V.base.c ^ t.val) → Fin V.b) ×
    (Fin P → Fin (∑ t : Fin n, V.base.c ^ t.val) → Fin V.c) ×
    (Fin (V.base.d ^ n) → Fin M × Fin N × Fin P) where
  toFun C := (C.enc₁,
    fun j => Sigma.uncurry (C.enc₂ j) ∘ (RelayCode.historyEquiv n V.base.c).symm,
    fun k => Sigma.uncurry (C.enc₃ k) ∘ (RelayCode.historyEquiv n V.base.c).symm,
    C.dec ∘ finFunctionFinEquiv.symm)
  invFun p := ⟨p.1, fun j t r => p.2.1 j (RelayCode.historyEquiv n V.base.c ⟨t,r⟩),
    fun k t r => p.2.2.1 k (RelayCode.historyEquiv n V.base.c ⟨t,r⟩),
    fun y => p.2.2.2 (finFunctionFinEquiv y)⟩
  left_inv C := by simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl
  right_inv p := by simp [Function.comp_def, Sigma.uncurry]

instance : Fintype (Code V n M N P) := Fintype.ofEquiv _ (equivTables V n M N P).symm
instance : Primcodable (Code V n M N P) := Primcodable.ofEquiv _ (equivTables V n M N P)

abbrev Raw := List (List ℕ) × List (List ℕ) × List (List ℕ) × List (ℕ × ℕ × ℕ)

def toRaw (C : Code V n M N P) : Raw :=
  let t := equivTables V n M N P C
  (GFMAC2.Code.rows t.1, GFMAC2.Code.rows t.2.1, GFMAC2.Code.rows t.2.2.1,
    List.ofFn fun y => ((t.2.2.2 y).1.val,(t.2.2.2 y).2.1.val,(t.2.2.2 y).2.2.val))

theorem encode_eq (C : Code V n M N P) : Encodable.encode C = Encodable.encode C.toRaw := by
  let t := equivTables V n M N P C
  rw [toRaw, Encodable.encode_prod_val, Encodable.encode_prod_val, Encodable.encode_prod_val]
  exact congrArg₂ Nat.pair (GFMAC2.Code.encode_rows t.1)
    (congrArg₂ Nat.pair (GFMAC2.Code.encode_rows t.2.1)
      (congrArg₂ Nat.pair (GFMAC2.Code.encode_rows t.2.2.1)
        (GFMAC2.Code.encode_table t.2.2.2 (fun p => (p.1.val,p.2.1.val,p.2.2.val)) (fun _ => rfl))))

theorem primrec_toRaw : Primrec (@toRaw V n M N P) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq encode_eq)

/-- Pairing the two uniform indices preserves the joint error exactly.
The two local encoding functions still receive only their respective indices. -/
def pair (C : Code V n M N P) : GFMAC2.Code (oneSided V.base) n M (N * P) where
  enc₁ i t _ := C.enc₁ i t
  enc₂ jk t r := V.combine (C.enc₂ (finProdFinEquiv.symm jk).1 t r)
    (C.enc₃ (finProdFinEquiv.symm jk).2 t r)
  dec y := ((C.dec y).1, finProdFinEquiv (C.dec y).2)

/-- The flattened table is evaluated with separate helper messages. The
helpers can agree on the past observation, but not see each other's index. -/
def blockProb (C : Code V n M N P) (i : Fin M) (j : Fin N) (k : Fin P)
    (r : Fin n → Fin V.base.c) (y : Fin n → Fin V.base.d) : ℝ :=
  ∏ t, let past := fun u : Fin t.val => r (u.castLT (u.isLt.trans t.isLt))
       (V.table.W (C.enc₁ i t) (finProdFinEquiv (C.enc₂ j t past,C.enc₃ k t past))
         (r t) (y t) : ℝ)

theorem pair_blockProb (C : Code V n M N P) (i j k r y) :
    C.pair.blockProb i (finProdFinEquiv (j,k)) r y = C.blockProb i j k r y := by
  simp only [GFMAC2.Code.blockProb, GFMAC2.Code.letterProb, pair, blockProb,
    GFMAC2.obs₂_oneSided, Equiv.symm_apply_apply]

theorem sum_blockProb (C : Code V n M N P) (i j k) : ∑ r, ∑ y, C.blockProb i j k r y = 1 := by
  simp_rw [← C.pair_blockProb]
  exact C.pair.sum_blockProb ..

noncomputable def avgJointError (C : Code V n M N P) : ℝ := C.pair.avgJointError

private theorem pair_dec_eq (C : Code V n M N P) (y i j k) :
    C.pair.dec y = (i,finProdFinEquiv (j,k)) ↔ C.dec y = (i,j,k) := by
  simp only [pair, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

theorem avgJointError_eq (C : Code V n M N P) :
    C.avgJointError =
      (∑ j, ∑ k, ∑ i, ∑ r, ∑ y, if C.dec y = (i,j,k) then 0 else C.blockProb i j k r y) /
        ((M : ℝ) * N * P) := by
  rw [avgJointError, GFMAC2.Code.avgJointError, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Nat.cast_mul, mul_assoc]
  simp only [GFMAC2.Code.conditionalError, C.pair_dec_eq, C.pair_blockProb,
    ← Finset.sum_div, div_div]

def avgJointErrorRat (C : Code V n M N P) : ℚ := C.pair.avgJointErrorRat

theorem cast_avgJointErrorRat (C : Code V n M N P) :
    (C.avgJointErrorRat : ℝ) = C.avgJointError :=
  C.pair.cast_avgJointErrorRat

def ZeroError (C : Code V n M N P) : Prop := C.pair.ZeroError

instance (C : Code V n M N P) : Decidable C.ZeroError := inferInstanceAs (Decidable C.pair.ZeroError)

theorem zeroError_iff (C : Code V n M N P) : C.ZeroError ↔ C.avgJointError = 0 :=
  C.pair.zeroError_iff

theorem zeroError_iff_blockProb (C : Code V n M N P) :
    C.ZeroError ↔ ∀ i j k r y, 0 < C.blockProb i j k r y → C.dec y = (i,j,k) := by
  constructor
  · intro h i j k r y hp
    rw [← C.pair_blockProb] at hp
    exact (C.pair_dec_eq ..).mp (h _ _ _ _ hp)
  · intro h i jk r y hp
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective jk
    rw [C.pair_blockProb] at hp
    exact (C.pair_dec_eq ..).mpr (h _ _ _ _ _ hp)

section Evaluation

open GFMAC2.Code.Eval Primrec

-- The evaluator sees the flattened transition law, not `base` or `combine`.
private def actions₃ (U : Input) (P : ℕ) (s : Raw) (p : Query) :=
  let k := index U.2.2.c p.2.2.2 (IC.digitNat U.2.2.c p.2.2.1)
  let u := read s.2.1 (p.2.1 / P) k
  let v := read s.2.2.1 (p.2.1 % P) k
  (read s.1 p.1 p.2.2.2, v + U.2.1 * u)

private def decoded (P : ℕ) (s : Raw) (y : ℕ) :=
  let p := s.2.2.2.getD y (0,0,0)
  (p.1, p.2.2 + P * p.2.1)

private theorem pr_actions₃ {A : Type} [Primcodable A] {u : A → Input} {k : A → ℕ} {s : A → Raw}
    (hu : Primrec u) (hk : Primrec k) (hs : Primrec s) :
    Primrec₂ fun a => actions₃ (u a) (k a) (s a) := by
  have hp := snd (α := A) (β := Query)
  have hv := snd.comp (hu.comp (fst (β := Query)))
  have hc := fst.comp (snd.comp (snd.comp (RationalRelayChannel.primrec_dims.comp (snd.comp hv))))
  have hj := fst.comp (snd.comp hp)
  have hr := fst.comp (snd.comp (snd.comp hp))
  have ht := snd.comp (snd.comp (snd.comp hp))
  have hi := pr_index hc ht
    (IC.primrec_digitNat (hc.comp fst) (hr.comp fst) (snd (β := ℕ))).to₂
  have h := hs.comp (fst (β := Query))
  have h₂ := pr_read (fst.comp (snd.comp h)) (nat_div.comp hj (hk.comp fst)) hi
  have h₃ := pr_read (fst.comp (snd.comp (snd.comp h))) (nat_mod.comp hj (hk.comp fst)) hi
  exact (pr_read (fst.comp h) (fst.comp hp) ht).pair
    (nat_add.comp h₃ (nat_mul.comp (fst.comp hv) h₂))

/-- Both helper tables are evaluated separately at the same strict prefix.
The printed input is exactly the one used by the sum-capacity problem. -/
theorem exists_primrec_avgJointErrorRat :
    ∃ f : Input × ℕ × ℕ × ℕ × ℕ × Raw → RatRep, Primrec f ∧
      ∀ {V : GFMAC3} {n M N P : ℕ} (C : Code V n M N P),
        f (V.input,n,M,N,P,C.toRaw) = RatRep.ofRat C.avgJointErrorRat := by
  refine ⟨fun p => evaluate p.1.2.2 p.2.1 p.2.2.1 (p.2.2.2.1 * p.2.2.2.2.1)
      (actions₃ p.1 p.2.2.2.2.1 p.2.2.2.2.2) (decoded p.2.2.2.2.1 p.2.2.2.2.2), ?_, ?_⟩
  · have h := snd (α := Input) (β := ℕ × ℕ × ℕ × ℕ × Raw)
    have u := snd.comp (snd.comp h)
    have k := fst.comp (snd.comp u)
    have s := snd.comp (snd.comp u)
    have d := (list_getD (0,0,0)).comp ((snd.comp (snd.comp (snd.comp s))).comp fst) (snd (β := ℕ))
    have hd := (fst.comp d).pair (nat_add.comp (snd.comp (snd.comp d))
      (nat_mul.comp (k.comp fst) (fst.comp (snd.comp d))))
    exact pr_evaluate (snd.comp (snd.comp fst)) (fst.comp h) (fst.comp (snd.comp h))
      (nat_mul.comp (fst.comp u) k) (pr_actions₃ fst k s) hd.to₂
  · intro V n M N P C
    refine evaluate_eq C.pair V.table rfl rfl (actions₃ V.input P C.toRaw) (decoded P C.toRaw) ?_ ?_
    · intro y
      simp only [decoded, toRaw, get_ofFn]
      rfl
    intro i j r y t
    let x := finFunctionFinEquiv.symm r
    let past := fun k : Fin t.val => x (k.castLT (k.isLt.trans t.isLt))
    let jk := finProdFinEquiv.symm j
    let u := C.enc₂ jk.1 t past
    let v := C.enc₃ jk.2 t past
    have ha : actions₃ V.input P C.toRaw (i.val,j.val,r.val,t.val) =
        ((C.enc₁ i t).val, (finProdFinEquiv (u,v)).val) := by
      have h₁ := read_rows C.enc₁ i t
      have h₂ := read_history C.enc₂ jk.1 t past (IC.digitNat V.base.c r.val) (fun _ => rfl)
      have h₃ := read_history C.enc₃ jk.2 t past (IC.digitNat V.base.c r.val) (fun _ => rfl)
      exact Prod.ext h₁ (congrArg₂ (fun b a => b + V.c * a) h₃ h₂)
    rw [ha]
    refine (weight_eq V.table (C.enc₁ i t) (finProdFinEquiv (u,v))
      (x t) (finFunctionFinEquiv.symm y t)).trans ?_
    simp only [table, Equiv.symm_apply_apply]
    rfl

theorem primrec_avgJointErrorRat (V : GFMAC3) (n M N P : ℕ) :
    Primrec fun C : Code V n M N P => RatRep.ofRat C.avgJointErrorRat := by
  obtain ⟨_,hf,he⟩ := exists_primrec_avgJointErrorRat
  exact (hf.comp ((const V.input).pair ((const n).pair
    ((const M).pair ((const N).pair ((const P).pair primrec_toRaw)))))).of_eq he

theorem error_program :
    ∃ c : Nat.Partrec.Code, ∀ {V : GFMAC3} {n M N P : ℕ} (C : Code V n M N P),
      Encodable.encode (C.avgJointErrorRat, decide C.ZeroError) ∈
        c.eval (Encodable.encode ((V.b,V.c,V.table.toRaw),n,M,N,P,C.toRaw)) := by
  obtain ⟨_,hf,he⟩ := exists_primrec_avgJointErrorRat
  obtain ⟨c,hc⟩ := program hf
  refine ⟨c,fun {V n M N P} C => ?_⟩
  have hraw : Encodable.encode ((V.b,V.c,V.table.toRaw),n,M,N,P,C.toRaw) =
      Encodable.encode (V.input,n,M,N,P,C.toRaw) := rfl
  have hz : C.ZeroError ↔ C.avgJointErrorRat = 0 := C.pair.zeroError_iff_rat
  rw [hraw, decide_eq_decide.mpr hz]
  exact hc (V.input,n,M,N,P,C.toRaw) C.avgJointErrorRat (he C)

end Evaluation

def lift (C : RelayCode W n M) : Code (gate W) n M 1 1 where
  enc₁ := C.enc
  enc₂ _ := C.relay
  enc₃ _ := C.relay
  dec y := (C.dec y,0,0)

theorem lift_error (C : RelayCode W n M) : (lift C).avgJointError = C.avgError := by
  have hp : (lift C).pair = GFMAC2.Code.lift C := by
    simp only [pair, lift, gate, ↓reduceIte, GFMAC2.Code.lift]
    rfl
  rw [avgJointError, hp]
  exact GFMAC2.Code.lift_error C

private theorem count_choice {J : ℕ} (C : Code (gate W) n M N P)
    (hm : 0 < M) (hn : 0 < N) (hp : 0 < P)
    (f : Fin J → (t : Fin n) → (Fin t.val → Fin W.c) → Fin W.b)
    (h : ∀ a : Fin (N * P), ∃ j, ∀ t r, C.pair.enc₂ a t r = f j t r ∨
      C.pair.enc₂ a t r = ⟨0,W.b_pos⟩) :
    (1 - C.avgJointError) * ((M : ℝ) * ↑(N * P)) ≤ (M : ℝ) * J * 2^n := by
  let D (j : Fin J) (s : Fin n → Bool) : RelayCode W n M :=
    ⟨C.enc₁, fun t r => if s t then f j t r else ⟨0,W.b_pos⟩, fun y => (C.dec y).1⟩
  have hmarg (i : Fin M) (a : Fin (N * P)) (r : Fin n → Fin W.c) (y : Fin n → Fin W.d) :
      C.pair.blockProb i a r y ≤ ∑ j, ∑ s, ∑ m, (D j s).blockProb m r y := by
    obtain ⟨j,hj⟩ := h a
    let past (t : Fin n) := fun k : Fin t.val => r (k.castLT (k.isLt.trans t.isLt))
    let s := fun t => decide (C.pair.enc₂ a t (past t) = f j t (past t))
    have he : C.pair.blockProb i a r y = (D j s).blockProb i r y := by
      rw [← GFMAC2.Code.freeze_prob]
      refine Finset.prod_congr rfl fun t _ => ?_
      change (W.W (C.enc₁ i t) (C.pair.enc₂ a t (past t)) _ _ : ℝ) =
        (W.W (C.enc₁ i t) (if s t then f j t (past t) else ⟨0,W.b_pos⟩) _ _ : ℝ)
      by_cases ht : C.pair.enc₂ a t (past t) = f j t (past t)
      · simp [s,ht]
      · rw [ite_eq_right (by simpa [s] using ht), (hj t (past t)).resolve_left ht]
    rw [he]
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun m _ => (D k b).nonneg_blockProb m r y) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (fun b _ =>
      Finset.sum_nonneg fun m _ => (D j b).nonneg_blockProb m r y) (Finset.mem_univ s))
    exact Finset.single_le_sum (fun m _ => (D j s).nonneg_blockProb m r y) (Finset.mem_univ i)
  rw [avgJointError, C.pair.success_mass hm (Nat.mul_pos hn hp)]
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun r _ => hmarg _ _ r y).trans_eq ?_
  rw [Finset.sum_comm]
  have hswap {α β γ δ η : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η]
      (g : α → β → γ → δ → η → ℝ) :
      (∑ x, ∑ y, ∑ j, ∑ s, ∑ m, g j s m x y) = ∑ j, ∑ s, ∑ m, ∑ x, ∑ y, g j s m x y := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : δ × η) (q : α × β × γ) => g q.1 q.2.1 q.2.2 p.1 p.2))
  rw [hswap (fun j s m r y => (D j s).blockProb m r y)]
  simp [RelayCode.sum_blockProb]
  ring

theorem helper_counts (C : Code (gate W) n M N P) (hm : 0 < M) (hn : 0 < N) (hp : 0 < P) :
    (1 - C.avgJointError) * N ≤ (2 : ℝ)^n ∧ (1 - C.avgJointError) * P ≤ (2 : ℝ)^n := by
  have h₂ := C.count_choice hm hn hp C.enc₃ (by
    intro a
    refine ⟨(finProdFinEquiv.symm a).2, fun t r => ?_⟩
    dsimp only [pair,gate]
    split <;> simp_all only [or_true, true_or, eq_self])
  have h₃ := C.count_choice hm hn hp C.enc₂ (by
    intro a
    refine ⟨(finProdFinEquiv.symm a).1, fun t r => ?_⟩
    dsimp only [pair,gate]
    split <;> simp)
  rw [Nat.cast_mul] at h₂ h₃
  exact ⟨le_of_mul_le_mul_left (by linarith only [h₂]) (by positivity : (0 : ℝ) < M * (P : ℝ)),
    le_of_mul_le_mul_left (by linarith only [h₃]) (by positivity : (0 : ℝ) < M * (N : ℝ))⟩

end Code

def Block (V : GFMAC3) (R : ℝ × ℝ × ℝ) (δ e : ℝ) (n : ℕ) : Prop :=
  ∃ M N P, ∃ C : Code V n M N P, 0 < M ∧ 0 < N ∧ 0 < P ∧
    R.1 - δ ≤ Real.logb 2 (M : ℝ) / n ∧ R.2.1 - δ ≤ Real.logb 2 (N : ℝ) / n ∧
    R.2.2 - δ ≤ Real.logb 2 (P : ℝ) / n ∧ C.avgJointError ≤ e

def Region (V : GFMAC3) (z : Bool) : Set (ℝ × ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧ Operational z (Block V R)}

noncomputable def sumCapacity (V : GFMAC3) (z : Bool) : ℝ :=
  sSup ((fun R => R.1 + R.2.1 + R.2.2) '' Region V z)

theorem lift_region {z : Bool} {R : ℝ × ℝ} (h : R ∈ GFMAC2.Region (oneSided W) z) :
    (R.1,0,0) ∈ Region (gate W) z := by
  refine ⟨h.1, le_rfl, le_rfl, h.2.2.mono ?_⟩
  rintro δ e n hδ ⟨M,N,C,hm,hn,hr,_,he⟩
  obtain ⟨j,hj⟩ := C.exists_freeze hn
  exact ⟨M,1,1,Code.lift (C.freeze j),hm,one_pos,one_pos,hr,by simpa using hδ.le,
    by simpa using hδ.le, (Code.lift_error _).le.trans (hj.trans he)⟩

/-- A single helper knowing both helper indices can simulate the code.
Both component rates must be approximated to half the desired tolerance. -/
theorem pair_region {z : Bool} {R : ℝ × ℝ × ℝ} (h : R ∈ Region V z) :
    (R.1,R.2.1 + R.2.2) ∈ GFMAC2.Region (oneSided V.base) z := by
  refine ⟨h.1,add_nonneg h.2.1 h.2.2.1,fun δ hd => ?_⟩
  have pairBlock {e e' : ℝ} {n : ℕ} (hee : e ≤ e') :
      Block V R (δ/2) e n → GFMAC2.Block (oneSided V.base) (R.1,R.2.1 + R.2.2) δ e' n := by
    rintro ⟨M,N,P,C,hm,hn,hp,hr,hs,ht,he⟩
    refine ⟨M,N*P,C.pair,hm,Nat.mul_pos hn hp,
      (sub_le_sub_left (half_le_self hd.le) _).trans hr,?_,he.trans hee⟩
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_div]
    dsimp only
    linarith
  have hh := h.2.2.2 (δ/2) (half_pos hd)
  cases z
  · obtain ⟨k,hk⟩ := hh
    exact ⟨k,fun n hkn hn => pairBlock (half_le_self hd.le) (hk n hkn hn)⟩
  · obtain ⟨n,hn,hb⟩ := hh
    exact ⟨n,hn,pairBlock le_rfl hb⟩

theorem region_bound {z : Bool} {R : ℝ × ℝ × ℝ} (h : R ∈ Region (gate W) z) :
    R.1 + R.2.1 + R.2.2 ≤ GFMAC2.C₁ (oneSided W) z + 2 := by
  have hx : R.1 ≤ GFMAC2.C₁ (oneSided W) z :=
    (GFMAC2.axis_max W z).2 ⟨_,pair_region h,rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨n,e,hn,hb,hl,M,N,P,C,hm,hu,hv,_,ha,hc,he⟩ :=
    h.2.2.2.witness hd (min_le_right ..)
  obtain ⟨h₂,h₃⟩ := C.helper_counts hm hu hv
  have hi := GFMAC2.log_count (B := 1) (Nat.cast_pos.mpr hu) hn hd
    (by simpa using h₂) (he.trans hb) (hl.imp_left he.trans)
  have hj := GFMAC2.log_count (B := 1) (Nat.cast_pos.mpr hv) hn hd
    (by simpa using h₃) (he.trans hb) (hl.imp_left he.trans)
  norm_num only [Nat.cast_one] at hi hj
  linarith only [hx,ha,hc,hi,hj,show δ ≤ ε/4 from min_le_left ..]

theorem sum_bounds (W : RationalRelayChannel) (z : Bool) :
    GFMAC2.C₁ (oneSided W) z ≤ sumCapacity (gate W) z ∧
      sumCapacity (gate W) z ≤ GFMAC2.C₁ (oneSided W) z + 2 := by
  let S := (fun R : ℝ × ℝ × ℝ => R.1 + R.2.1 + R.2.2) '' Region (gate W) z
  have hm : GFMAC2.C₁ (oneSided W) z ∈ S := by
    obtain ⟨p,hp,he⟩ := (GFMAC2.axis_max W z).1
    exact ⟨_,lift_region hp,by simpa using he⟩
  have hb : ∀ r ∈ S, r ≤ GFMAC2.C₁ (oneSided W) z + 2 := by
    rintro _ ⟨R,hR,rfl⟩
    exact region_bound hR
  exact ⟨le_csSup ⟨_,hb⟩ hm,csSup_le ⟨_,hm⟩ hb⟩

theorem sum_le_of_row {B : ℕ} (hc : GFMAC2.RowBound W B) (z : Bool) :
    sumCapacity (gate W) z ≤ B := by
  refine csSup_le ⟨_,_,lift_region (GFMAC2.zero_mem_region (oneSided W) z),rfl⟩ ?_
  rintro _ ⟨R,hR,rfl⟩
  change R.1 + R.2.1 + R.2.2 ≤ (B : ℝ)
  rw [add_assoc]
  exact GFMAC2.sum_le (pair_region hR) hc

theorem toy (z : Bool) :
    3 ≤ sumCapacity (gate (toyRelayChannel 2)) z ∧ sumCapacity (gate (toyRelayChannel 2)) z ≤ 5 := by
  have ha : GFMAC2.C₁ (oneSided (toyRelayChannel 2)) z = 3 := by
    cases z
    · exact GFMAC2.toy.2
    · exact GFMAC2.toy.1
  have h := sum_bounds (toyRelayChannel 2) z
  rw [ha] at h
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem axis_approx {z : Bool} {q ε : ℝ} (h : |q - sumCapacity (gate W) z| ≤ ε) :
    |q - GFMAC2.C₁ (oneSided W) z| ≤ ε + 2 := by
  obtain ⟨hl,hu⟩ := sum_bounds W z
  obtain ⟨hl',hu'⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def SumHard (z : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : Input → RatRep, Computable f ∧
    ∀ V : GFMAC3, |(f V.input).toReal - sumCapacity V z| ≤ ε

theorem gate_of_axis {z : Bool} (h : GFMAC2.OneSidedHard (fun V => GFMAC2.C₁ V z))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ g : RationalRelayChannel → RatRep, Computable g ∧
      ∀ W, |(g W).toReal - sumCapacity (gate W) z| ≤ ε := by
  rintro ⟨g,hg,ha⟩
  exact h (ε+2) (by positivity) ⟨_, hg.comp .fst, fun W => axis_approx (ha W)⟩

theorem sum_of_axis {z : Bool} (h : GFMAC2.OneSidedHard (fun V => GFMAC2.C₁ V z)) :
    SumHard z := by
  rintro ε hε ⟨f,hf,ha⟩
  exact gate_of_axis h hε ⟨_, hf.comp computable_gate, fun W => ha (gate W)⟩

#print axioms computable_gate
#print axioms gate_fresh
#print axioms Code.sum_blockProb
#print axioms Code.avgJointError_eq
#print axioms Code.zeroError_iff_blockProb
#print axioms Code.cast_avgJointErrorRat
#print axioms Code.encode_eq
#print axioms Code.exists_primrec_avgJointErrorRat
#print axioms Code.primrec_avgJointErrorRat
#print axioms Code.error_program
#print axioms pair_region
#print axioms sum_bounds
#print axioms sum_le_of_row
#print axioms toy
#print axioms sum_of_axis

end GFMAC3

/-! ## A clocked channel from the deterministic Z-interference table

The private observation `X` is a fresh uniform table. The helper supplies
`D` and the source supplies the control letter. In the converse the entire
sequence of fresh tables becomes the *first message* of a Z-interference
code. Its first receiver recovers that message exactly. For achievability
one must additionally realize the matching by strictly causal forwarding.
-/

namespace GFMAC2.Clocked

noncomputable section

open SubgroupTestValue (SubgroupTestData FiniteAction)
open ZIC (xSize ySize replySize ports readLen tableLen tableEquiv controlEquiv replyEquiv
  TableIn Control Reply Letter2 unitRead generator)
open scoped Classical BigOperators

variable {T : SubgroupTestData} {n M : ℕ}

-- Keep characteristic inference on rational casts from evaluating the tape alphabet.
attribute [local irreducible] ZIC.xSize

def bench (T : SubgroupTestData) := IC.bParam T + ports T * (2 + readLen T)

def answer (T : SubgroupTestData) (s : Fin (ySize T)) (d x : Fin (xSize T)) :
    Fin (replySize T) :=
  (ZIC.channel T).f2 (finProdFinEquiv (x,d)) s

lemma uniform_sum {b d : ℕ} (hb : 0 < b) (f : Fin b → Fin d) :
    (∑ x, ∑ y, if y = f x then (1 : ℚ) / b else 0) = 1 := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')

abbrev wire (T : SubgroupTestData) : RationalRelayChannel where
  a := ySize T
  b := xSize T
  c := xSize T
  d := replySize T
  a_pos := (ZIC.channel T).a2_pos
  b_pos := (ZIC.channel T).b1_pos
  c_pos := (ZIC.channel T).b1_pos
  d_pos := (ZIC.channel T).b2_pos
  W s d x y := if y = answer T s d x then (1 : ℚ) / xSize T else 0
  W_nonneg _ _ _ _ := ite_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) le_rfl
  W_sum_one s d := uniform_sum (ZIC.channel T).b1_pos (answer T s d)

theorem wire_fresh (T : SubgroupTestData) : FreshTape (wire T) :=
  ⟨⟨ports T * tableLen T, by change xSize T = _; rw [xSize]⟩,answer T,fun _ _ _ _ => rfl⟩

theorem computable_wire : Computable wire := by
  let table (T : SubgroupTestData) (p : ℕ × ℕ × ℕ × ℕ) :=
    let a := (ZIC.rawTable T (p.2.2.1 * xSize T + p.2.1, p.1)).2
    (if p.2.2.2 = a then 1 else 0, xSize T)
  have ht : Primrec₂ table := by
    have hp : Primrec fun p : SubgroupTestData × ℕ × ℕ × ℕ × ℕ => p.2 := .snd
    have hu := Primrec.snd.comp hp
    have hv := Primrec.snd.comp hu
    have hx := ZIC.pr_xSize.comp (Primrec.fst (β := ℕ × ℕ × ℕ × ℕ))
    have hi := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp hv) hx)
      (Primrec.fst.comp hu)
    have ha := Primrec.snd.comp (ZIC.pr_rawTable.comp .fst (hi.pair (Primrec.fst.comp hp)))
    exact ((Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hv) ha) (.const 1) (.const 0)).pair hx).to₂
  refine (RationalRelayChannel.computable_iff_table wire).mpr
    ⟨(ZIC.pr_ySize.pair (ZIC.pr_xSize.pair (ZIC.pr_xSize.pair ZIC.pr_replySize))).to_comp,
      table,ht.to_comp,fun T s d x y => ?_⟩
  refine ⟨(wire T).c_pos, ?_⟩
  have he : (ZIC.rawTable T (x.val * xSize T + d.val,s.val)).2 = (answer T s d x).val := by
    rw [← IC.finProdFinEquiv_val x d]
    exact congrArg Prod.snd (ZIC.rawTable_eq T (finProdFinEquiv (x,d)) s)
  simp only [table, he, Fin.val_inj, RationalRelayChannel.pairToRat, wire]
  split <;> simp

private lemma decode_answer (s : Fin (ySize T)) (d x : Fin (xSize T)) :
    (replyEquiv T).symm (answer T s d x) =
      ZIC.reply T ((tableEquiv T).symm x) ((tableEquiv T).symm d) ((controlEquiv T).symm s) := by
  simp only [answer, ZIC.channel, Equiv.symm_apply_apply]

/-- Even conditional on both inputs, specifying a public letter fixes a
whole readout of the fresh table. The extra bits in `replySize` are not
available for transmitting the second user's message. -/
theorem row (T : SubgroupTestData) : RowBound (wire T) (bench T) := by
  intro s d y
  let v := (controlEquiv T).symm s
  let pad := Budget.xorPad v.2.2.2.2
  let a := pad.symm ((replyEquiv T).symm y).2.2.2
  let read := unitRead T v.1 v.2.1 false v.2.2.1
  have hread (x : Fin (xSize T)) (h : y = answer T s d x) :
      read ((tableEquiv T).symm x) = a := by
    apply pad.eq_symm_apply.mpr
    rw [h, decode_answer]
    rfl
  have hsize : replySize T = 2 ^ bench T * 2 ^ (ports T * readLen T) := by
    rw [ZIC.replySize, ZIC.sSize, ZIC.uSize, bench, Nat.mul_add, pow_add, pow_add,
      Nat.mul_comm (ports T) 2, pow_mul 2 2, show (2 : ℕ)^2 = 4 by decide]
    simp only [mul_assoc]
  calc
    _ = 𝔼 x : Fin (xSize T), if y = answer T s d x then (1 : ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((if y = answer T s d x then (1 : ℚ) / xSize T else 0 : ℚ) : ℝ) = _
      split <;> simp
    _ ≤ 𝔼 x : Fin (xSize T), if read ((tableEquiv T).symm x) = a then (1 : ℝ) else 0 := by
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : y = answer T s d x
      · rw [ite_eq_left h, ite_eq_left (hread x h)]
      · rw [ite_eq_right h]
        exact ite_nonneg zero_le_one le_rfl
    _ = 𝔼 x : TableIn T, if read x = a then (1 : ℝ) else 0 :=
      Fintype.expect_equiv (tableEquiv T).symm _ _ (fun _ => rfl)
    _ = ((2 : ℝ)^(ports T * readLen T))⁻¹ :=
      Budget.read_uniform (fun k => (IC.Registry.label v.1 v.2.1 (generator T k) false).val + 1)
        v.2.2.1 a
    _ = _ := by
      change _ = (2 : ℝ) ^ bench T / replySize T
      rw [hsize, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num)), one_div]

def play (C : RelayCode (wire T) n M) (i : Fin M) (x : Fin n → Fin (xSize T)) (t : Fin n) :=
  answer T (C.enc i t) (C.relayInput x t) (x t)

theorem mass (C : RelayCode (wire T) n M) (i x y) :
    C.blockProb i x y = if y = play C i x then ((xSize T : ℝ)^n)⁻¹ else 0 := by
  change (∏ t, ((if y t = play C i x t then (1 : ℚ) / xSize T else 0 : ℚ) : ℝ)) = _
  by_cases h : y = play C i x
  · subst y
    simp [one_div]
  · rw [ite_eq_right h]
    obtain ⟨t,ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- All choices of the private noise word are equally likely. Encoder 1
of the IC can compute the relay actions from this word alone. -/
def simulate (C : RelayCode (wire T) n M) : IC.ICCode (ZIC.channel T) n (xSize T ^ n) M where
  enc1 j t := let x := finFunctionFinEquiv.symm j
              finProdFinEquiv (x t, C.relayInput x t)
  enc2 := C.enc
  dec1 := finFunctionFinEquiv
  dec2 := C.dec

theorem simulate_error (C : RelayCode (wire T) n M) :
    (simulate C).avgJointError = C.avgError := by
  let e := (finFunctionFinEquiv (m := xSize T) (n := n)).symm
  have hc (j i) : (simulate C).Correct j i ↔ C.dec (play C i (e j)) = i := by
    have h₁ : (simulate C).dec1 ((simulate C).out1 j i) = j := by
      apply (Equiv.symm_apply_eq e).mpr
      funext t
      exact congrArg (fun p : Fin (xSize T) × Fin (xSize T) => p.1)
        (finProdFinEquiv.symm_apply_apply (e j t, C.relayInput (e j) t))
    exact and_iff_right h₁
  have hcount : ((simulate C).errors.card : ℝ) =
      ∑ i, ∑ x, if C.dec (play C i x) = i then (0 : ℝ) else 1 := by
    rw [IC.ICCode.errors, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv e _ _ fun j => ?_
    simp only [hc, ite_not]
  have he (i x) :
      (∑ y, if C.dec y = i then 0 else C.blockProb i x y) =
        (if C.dec (play C i x) = i then (0 : ℝ) else 1) / (xSize T : ℝ)^n := by
    rw [Finset.sum_eq_single (play C i x)]
    · simp only [mass, ↓reduceIte]
      split <;> simp [one_div]
    · intro y _ hy
      simp only [mass, ite_eq_right hy, ite_self]
    · simp
  rw [IC.ICCode.avgJointError, hcount, Nat.cast_pow, RelayCode.avgError]
  simp_rw [he, ← Finset.sum_div]
  rw [div_div]

theorem simulate_rate {R : ℝ} (h : RelayAchievable (wire T) R) :
    IC.InICCapacityRegion (ZIC.channel T) (↑(ports T * tableLen T), R) := by
  refine ⟨Nat.cast_nonneg _, h.1, fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := h.2 ε hε
  refine ⟨k, fun n hkn hn => ?_⟩
  obtain ⟨M,C,hm,hr,he⟩ := hk n hkn hn
  refine ⟨_,M,simulate C,pow_pos (wire T).c_pos _,hm,?_,hr,(simulate_error C).le.trans he⟩
  rw [Nat.cast_pow, Real.logb_pow, xSize, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact sub_le_self _ hε.le

theorem capacity_bound (hw : K2.FA.WellFormed T)
    (hno : ∀ σ, (1/2 : ℝ) ≤ 1 - T.value σ) :
    RelayCapacity (wire T) ≤ (bench T : ℝ) - 1 / IC.epsDen T := by
  refine csSup_le (relayCapacity_nonempty _) fun R hR => ?_
  have h := (IC.le_icSumCapacity (simulate_rate hR)).trans (ZIC.no_capacity hw hno)
  rw [ZIC.target, Nat.cast_add, add_sub_assoc, IC.epsReal, IC.epsNum, Nat.cast_one] at h
  exact le_of_add_le_add_left h

set_option maxHeartbeats 800000 in
/-- Send a full letter on the forward prefix. Off that prefix the source
still supplies a valid registry and the negative selectors needed to
recover earlier payloads. There is no cyclic access to future tables. -/
theorem forward_code {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ)
    {l : ℕ} (hl : l ≤ σ.N)
    (forward : ∀ a (t : Fin σ.N), t.val < l → t < σ.σ a t) :
    ∃ C : RelayCode (wire T) σ.N (2 ^ (l * bench T)), C.ZeroError := by
  choose r hr using IC.Registry.yes_model σ hy (IC.bParam T)
  let V := ZIC.msg2Equiv T l
  let f := Fin.castLE hl
  let route (k : Fin (ports T)) := σ.σ (generator T k)
  let v (i : Fin (2 ^ (l * bench T))) (t : Fin σ.N) : Letter2 T :=
    if h : t.val < l then V i ⟨t.val,h⟩
    else (⟨0,Nat.two_pow_pos _⟩,fun _ => 0,fun _ _ => false)
  let Z := fun i t => (v i t).1
  let S := fun i t => (v i t).2.1
  let U := fun i t => (v i t).2.2
  let R := fun i t k => S i ((route k).symm t) k
  let ctrl := fun i t => ((Z i t,r (Z i) t,S i t,R i t,U i t) : Control T)
  let D (t : Fin σ.N) (past : Fin t.val → Fin (xSize T)) : TableIn T := fun p =>
    if h : (route p.1).symm t < t then
      (tableEquiv T).symm (past ⟨((route p.1).symm t).val,h⟩) p
    else false
  let decode (a : Fin σ.N → Reply T) (t : Fin l) : Letter2 T :=
    ((a (f t)).1, (a (f t)).2.1, fun k j =>
      Bool.xor ((a (f t)).2.2.2 k j) ((a (route k (f t))).2.2.1 k j))
  let C : RelayCode (wire T) σ.N (2 ^ (l * bench T)) := {
    enc := fun i t => controlEquiv T (ctrl i t)
    relay := fun t past => tableEquiv T (D t past)
    dec := fun y => V.symm (decode (fun t => (replyEquiv T).symm (y t))) }
  refine ⟨C, fun i x y hy' => ?_⟩
  rw [mass] at hy'
  have he : y = play C i x := by
    by_contra h
    rw [ite_eq_right h] at hy'
    exact lt_irrefl _ hy'
  subst y
  let X := fun t => (tableEquiv T).symm (x t)
  let B := fun t => (tableEquiv T).symm (C.relayInput x t)
  let A := fun t => (replyEquiv T).symm (play C i x t)
  have ha (t) : A t = ZIC.reply T (X t) (B t) (ctrl i t) := by
    change (replyEquiv T).symm (answer T (controlEquiv T (ctrl i t)) (C.relayInput x t) (x t)) = _
    rw [decode_answer, Equiv.symm_apply_apply]
  have hB (t : Fin l) (k : Fin (ports T)) (j) : B (route k (f t)) (k,j) = X (f t) (k,j) := by
    let u := route k (f t)
    have hu : (route k).symm u < u := by
      rw [show (route k).symm u = f t from (route k).symm_apply_apply _]
      exact forward _ _ t.isLt
    have hb : B u (k,j) = X ((route k).symm u) (k,j) := by
      simp only [B, C, RelayCode.relayInput, Equiv.symm_apply_apply, D, dite_eq_left hu]
      rfl
    exact hb.trans (congrArg (fun s => X s (k,j)) ((route k).symm_apply_apply (f t)))
  have hread (t : Fin l) (k : Fin (ports T)) :
      (A (route k (f t))).2.2.1 k =
        unitRead T (Z i (f t)) (r (Z i) (f t)) false (S i (f t)) (X (f t)) k := by
    have hlabel : IC.Registry.label (Z i (route k (f t))) (r (Z i) (route k (f t)))
        (generator T k) true =
        IC.Registry.label (Z i (f t)) (r (Z i) (f t)) (generator T k) false :=
      (hr (Z i) (f t,generator T k)).symm
    rw [ha]
    simp only [ZIC.reply, ctrl, unitRead, Budget.read, hlabel, R, Equiv.symm_apply_apply, hB]
  change V.symm (decode A) = i
  apply (Equiv.symm_apply_eq _).mpr
  funext t
  have hv : (Z i (f t), S i (f t), U i (f t)) = V i t := by
    change v i (f t) = _
    have ht : (f t).val < l := t.isLt
    exact dite_eq_left ht
  refine Eq.trans (Prod.ext ?_ (Prod.ext ?_ ?_)) hv
  · exact congrArg (fun a : Reply T => a.1) (ha (f t))
  · exact congrArg (fun a : Reply T => a.2.1) (ha (f t))
  · funext k j
    change Bool.xor ((A (f t)).2.2.2 k j) ((A (route k (f t))).2.2.1 k j) = U i (f t) k j
    rw [hread, ha]
    change Bool.xor (Bool.xor (U i (f t) k j) _) _ = U i (f t) k j
    simp [ctrl]

private lemma prefix_rate {q m : ℕ} (b : ℕ) (hq : 0 < q) (hm : 0 < m) :
    (b : ℝ) = Real.logb 2 (↑(2 ^ ((q-1)*m*b) : ℕ) : ℝ) / ↑(q*m) + (b : ℝ)/q := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
  field_simp
  ring

theorem yes_capacity (h : ∃ σ, K2.FA.Perfect T σ) :
    (bench (Clock.test T) : ℝ) ≤ RelayZeroErrorCapacity (wire (Clock.test T)) := by
  obtain ⟨σ,hy⟩ := h
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨q,hq⟩ := exists_nat_gt ((bench (Clock.test T) : ℝ) / δ)
  have hq0 : 0 < q := Nat.cast_pos.mp ((div_nonneg (Nat.cast_nonneg _) hδ.le).trans_lt hq)
  obtain ⟨C,hC⟩ := forward_code (Clock.yes hy hq0)
    (Nat.mul_le_mul_right σ.N (Nat.sub_le q 1)) (Clock.layered_forward σ hq0)
  rw [prefix_rate _ hq0 σ.N_pos]
  refine add_le_add (le_csSup (relayZeroErrorRates_bddAbove _)
    ⟨_,_,C,Nat.mul_pos hq0 σ.N_pos,Nat.two_pow_pos _,hC,rfl⟩) ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hq0), mul_comm]
  exact ((div_lt_iff₀ hδ).mp hq).le

def reduction : Reduction where
  channel := wire ∘ Clock.test
  bench := bench ∘ Clock.test
  den := IC.epsDen ∘ Clock.test
  computable_channel := computable_wire.comp Clock.primrec_test.to_comp
  computable_bench := (Primrec.nat_add.comp IC.primrec_bParam
    (Primrec.nat_mul.comp ZIC.pr_ports
      (Primrec.nat_add.comp (Primrec.const 2) ZIC.pr_readLen))).to_comp.comp Clock.primrec_test.to_comp
  computable_den := IC.computable_epsDen.comp Clock.primrec_test.to_comp
  positive _ := ⟨Nat.add_pos_left (IC.bParam_pos _) _, IC.epsDen_pos _⟩
  tape T := wire_fresh (Clock.test T)
  cut T := row (Clock.test T)
  yes _ _ := yes_capacity
  no _ hw hn := capacity_bound (Clock.wellFormed hw) (Clock.no hn)

#print axioms computable_wire
#print axioms wire_fresh
#print axioms row
#print axioms simulate_error
#print axioms capacity_bound
#print axioms forward_code
#print axioms yes_capacity
#print axioms reduction

end

end GFMAC2.Clocked

namespace GFMAC2

/-- The same computable test table works for every tilt and both error
criteria. Apply the agreement gate *after* amplification: its two helper
bits per use cost just two, not two per parallel coordinate. -/
theorem halting_gap (k : ℕ) :
    ∃ (W : Nat.Partrec.Code → RationalRelayChannel) (b : Nat.Partrec.Code → ℕ),
      Computable W ∧ Computable b ∧ ∀ c,
        FreshTape (W c) ∧ RowBound (W c) (b c) ∧ ∀ z,
          ((c.eval 0).Dom →
            ((b c : ℝ),0) ∈ Region (oneSided (W c)) z ∧
            C₁ (oneSided (W c)) z = b c ∧
            (∀ K : ℝ, 1 < K → tilted (oneSided (W c)) z K = K * b c) ∧
            GFMAC3.sumCapacity (GFMAC3.gate (W c)) z = b c) ∧
          (¬ (c.eval 0).Dom →
            C₁ (oneSided (W c)) z ≤ (b c : ℝ) - (k + 3) ∧
            (∀ K : ℝ, 1 < K → tilted (oneSided (W c)) z K ≤ K * b c - (K-1) * (k+3)) ∧
            GFMAC3.sumCapacity (GFMAC3.gate (W c)) z ≤ (b c : ℝ) - (k + 1)) := by
  obtain ⟨W,b,hW,hb,hs⟩ := Clocked.reduction.amplified_gap (k := k + 3) (by omega)
  refine ⟨W,b,hW,hb,fun c => ?_⟩
  obtain ⟨_,hf,hc,hz⟩ := hs c
  refine ⟨hf,hc,fun z => ?_⟩
  obtain ⟨hy,hn⟩ := hz z
  obtain ⟨hl,hu⟩ := GFMAC3.sum_bounds (W c) z
  constructor
  · intro h
    have he := hy h
    refine ⟨?_,he,fun K hK => ?_,le_antisymm (GFMAC3.sum_le_of_row hc z) (he.ge.trans hl)⟩
    · obtain ⟨R,hR,h₁⟩ := (axis_max (W c) z).1
      have h₂ : R.2 = 0 := le_antisymm (by linarith [sum_le hR hc]) hR.2.1
      rwa [← he, ← h₁, ← h₂]
    · have ht := tilted_bounds hc z hK
      rw [he] at ht
      exact le_antisymm (by linarith [ht.2]) ht.1
  · intro h
    have ha := hn h
    push_cast at ha
    refine ⟨ha,fun K hK => ?_,by linarith only [hu,ha]⟩
    linarith only [(tilted_bounds hc z hK).2,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hK.le)]

theorem first_capacity_uncomputable (z : Bool) : OneSidedHard (fun V => C₁ V z) :=
  axis_of_gap Clocked.reduction.gap z

theorem tilted_capacity_uncomputable (z : Bool) {K : ℝ} (hK : 1 < K) :
    OneSidedHard (fun V => tilted V z K) :=
  Clocked.reduction.tilted_hard z hK

theorem capacity_region_uncomputable (z : Bool) : RegionHard z :=
  region_of_axis (first_capacity_uncomputable z)

theorem hausdorff_uncomputable (z : Bool) : HausdorffHard z :=
  hausdorff_of_region (capacity_region_uncomputable z)

theorem first_capacity_no_tape_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W, FreshTape W → ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - C₁ (oneSided W) z| ≤ ε :=
  (Clocked.reduction.axis_tape_hard z).no_program hε c
    RationalRelayChannel.primrec_toRaw.to_comp Computable.id

theorem tilted_capacity_no_tape_program (z : Bool) {K ε : ℝ} (hK : 1 < K) (hε : 0 < ε)
    (c : Nat.Partrec.Code) :
    ¬ ∀ W, FreshTape W → ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - tilted (oneSided W) z K| ≤ ε :=
  (Clocked.reduction.tilted_tape_hard z hK).no_program hε c
    RationalRelayChannel.primrec_toRaw.to_comp Computable.id

theorem hausdorff_no_tape_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W, FreshTape W → ∃ L : Net,
      Encodable.encode L ∈ c.eval (Encodable.encode W.toRaw) ∧ (points L).Nonempty ∧
      Metric.hausdorffDist (Region (oneSided W) z) (points L) ≤ ε := by
  intro hc
  refine (Clocked.reduction.axis_tape_hard z).no_program hε c
    RationalRelayChannel.primrec_toRaw.to_comp computable_netMax₁ fun W hW => ?_
  obtain ⟨L,hL,hn,hd⟩ := hc W hW
  exact ⟨L,hL,netMax₁_spec (covers_of_hausdorff hn hd)⟩

theorem first_capacity_no_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - C₁ (oneSided W) z| ≤ ε :=
  (first_capacity_uncomputable z).no_program hε c

theorem tilted_capacity_no_program (z : Bool) {K ε : ℝ} (hK : 1 < K) (hε : 0 < ε)
    (c : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - tilted (oneSided W) z K| ≤ ε :=
  (tilted_capacity_uncomputable z hK).no_program hε c

theorem hausdorff_no_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ L : Net,
      Encodable.encode L ∈ c.eval (Encodable.encode W.toRaw) ∧ (points L).Nonempty ∧
      Metric.hausdorffDist (Region (oneSided W) z) (points L) ≤ ε :=
  fun hc => hausdorff_no_tape_program z hε c (fun W _ => hc W)

#print axioms OneSidedHard.no_program
#print axioms TapeHard.no_program
#print axioms halting_gap
#print axioms first_capacity_uncomputable
#print axioms tilted_capacity_uncomputable
#print axioms capacity_region_uncomputable
#print axioms hausdorff_uncomputable
#print axioms first_capacity_no_tape_program
#print axioms tilted_capacity_no_tape_program
#print axioms hausdorff_no_tape_program
#print axioms first_capacity_no_program
#print axioms tilted_capacity_no_program
#print axioms hausdorff_no_program

end GFMAC2

namespace GFMAC3

theorem sum_capacity_uncomputable (z : Bool) : SumHard z :=
  sum_of_axis (GFMAC2.first_capacity_uncomputable z)

theorem sum_capacity_no_tape_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W, GFMAC2.FreshTape W → ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode (W.b, W.b, (gate W).table.toRaw)) ∧
      |q.toReal - sumCapacity (gate W) z| ≤ ε := by
  intro hc
  refine (GFMAC2.Clocked.reduction.axis_tape_hard z).no_program (ε := ε+2) (by positivity) c
    computable_gate Computable.id fun W hW => ?_
  obtain ⟨q,hq,he⟩ := hc W hW
  exact ⟨q,hq,axis_approx he⟩

/-- The program sees the two helper sizes and the flattened joint law.
It need not halt outside the image of the agreement construction. -/
theorem sum_capacity_no_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode (W.b, W.b, (gate W).table.toRaw)) ∧
      |q.toReal - sumCapacity (gate W) z| ≤ ε :=
  fun hc => sum_capacity_no_tape_program z hε c (fun W _ => hc W)

#print axioms sum_capacity_uncomputable
#print axioms sum_capacity_no_tape_program
#print axioms sum_capacity_no_program

end GFMAC3

end ExtraChannels
