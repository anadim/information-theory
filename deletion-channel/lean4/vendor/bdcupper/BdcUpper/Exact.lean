import BdcUpper.Certificate
import BDCFormal.LogArithmetic

/-! An untrusted optimizer supplies rationals and logarithm brackets.
All decidable predicates below involve only natural numbers and rationals.
No floating-point results, external checker return values, or native decision
axioms are required. Logarithms and potentials are in **nats**. -/

namespace BdcUpper
open BDCFormal

structure Entry where
  prob : ℚ
  exponent : ℕ
  low : ℚ
  high : ℚ

def Entry.good (e : Entry) : Prop :=
  0 < e.prob ∧ |e.low| ≤ 1 ∧ |e.high| ≤ 1 ∧
  expUpper e.low 20 ≤ e.prob * 2^e.exponent ∧ e.prob * 2^e.exponent ≤ expLower e.high 20

instance (e : Entry) : Decidable e.good := by unfold Entry.good; infer_instance

def Entry.lo (e : Entry) : ℚ := e.low - e.exponent * logTwoUpper
def Entry.hi (e : Entry) : ℚ := e.high - e.exponent * logTwoLower

theorem Entry.sound (e : Entry) (h : e.good) :
    (e.lo:ℝ) ≤ Real.log e.prob ∧ Real.log e.prob ≤ (e.hi:ℝ) := by
  obtain ⟨hp,hl,hu,ha,hb⟩ := h
  have hr : (0:ℝ) < e.prob := by exact_mod_cast hp
  have hL : |(e.low:ℝ)| ≤ 1 := by exact_mod_cast hl
  have hU : |(e.high:ℝ)| ≤ 1 := by exact_mod_cast hu
  have hm := log_enclosure_of_exp (e.prob * 2^e.exponent) e.low e.high 20
    (mul_pos hp (by positivity)) (by decide) hL hU ha hb
  push_cast at hm
  rw [Real.log_mul hr.ne' (pow_pos (by norm_num : (0:ℝ)<2) _).ne', Real.log_pow] at hm
  have he : (0:ℝ) ≤ e.exponent := Nat.cast_nonneg _
  have a := mul_le_mul_of_nonneg_left log_two_enclosure.1 he
  have b := mul_le_mul_of_nonneg_left log_two_enclosure.2 he
  unfold Entry.lo Entry.hi; push_cast
  constructor <;> linarith [hm.1, hm.2]

abbrev Pair := Bool → Entry

def Pair.good (f : Pair) : Prop := (∀ b, (f b).good) ∧ (f false).prob+(f true).prob ≤ 1

instance (f : Pair) : Decidable (Pair.good f) := by unfold Pair.good; infer_instance

noncomputable def Pair.code (f : Pair) (h : Pair.good f) : BinaryCode where
  prob b := (f b).prob
  pos b := by exact_mod_cast (h.1 b).1
  kraft := by exact_mod_cast h.2

theorem Pair.cost_le (f : Pair) (h : Pair.good f) (b : Bool) :
    (Pair.code f h).cost b ≤ ((-(f b).lo:ℚ):ℝ) := by
  push_cast
  exact neg_le_neg ((f b).sound (h.1 b)).1

structure Data (I : Type*) where
  obs : Observer I
  d : Entry
  s : Entry
  alpha : ℚ
  k : Bool → Pair
  q : I → Pair
  r : Bool → Bool → I → Pair
  v : Bool → I → ℚ
  theta : ℚ
  radius : ℚ

def Data.good {I : Type*} (D : Data I) : Prop :=
  D.d.good ∧ D.s.good ∧ D.d.prob+D.s.prob=1 ∧ 0≤D.alpha ∧ D.alpha≤1 ∧
  (∀ a, Pair.good (D.k a)) ∧ (∀ z, Pair.good (D.q z)) ∧
  (∀ a c z, Pair.good (D.r a c z)) ∧ (∀ a z, |D.v a z| ≤ D.radius)

instance {I : Type*} [Fintype I] (D : Data I) : Decidable D.good := by
  unfold Data.good; infer_instance

structure Checked {I : Type*} (D : Data I) : Prop where
  hd : D.d.good
  hs : D.s.good
  add : D.d.prob + D.s.prob = 1
  a0 : 0 ≤ D.alpha
  a1 : D.alpha ≤ 1
  k : ∀ a, Pair.good (D.k a)
  q : ∀ z, Pair.good (D.q z)
  r : ∀ a c z, Pair.good (D.r a c z)
  v : ∀ a z, |D.v a z| ≤ D.radius

theorem Data.checked {I : Type*} (D : Data I) (h : D.good) : Checked D := by
  rcases h with ⟨a,b,c,d,e,f,g,i,j⟩
  exact ⟨a,b,c,d,e,f,g,i,j⟩

noncomputable def Data.anchor {I : Type*} (D : Data I) (h : Checked D) : Anchor where
  d := D.d.prob
  pos := by exact_mod_cast h.hd.1
  lt_one := by exact_mod_cast (show D.d.prob < 1 by linarith [h.add,h.hs.1])

theorem Data.s_eq {I : Type*} (D : Data I) (h : Checked D) :
    (D.anchor h).s = (D.s.prob:ℝ) := by
  change 1-(D.d.prob:ℝ) = (D.s.prob:ℝ)
  exact_mod_cast (show 1-D.d.prob=D.s.prob by linarith [h.add])

noncomputable def Data.tables {I : Type*} (D : Data I) (h : Checked D) : Tables I where
  obs := D.obs
  k a := Pair.code _ (h.k a)
  q z := Pair.code _ (h.q z)
  r a c z := Pair.code _ (h.r a c z)
  v a z := D.v a z
  alpha := D.alpha
  alpha0 := by exact_mod_cast h.a0
  alpha1 := by exact_mod_cast h.a1

def Data.applyQ {I : Type*} (D : Data I) (a : Bool) (f : I → ℚ) (z : I) :=
  D.d.prob*f z + D.s.prob*f (D.obs.put a z)

def Data.localQ {I : Type*} (D : Data I) (a c : Bool) (z : I) :=
  D.d.prob * (D.d.hi - (D.r a c z false).lo) +
  D.s.prob * (D.s.hi - (D.r a c (D.obs.put a z) true).lo - (D.q z a).lo)

def Data.rowQ {I : Type*} (D : Data I) (a c : Bool) (z : I) :=
  D.alpha * (-(D.k a c).lo) + (1-D.alpha) * D.applyQ c (D.localQ a c) z +
  D.applyQ c (D.v c) z - D.applyQ c (D.applyQ a (D.v a)) z

theorem Data.applyQ_eq {I : Type*} (D : Data I) (h : Checked D) (a : Bool)
    (f : I → ℚ) (z : I) :
    operator (D.anchor h) D.obs a (fun i => (f i:ℝ)) z = (D.applyQ a f z:ℝ) := by
  simp only [operator, D.s_eq, Data.applyQ, Rat.cast_add, Rat.cast_mul]; rfl

theorem Data.localQ_le {I : Type*} (D : Data I) (h : Checked D) (a c : Bool) (z : I) :
    localCost (D.anchor h) D.obs (D.tables h).q ((D.tables h).r a c) a z ≤
      (D.localQ a c z:ℝ) := by
  have e₀ := D.d.sound h.hd
  have e₁ := D.s.sound h.hs
  have l₀ := Pair.cost_le _ (h.r a c z) false
  have l₁ := Pair.cost_le _ (h.r a c (D.obs.put a z)) true
  have lq := Pair.cost_le _ (h.q z) a
  push_cast at l₀ l₁ lq
  unfold localCost Data.localQ
  rw [D.s_eq]; push_cast
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (D.anchor h).pos.le
    change Real.log (D.d.prob:ℝ) + (Pair.code _ (h.r a c z)).cost false ≤ _
    linarith [e₀.2]
  · apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ D.s.prob by exact_mod_cast h.hs.1.le)
    change Real.log (D.s.prob:ℝ) + (Pair.code _ (h.r a c (D.obs.put a z))).cost true +
      (Pair.code _ (h.q z)).cost a ≤ _
    linarith [e₁.2]

theorem Data.row_sound {I : Type*} (D : Data I) (h : Checked D) (a c : Bool) (z : I) :
    (D.tables h).row (D.anchor h) a c z ≤ (D.rowQ a c z:ℝ) := by
  have hl (i : I) := D.localQ_le h a c i
  have hc : operator (D.anchor h) D.obs c
      (localCost (D.anchor h) D.obs (D.tables h).q ((D.tables h).r a c) a) z ≤
      (D.applyQ c (D.localQ a c) z:ℝ) := by
    rw [← D.applyQ_eq h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl z) (D.anchor h).pos.le)
      (mul_le_mul_of_nonneg_left (hl _) (D.anchor h).spos.le)
  unfold Tables.row Data.rowQ
  push_cast
  change (D.alpha:ℝ)* (Pair.code _ (h.k a)).cost c + (1-(D.alpha:ℝ))*_ +
    operator (D.anchor h) D.obs c (fun i => (D.v c i:ℝ)) z -
    operator (D.anchor h) D.obs c (operator (D.anchor h) D.obs a (fun i => (D.v a i:ℝ))) z ≤ _
  have inner : operator (D.anchor h) D.obs a (fun i => (D.v a i:ℝ)) =
      fun i => (D.applyQ a (D.v a) i : ℝ) := funext (D.applyQ_eq h a (D.v a))
  rw [inner]
  simp only [D.applyQ_eq h]
  apply sub_le_sub_right
  apply add_le_add _ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using Pair.cost_le _ (h.k a) c)
    (D.tables h).alpha0) (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (D.tables h).alpha1))

def Data.accept {I : Type*} (D : Data I) : Prop :=
  D.good ∧ ∀ a c z, D.rowQ a c z ≤ D.theta

instance {I : Type*} [Fintype I] (D : Data I) : Decidable D.accept := by
  unfold Data.accept; infer_instance

def Data.tile {N : ℕ} [NeZero N] (D : Data (Fin N)) (k b : ℕ) : Prop :=
  ∀ j : Fin k, ∀ a c, D.rowQ a c (Fin.ofNat N (b*k+j.val)) ≤ D.theta

instance {N : ℕ} [NeZero N] (D : Data (Fin N)) (k b : ℕ) : Decidable (D.tile k b) := by
  unfold Data.tile; infer_instance

theorem Data.of_tiles {N : ℕ} [NeZero N] (D : Data (Fin N)) {k g : ℕ} (hk : 0 < k)
    (cover : N ≤ g*k) (good : D.good) (blocks : ∀ b : Fin g, D.tile k b.val) : D.accept := by
  refine ⟨good,fun a c z => ?_⟩
  let b : Fin g := ⟨z.val/k, (Nat.div_lt_iff_lt_mul hk).mpr (z.isLt.trans_le cover)⟩
  let j : Fin k := ⟨z.val%k, Nat.mod_lt _ hk⟩
  have he : b.val*k+j.val = z.val := by
    simpa [b,j,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div z.val k
  have hz : Fin.ofNat N (b.val*k+j.val) = z := by
    apply Fin.ext; simp [Fin.ofNat,he,Nat.mod_eq_of_lt z.isLt]
  simpa only [hz] using blocks b j a c

theorem tile_cons {P : ℕ → Prop} {o n : ℕ} (head : P o)
    (tail : ∀ i : Fin n, P (o+1+i.val)) : ∀ i : Fin (n+1), P (o+i.val) := by
  refine Fin.cases (by simpa using head) (fun i => ?_)
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail i

/-- Big-endian survivor word, matching the K1 solver. `m` is the number of
history bits, so the complete survivor atom has `m+1` bits. -/
def packed (m : ℕ) : Observer (Fin (2^(m+1))) where
  pad := 0
  put a z := Fin.ofNat _ ((if a then 2^m else 0) + z.val / 2)
  pad_zero := by simp [Fin.ofNat]

theorem Data.fold {I : Type*} (D : Data I) (flip : I → I)
    (hp : ∀ a z, D.obs.put (!a) (flip z) = flip (D.obs.put a z))
    (hk : ∀ a c, D.k (!a) (!c) = D.k a c)
    (hq : ∀ a z, D.q (flip z) (!a) = D.q z a)
    (hr : ∀ a c z, D.r (!a) (!c) (flip z) = D.r a c z)
    (hv : ∀ a z, D.v (!a) (flip z) = D.v a z)
    (half : ∀ c z, D.rowQ false c z ≤ D.theta) :
    ∀ a c z, D.rowQ a c z ≤ D.theta := by
  have eqv (a c z) : D.rowQ (!a) (!c) (flip z) = D.rowQ a c z := by
    simp only [Data.rowQ, Data.localQ, Data.applyQ, hp, hk, hq, hr, hv]
  intro a c z
  cases a with
  | false => exact half c z
  | true => rw [← eqv true c z]; exact half (!c) (flip z)

end BdcUpper
