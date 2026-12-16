module

public import IndexCoding.StorageDuality

/-!
# Parallel and time-shared two-unicast panels

The two message alphabets are kept separate, including when two unequal
schemes are paired to get equal rates. The panel is a single bit budget:
its packing into equal-width lanes is done only after time sharing.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoUnicast.Padded

open IndexCoding
open scoped Classical

variable {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
  {a b t l c d n h v s j p : ℕ}

structure Alphabet (n : ℕ) where
  carrier : Type
  [fin : Fintype carrier]
  card : Fintype.card carrier = 2 ^ n

attribute [instance] Alphabet.fin

instance : CoeSort (Alphabet n) Type := ⟨Alphabet.carrier⟩

namespace Alphabet

abbrev bits (n : ℕ) : Alphabet n := ⟨Bits n, card_bits n⟩

abbrev bit : Alphabet 1 := ⟨Fin 2, by simp⟩

def prod (A : Alphabet a) (B : Alphabet b) : Alphabet (a + b) :=
  ⟨A × B, by rw [Fintype.card_prod, A.card, B.card, pow_add]⟩

def rows (A : Alphabet a) (V : Type) [Fintype V] (hv : Fintype.card V = v) :
    Alphabet (a * v) :=
  ⟨V → A, by rw [Fintype.card_fun, A.card, hv, pow_mul]⟩

def power (A : Alphabet a) (v : ℕ) := A.rows (Fin v) (Fintype.card_fin v)

def equiv (A : Alphabet a) (B : Alphabet b) (hab : a = b) : A ≃ B :=
  Fintype.equivOfCardEq (by rw [A.card, B.card, hab])

end Alphabet

/-- `R i j` means mixer `i` has the side input `X j`. Each equality
implication is the factorization through exactly the indicated local data. -/
structure Plan (R : V → V → Prop) (a b t l : ℕ) where
  A : Alphabet a
  B : Alphabet b
  E : Alphabet t
  F : Alphabet l
  X : A → V → E
  Y : B → V → E
  U : A → F
  W : A → B → V → E
  P : A → B → V → E
  Q : A → B → V → E
  panel : ∀ x x', (∀ i, X x i = X x' i) → U x = U x'
  mix : ∀ x y x' y' i, U x = U x' → Y y i = Y y' i →
    (∀ k, R i k → X x k = X x' k) → W x y i = W x' y' i
  left : ∀ x y x' y' i, W x y i = W x' y' i → Y y i = Y y' i → P x y i = P x' y' i
  right : ∀ x y x' y' i, W x y i = W x' y' i → X x i = X x' i → Q x y i = Q x' y' i
  sinkA : ∀ x y x' y', (∀ i, P x y i = P x' y' i) → x = x'
  sinkB : ∀ x y x' y', (∀ i, Q x y i = Q x' y' i) → y = y'

def disjoint : (V → V → Prop) → (W → W → Prop) → V ⊕ W → V ⊕ W → Prop
  | R, _, .inl i, .inl k => R i k
  | _, S, .inr i, .inr k => S i k
  | _, _, _, _ => False

def knows (I : IndexInstance v) (i k : Fin v) := k ∈ I.side i

namespace Plan

def indexed (I : IndexInstance v) (D : IndexCode I t l) (ok : ∀ x, D.Success x) :
    Plan (knows I) (t * v) (t * v) t l where
  A := (Alphabet.bits t).power v
  B := (Alphabet.bits t).power v
  E := .bits t
  F := .bits l
  X x := x
  Y y := y
  U := D.enc
  W x y i := x i + y i
  P x _ := x
  Q _ y := y
  panel _ _ he := congrArg D.enc (funext he)
  mix x y x' y' i hu hy hx := by
    have hi : x i = x' i := (ok x i).symm.trans
      ((congrArg₂ (D.dec i) hu (funext fun k => hx k k.property)).trans (ok x' i))
    exact congrArg₂ (· + ·) hi hy
  left _ _ _ _ _ hw hy := add_right_cancel (hw.trans (congrArg (_ + ·) hy.symm))
  right _ _ _ _ _ hw hx := add_left_cancel (hw.trans (congrArg (· + _) hx.symm))
  sinkA _ _ _ _ he := funext he
  sinkB _ _ _ _ he := funext he

def idle (R : V → V → Prop) [Fintype V] (hv : Fintype.card V = v) :
    Plan R (1 * v) (1 * v) 1 (1 * v) where
  A := Alphabet.bit.rows V hv
  B := Alphabet.bit.rows V hv
  E := .bit
  F := Alphabet.bit.rows V hv
  X x := x
  Y y := y
  U x := x
  W x y i := x i + y i
  P x _ := x
  Q _ y := y
  panel _ _ he := funext he
  mix _ _ _ _ i hu hy _ := congrArg₂ (· + ·) (congrFun hu i) hy
  left _ _ _ _ _ hw hy := add_right_cancel (hw.trans (congrArg (_ + ·) hy.symm))
  right _ _ _ _ _ hw hx := add_left_cancel (hw.trans (congrArg (· + _) hx.symm))
  sinkA _ _ _ _ he := funext he
  sinkB _ _ _ _ he := funext he

/-- Run two different plans on disjoint parts of each edge word. -/
def stack (C : Plan R a b t l) (D : Plan R c d n h) :
    Plan R (a + c) (b + d) (t + n) (l + h) where
  A := C.A.prod D.A
  B := C.B.prod D.B
  E := C.E.prod D.E
  F := C.F.prod D.F
  X x i := (C.X x.1 i, D.X x.2 i)
  Y y i := (C.Y y.1 i, D.Y y.2 i)
  U x := (C.U x.1, D.U x.2)
  W x y i := (C.W x.1 y.1 i, D.W x.2 y.2 i)
  P x y i := (C.P x.1 y.1 i, D.P x.2 y.2 i)
  Q x y i := (C.Q x.1 y.1 i, D.Q x.2 y.2 i)
  panel _ _ he := Prod.ext (C.panel _ _ fun i => (Prod.mk.inj (he i)).1)
    (D.panel _ _ fun i => (Prod.mk.inj (he i)).2)
  mix _ _ _ _ i hu hy hx := Prod.ext
    (C.mix _ _ _ _ i (Prod.mk.inj hu).1 (Prod.mk.inj hy).1 fun k hk => (Prod.mk.inj (hx k hk)).1)
    (D.mix _ _ _ _ i (Prod.mk.inj hu).2 (Prod.mk.inj hy).2 fun k hk => (Prod.mk.inj (hx k hk)).2)
  left _ _ _ _ i hw hy := Prod.ext
    (C.left _ _ _ _ i (Prod.mk.inj hw).1 (Prod.mk.inj hy).1)
    (D.left _ _ _ _ i (Prod.mk.inj hw).2 (Prod.mk.inj hy).2)
  right _ _ _ _ i hw hx := Prod.ext
    (C.right _ _ _ _ i (Prod.mk.inj hw).1 (Prod.mk.inj hx).1)
    (D.right _ _ _ _ i (Prod.mk.inj hw).2 (Prod.mk.inj hx).2)
  sinkA _ _ _ _ he := Prod.ext (C.sinkA _ _ _ _ fun i => (Prod.mk.inj (he i)).1)
    (D.sinkA _ _ _ _ fun i => (Prod.mk.inj (he i)).2)
  sinkB _ _ _ _ he := Prod.ext (C.sinkB _ _ _ _ fun i => (Prod.mk.inj (he i)).1)
    (D.sinkB _ _ _ _ fun i => (Prod.mk.inj (he i)).2)

def times (C : Plan R a b t l) (r : ℕ) : Plan R (a * r) (b * r) (t * r) (l * r) where
  A := C.A.power r
  B := C.B.power r
  E := C.E.power r
  F := C.F.power r
  X x i u := C.X (x u) i
  Y y i u := C.Y (y u) i
  U x u := C.U (x u)
  W x y i u := C.W (x u) (y u) i
  P x y i u := C.P (x u) (y u) i
  Q x y i u := C.Q (x u) (y u) i
  panel _ _ he := funext fun u => C.panel _ _ fun i => congrFun (he i) u
  mix _ _ _ _ i hu hy hx := funext fun u =>
    C.mix _ _ _ _ i (congrFun hu u) (congrFun hy u) fun k hk => congrFun (hx k hk) u
  left _ _ _ _ i hw hy := funext fun u => C.left _ _ _ _ i (congrFun hw u) (congrFun hy u)
  right _ _ _ _ i hw hx := funext fun u => C.right _ _ _ _ i (congrFun hw u) (congrFun hx u)
  sinkA _ _ _ _ he := funext fun u => C.sinkA _ _ _ _ fun i => congrFun (he i) u
  sinkB _ _ _ _ he := funext fun u => C.sinkB _ _ _ _ fun i => congrFun (he i) u

def copies (C : Plan R a b t l) (r : ℕ) :
    Plan (fun i k : Fin r × V => i.1 = k.1 ∧ R i.2 k.2) (a * r) (b * r) t (l * r) where
  A := C.A.power r
  B := C.B.power r
  E := C.E
  F := C.F.power r
  X x i := C.X (x i.1) i.2
  Y y i := C.Y (y i.1) i.2
  U x u := C.U (x u)
  W x y i := C.W (x i.1) (y i.1) i.2
  P x y i := C.P (x i.1) (y i.1) i.2
  Q x y i := C.Q (x i.1) (y i.1) i.2
  panel _ _ he := funext fun u => C.panel _ _ fun i => he (u, i)
  mix _ _ _ _ i hu hy hx := C.mix _ _ _ _ i.2 (congrFun hu i.1) hy
    fun k hk => hx (i.1, k) ⟨rfl, hk⟩
  left _ _ _ _ i := C.left _ _ _ _ i.2
  right _ _ _ _ i := C.right _ _ _ _ i.2
  sinkA _ _ _ _ he := funext fun u => C.sinkA _ _ _ _ fun i => he (u, i)
  sinkB _ _ _ _ he := funext fun u => C.sinkB _ _ _ _ fun i => he (u, i)

/-- Independent tracks share a panel budget, but have no cross side information. -/
def join (C : Plan R a b t l) (D : Plan S c d n h) (ht : n = t) :
    Plan (disjoint R S) (a + c) (b + d) t (l + h) :=
  let e := D.E.equiv C.E ht
  { A := C.A.prod D.A
    B := C.B.prod D.B
    E := C.E
    F := C.F.prod D.F
    X x := Sum.elim (C.X x.1) (e ∘ D.X x.2)
    Y y := Sum.elim (C.Y y.1) (e ∘ D.Y y.2)
    U x := (C.U x.1, D.U x.2)
    W x y := Sum.elim (C.W x.1 y.1) (e ∘ D.W x.2 y.2)
    P x y := Sum.elim (C.P x.1 y.1) (e ∘ D.P x.2 y.2)
    Q x y := Sum.elim (C.Q x.1 y.1) (e ∘ D.Q x.2 y.2)
    panel _ _ he := Prod.ext (C.panel _ _ fun i => he (.inl i))
      (D.panel _ _ fun i => e.injective (he (.inr i)))
    mix := by
      rintro x y x' y' (i | i) hu hy hx
      · exact C.mix _ _ _ _ i (Prod.mk.inj hu).1 hy fun k hk => hx (.inl k) hk
      · exact congrArg e (D.mix _ _ _ _ i (Prod.mk.inj hu).2 (e.injective hy)
          fun k hk => e.injective (hx (.inr k) hk))
    left := by
      rintro x y x' y' (i | i) hw hy
      · exact C.left _ _ _ _ i hw hy
      · exact congrArg e (D.left _ _ _ _ i (e.injective hw) (e.injective hy))
    right := by
      rintro x y x' y' (i | i) hw hx
      · exact C.right _ _ _ _ i hw hx
      · exact congrArg e (D.right _ _ _ _ i (e.injective hw) (e.injective hx))
    sinkA _ _ _ _ he := Prod.ext (C.sinkA _ _ _ _ fun i => he (.inl i))
      (D.sinkA _ _ _ _ fun i => e.injective (he (.inr i)))
    sinkB _ _ _ _ he := Prod.ext (C.sinkB _ _ _ _ fun i => he (.inl i))
      (D.sinkB _ _ _ _ fun i => e.injective (he (.inr i))) }

end Plan

/-- One active period of `p` planes saves `4j` panel bits at a cost of `j`
bits per session. An acyclic side graph makes the converse additive. -/
structure Family (s p j : ℕ) where
  V : Type
  [fin : Fintype V]
  card : Fintype.card V = s
  rel : V → V → Prop
  rank : V → ℕ
  earlier : ∀ i k, rel i k → rank k < rank i
  m : ℕ
  u : ℕ
  active : Plan rel m m p u
  messages : m + j = s * p
  savings : u + 4 * j = s * p

attribute [instance] Family.fin

namespace Family

variable (F : Family s p j) (I : IndexInstance v)

def label (v : ℕ) : Fin v ⊕ F.V ≃ Fin (v + s) :=
  Fintype.equivOfCardEq (by simp [F.card])

/-- Disjoint union with the actual padding side lists, not a new channel model. -/
def index : IndexInstance (v + s) where
  side i := Finset.univ.filter fun k =>
    disjoint (knows I) F.rel ((F.label v).symm i) ((F.label v).symm k)
  no_self i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases (F.label v).symm i with
    | inl i => exact I.no_self i
    | inr i => exact fun h => (lt_irrefl _) (F.earlier i i h)

theorem side (i k : Fin v ⊕ F.V) :
    F.label v k ∈ (F.index I).side (F.label v i) ↔ disjoint (knows I) F.rel i k := by
  simp [index]

theorem storage (t : ℕ) : storageMax (F.index I) t = storageMax I t := by
  let e := F.label v
  let old (x : Tuples (v + s) t) (i : Fin v) := x (e (.inl i))
  apply le_antisymm
  · obtain ⟨A, hA, ha⟩ := exists_storageMax (F.index I) t
    have hs : StorageSet I (A.image old) := by
      intro x hx' y hy' i he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      apply hA x hx y hy (e (.inl i))
      intro z hz
      obtain ⟨k | k, rfl⟩ := e.surjective z
      · exact he k ((F.side I _ _).mp hz)
      · exact False.elim ((F.side I _ _).mp hz)
    have inj : Set.InjOn old A := by
      intro x hx y hy he
      funext z
      obtain ⟨i | i, rfl⟩ := e.surjective z
      · exact congrFun he i
      induction i using (measure F.rank).wf.induction with
      | h i ih =>
        apply hA x hx y hy (e (.inr i))
        intro z hz
        obtain ⟨k | k, rfl⟩ := e.surjective z
        · exact False.elim ((F.side I _ _).mp hz)
        · exact ih k (F.earlier i k ((F.side I _ _).mp hz))
    rw [← ha, ← Finset.card_image_iff.mpr inj]
    exact hs.card_le
  · obtain ⟨A, hA, ha⟩ := exists_storageMax I t
    let lift (x : Tuples v t) (i : Fin (v + s)) := Sum.elim x (fun _ => 0) (e.symm i)
    have lhs (x : Tuples v t) (i : Fin v) : lift x (e (.inl i)) = x i := by simp [lift]
    have hinj : Function.Injective lift := by
      intro x y he
      funext i
      rw [← lhs x i, ← lhs y i, he]
    rw [← ha, ← Finset.card_image_of_injective A hinj]
    apply StorageSet.card_le
    intro x hx' y hy' z he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨i | i, rfl⟩ := e.surjective z
    · rw [lhs, lhs]
      exact hA x hx y hy i fun k hk =>
        (lhs x k).symm.trans ((he _ ((F.side I (.inl i) (.inl k)).mpr hk)).trans (lhs y k))
    · simp [lift]

theorem beta : BroadcastRate (F.index I) = BroadcastRate I + s := by
  have hγ : AsymptoticStorageRate (F.index I) = AsymptoticStorageRate I := by
    simp only [AsymptoticStorageRate, F.storage I]
  rw [broadcastRate_eq_sub_storageRate, broadcastRate_eq_sub_storageRate, hγ, Nat.cast_add]
  ring

private theorem nearIndex {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (t l : ℕ) (D : IndexCode I t l), 0 < t ∧ N ≤ t ∧ l ≤ v * t ∧
      (l : ℝ) / t ≤ BroadcastRate I + ε ∧ ∀ x, D.Success x := by
  have hr := (broadcastAchievable_iff I true (BroadcastRate I)).mpr
    (broadcastRate_eq_sub_storageRate I).symm.le
  obtain ⟨t, l, ht, hN, hb, D, hD⟩ := hr ε hε N
  rcases le_total l (v * t) with h | h
  · exact ⟨t, l, D, ht, hN, h, hb, hD⟩
  let e := (Alphabet.bits (v * t)).equiv ((Alphabet.bits t).power v) (mul_comm v t)
  let B : IndexCode I t (v * t) := ⟨e.symm, fun i w _ => e w i⟩
  exact ⟨t, v * t, B, ht, hN, le_rfl,
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans hb,
    fun x i => congrFun (e.apply_symm_apply x) i⟩

theorem nearExcess (b : ℕ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (t l : ℕ) (D : IndexCode I t l), 0 < t ∧ N ≤ t ∧ l ≤ v * t ∧
      ((l - b * t : ℕ) : ℝ) ≤ (max 0 (BroadcastRate I - b) + ε) * t ∧ ∀ x, D.Success x := by
  obtain ⟨t, l, D, ht, hN, hl, hb, hD⟩ := nearIndex I hε N
  refine ⟨t, l, D, ht, hN, hl, ?_, hD⟩
  rcases le_total (b * t) l with h | h
  · rw [Nat.cast_sub h, Nat.cast_mul]
    rw [div_le_iff₀ (by positivity)] at hb
    linarith only [hb, mul_le_mul_of_nonneg_right (le_max_right 0 (BroadcastRate I - b))
      (Nat.cast_nonneg (α := ℝ) t)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    positivity

/-- Repeat the original block `r` times, and fill all the planes not used
by the active padding with raw data. The two losses need not coincide. -/
theorem assemble (b r : ℕ) (D : IndexCode I t l) (hD : ∀ x, D.Success x)
    {x y : ℕ} (C : Plan F.rel a c n h) (hn : n ≤ t * r)
    (budget : h + (l - b * t) * r ≤ s * n) (ha : a + x = s * n) (hc : c + y = s * n) :
    ∃ A B u : ℕ, Nonempty (Plan (disjoint (knows I) F.rel) A B (t * r) u) ∧
      u ≤ (b + s) * (t * r) ∧ A + x = (v + s) * (t * r) ∧ B + y = (v + s) * (t * r) := by
  let w := t * r - n
  have hw : n + w = t * r := Nat.add_sub_of_le hn
  let pad := C.stack ((Plan.idle F.rel F.card).times w)
  let old := (Plan.indexed I D hD).times r
  have fill : s * n + s * w = s * (t * r) := by rw [← mul_add, hw]
  refine ⟨_, _, _, ⟨old.join pad (by simpa only [one_mul] using hw)⟩, ?_, ?_, ?_⟩
  · have hl : l ≤ b * t + (l - b * t) := Nat.sub_le_iff_le_add'.mp le_rfl
    rw [one_mul]
    nlinarith only [fill, budget, Nat.mul_le_mul_right r hl]
  · rw [one_mul]
    nlinarith only [fill, ha]
  · rw [one_mul]
    nlinarith only [fill, hc]

/-- Repeat the old block `4j` times. Use exactly `l - bt` active periods
(truncated subtraction), filling all other planes with raw forwarding. -/
theorem timeShare (b : ℕ) (hspace : p * (v - b) ≤ 4 * j)
    (D : IndexCode I t l) (hD : ∀ x, D.Success x) (hl : l ≤ v * t) :
    ∃ m u : ℕ, Nonempty (Plan (disjoint (knows I) F.rel) m m (t * (4 * j)) u) ∧
      u ≤ (b + s) * (t * (4 * j)) ∧ m + j * (l - b * t) = (v + s) * (t * (4 * j)) := by
  let q := l - b * t
  have hq : q ≤ (v - b) * t := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_right hl _
  have hpq : p * q ≤ t * (4 * j) := by
    exact (Nat.mul_le_mul_left p hq).trans (by
      rw [← Nat.mul_assoc, mul_comm t]
      exact Nat.mul_le_mul_right _ hspace)
  have hu : F.u * q + q * (4 * j) ≤ s * (p * q) := by
    rw [mul_comm q, ← add_mul, F.savings, mul_assoc]
  have hm : F.m * q + j * q = s * (p * q) := by rw [← add_mul, F.messages, mul_assoc]
  obtain ⟨A, B, u, C, hbudget, hA, hB⟩ :=
    F.assemble I b (4 * j) D hD (F.active.times q) hpq hu hm hm
  obtain rfl := Nat.add_right_cancel (hA.trans hB.symm)
  exact ⟨_, u, C, hbudget, hA⟩

theorem near (b : ℕ) (hj : 0 < j) (hspace : p * (v - b) ≤ 4 * j)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m n u : ℕ, Nonempty (Plan (disjoint (knows I) F.rel) m m n u) ∧
      u ≤ (b + s) * n ∧ 0 < n ∧ N ≤ n ∧
      (↑(v + s) : ℝ) - max 0 (BroadcastRate I - b) / 4 - ε ≤ (m : ℝ) / n := by
  obtain ⟨t, l, D, ht, hN, hl, hq, hD⟩ := nearExcess I b hε N
  obtain ⟨m, u, C, hu, hm⟩ := F.timeShare I b hspace D hD hl
  refine ⟨m, t * (4 * j), u, C, hu, by positivity,
    hN.trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) hm
  rw [le_div_iff₀ (by positivity)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc ⊢
  nlinarith only [hc, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) j),
    show 0 ≤ ε * t * j by positivity]

end Family

/-! ## The sparse five-position component of §3.1 -/

namespace Five

def side (i k : Fin 5) : Prop :=
  (i = 2 ∧ k = 1) ∨ (i = 3 ∧ k = 0) ∨ (i = 4 ∧ k = 2)

def X (x : Bits 4) : Bits 5 := ![x 0, x 1 + x 2, x 3, x 0 + x 2, x 3]
def Y (y : Bits 4) : Bits 5 := ![y 0, 0, y 1, y 2, y 3]
def Z (x : Bits 4) : Bits 5 := ![0, x 1, x 2, x 0, x 3]
def Q (x y : Bits 4) : Bits 5 := ![y 0, -x 2, x 2 + y 1, -x 2 + y 2, y 3]

def active : Plan side 4 4 1 1 where
  A := .bits 4
  B := .bits 4
  E := .bit
  F := .bit
  X := X
  Y := Y
  U x := x 1
  W x y i := Z x i + Y y i
  P x _ := Z x
  Q := Q
  panel x x' he := by
    have hu (a : Bits 4) : X a 1 + X a 0 - X a 3 = a 1 := by
      change a 1 + a 2 + a 0 - (a 0 + a 2) = a 1
      abel
    rw [← hu x, ← hu x', he 1, he 0, he 3]
  mix x y x' y' i hu hy hx := by
    refine congrArg₂ (· + ·) ?_ hy
    fin_cases i
    · rfl
    · exact hu
    · have he : x 1 + x 2 = x' 1 + x' 2 := hx 1 (Or.inl ⟨rfl, rfl⟩)
      rw [hu] at he
      exact add_left_cancel he
    · exact hx 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hx 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  left _ _ _ _ _ hw hy := add_right_cancel (hw.trans (congrArg (_ + ·) hy.symm))
  right x y x' y' i hw hx := by
    have h (a b : Bits 4) : Z a i + Y b i =
        Q a b i + (if i = 0 ∨ i = 2 then 0 else X a i) := by
      fin_cases i <;> simp [Z, Y, Q, X] <;> abel
    rw [h, h, hx] at hw
    exact add_right_cancel hw
  sinkA x y x' y' he := by
    funext i
    fin_cases i
    · exact he 3
    · exact he 1
    · exact he 2
    · exact he 4
  sinkB x y x' y' he := by
    have hn : -x 2 = -x' 2 := he 1
    have hr := neg_injective hn
    funext i
    fin_cases i
    · exact he 0
    · have ht : x 2 + y 1 = x' 2 + y' 1 := he 2
      rw [hr] at ht
      exact add_left_cancel ht
    · have ht : -x 2 + y 2 = -x' 2 + y' 2 := he 3
      rw [hn] at ht
      exact add_left_cancel ht
    · exact he 4

end Five

/-- `j` disjoint copies, with side lists `∅, ∅, {1}, {0}, {2}` (zero-based). -/
def five (j : ℕ) : Family (5 * j) 1 j where
  V := Fin j × Fin 5
  card := by simp [mul_comm]
  rel i k := i.1 = k.1 ∧ Five.side i.2 k.2
  rank i := i.2.val
  earlier := by
    rintro i k ⟨_, h⟩
    rcases h with ⟨hi, hk⟩ | ⟨hi, hk⟩ | ⟨hi, hk⟩ <;> rw [hi, hk] <;> decide
  m := 4 * j
  u := 1 * j
  active := Five.active.copies j
  messages := by omega
  savings := by omega

/-! ## The ordered guard and `j` pairs of §3.2 -/

namespace Guard

abbrev Pos (j : ℕ) := Option (Fin j × Bool)

def rank : Pos j → ℕ
  | none => 0
  | some (i, false) => 2 * i.val + 1
  | some (i, true) => 2 * i.val + 2

def side (i k : Pos j) := rank k < rank i

abbrev small (j : ℕ) : Alphabet (1 + j) :=
  ⟨Fin 2 × Bits j, by simp [pow_add]⟩

abbrev large (j : ℕ) : Alphabet (1 + 2 * j) :=
  ⟨Pos j → Fin 2, by simp [Pos, mul_comm, add_comm]⟩

def repeatX (x : Fin 2 × Bits j) : Pos j → Fin 2
  | none => x.1
  | some (i, _) => x.2 i

def reveal (x : Fin 2 × Bits j) : Pos j → Fin 2
  | none => x.1
  | some (_, false) => 0
  | some (i, true) => x.2 i

/-- Charge all pairs to A: the right first word repeats the left one. -/
def chargeA (j : ℕ) : Plan (@side j) (1 + j) (1 + 2 * j) 1 1 where
  A := small j
  B := large j
  E := .bit
  F := .bit
  X := repeatX
  Y y := y
  U x := x.1
  W x y i := reveal x i + y i
  P x _ := reveal x
  Q _ y := y
  panel _ _ he := he none
  mix x y x' y' i hu hy hx := by
    refine congrArg₂ (· + ·) ?_ hy
    rcases i with _ | ⟨k, _ | _⟩
    · exact hu
    · rfl
    · exact hx (some (k, false)) (by simp [side, rank])
  left _ _ _ _ _ hw hy := add_right_cancel (hw.trans (congrArg (_ + ·) hy.symm))
  right x y x' y' i hw hx := by
    have he : reveal x i = reveal x' i := by
      rcases i with _ | ⟨k, _ | _⟩
      · exact hx
      · rfl
      · exact hx
    rw [he] at hw
    exact add_left_cancel hw
  sinkA _ _ _ _ he := Prod.ext (he none) (funext fun k => he (some (k, true)))
  sinkB _ _ _ _ he := funext he

def pair (x : Pos j → Fin 2) (i : Fin j) :=
  x (some (i, false)) + x (some (i, true))

def suffix (x : Pos j → Fin 2) (i : Fin j) := ∑ k ∈ Finset.Ici i, pair x k
def guard (x : Pos j → Fin 2) := x none + ∑ k, pair x k

def expose (x : Pos j → Fin 2) : Pos j → Fin 2
  | none => guard x
  | some (i, false) => suffix x i
  | some (i, true) => x (some (i, false))

def readB (x : Pos j → Fin 2) (y : Fin 2 × Bits j) : Pos j → Fin 2
  | none => (∑ k, pair x k) + y.1
  | some (i, false) => suffix x i
  | some (i, true) => pair x i + y.2 i

theorem suffix_local {x x' : Pos j → Fin 2} {i : Fin j}
    (hu : guard x = guard x') (hx : ∀ k, side (some (i, false)) k → x k = x' k) :
    suffix x i = suffix x' i := by
  have h0 := hx none (by simp [side, rank])
  unfold guard at hu
  rw [h0] at hu
  have pref : ∑ k ∈ Finset.Iio i, pair x k = ∑ k ∈ Finset.Iio i, pair x' k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki := Finset.mem_Iio.mp hk
    exact congrArg₂ (· + ·) (hx (some (k, false)) (by simp [side, rank]; omega))
      (hx (some (k, true)) (by simp [side, rank]; omega))
  have split (z : Pos j → Fin 2) : (∑ k ∈ Finset.Iio i, pair z k) + suffix z i = ∑ k, pair z k := by
    have hd : Disjoint (Finset.Iio i) (Finset.Ici i) := Finset.disjoint_left.mpr
      fun _ hl hr => (not_lt_of_ge (Finset.mem_Ici.mp hr)) (Finset.mem_Iio.mp hl)
    have hc : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by ext k; simp [lt_or_ge]
    rw [suffix, ← Finset.sum_union hd, hc]
  have hh := add_left_cancel hu
  rw [← split, ← split, pref] at hh
  exact add_left_cancel hh

theorem pair_eq {x x' : Pos j → Fin 2} (he : ∀ i, suffix x i = suffix x' i)
    (i : Fin j) : pair x i = pair x' i := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have h := he i
    have ht : ∑ k ∈ Finset.Ioi i, pair x k = ∑ k ∈ Finset.Ioi i, pair x' k :=
      Finset.sum_congr rfl fun k hk => ih k (Finset.mem_Ioi.mp hk)
    rw [suffix, suffix, ← Finset.add_sum_Ioi_eq_sum_Ici,
      ← Finset.add_sum_Ioi_eq_sum_Ici, ht] at h
    exact add_right_cancel h

/-- Charge all pairs to B: each left word of B is zero. Only the guard
parity is broadcast. Both sinks recover all pair sums from the suffixes. -/
def chargeB (j : ℕ) : Plan (@side j) (1 + 2 * j) (1 + j) 1 1 where
  A := large j
  B := small j
  E := .bit
  F := .bit
  X x := x
  Y := reveal
  U := guard
  W x y i := expose x i + reveal y i
  P x _ := expose x
  Q := readB
  panel _ _ he := congrArg guard (funext he)
  mix x y x' y' i hu hy hx := by
    refine congrArg₂ (· + ·) ?_ hy
    rcases i with _ | ⟨k, _ | _⟩
    · exact hu
    · exact suffix_local hu hx
    · exact hx (some (k, false)) (by simp [side, rank])
  left _ _ _ _ _ hw hy := add_right_cancel (hw.trans (congrArg (_ + ·) hy.symm))
  right x y x' y' i hw hx := by
    rcases i with _ | ⟨k, _ | _⟩
    · simp only [expose, guard, reveal, add_assoc, hx] at hw
      exact add_left_cancel hw
    · simpa [readB, expose, reveal] using hw
    · simp only [expose, reveal] at hw
      simp only [readB, pair, add_right_comm _ (x' (some (k, true))), hw, hx]
  sinkA x y x' y' he := by
    have hp := pair_eq (x := x) (x' := x') fun k => he (some (k, false))
    funext i
    rcases i with _ | ⟨k, _ | _⟩
    · have hg : guard x = guard x' := he none
      simp only [guard, hp] at hg
      exact add_right_cancel hg
    · exact he (some (k, true))
    · have hl : x (some (k, false)) = x' (some (k, false)) := he (some (k, true))
      have hr := hp k
      rw [pair, pair, hl] at hr
      exact add_left_cancel hr
  sinkB x y x' y' he := by
    have hp := pair_eq (x := x) (x' := x') fun k => he (some (k, false))
    refine Prod.ext ?_ (funext fun k => ?_)
    · have hg := he none
      simp only [readB, hp] at hg
      exact add_left_cancel hg
    · have hr := he (some (k, true))
      simp only [readB, hp] at hr
      exact add_left_cancel hr

end Guard

def ordered (j : ℕ) : Family (1 + 2 * j) 2 j where
  V := Guard.Pos j
  card := by simp [Guard.Pos, mul_comm, add_comm]
  rel := Guard.side
  rank := Guard.rank
  earlier _ _ h := h
  m := (1 + j) + (1 + 2 * j)
  u := 2
  active := by
    have C := (Guard.chargeA j).stack (Guard.chargeB j)
    rw [add_comm (1 + 2 * j) (1 + j)] at C
    exact C
  messages := by omega
  savings := by omega

/-- `x` planes charged to A and `y` to B. Repeating the old block `2j`
times clears the denominator without having to round up the panel load. -/
theorem ordered_split (I : IndexInstance v) (b j : ℕ) (hspace : v - b ≤ 2 * j)
    (D : IndexCode I t l) (hD : ∀ x, D.Success x) (hl : l ≤ v * t)
    (x y : ℕ) (hxy : x + y = l - b * t) :
    let F := ordered j
    let s := 1 + 2 * j
    let n := t * (2 * j)
    ∃ A B u : ℕ, Nonempty (Plan (disjoint (knows I) F.rel) A B n u) ∧
      u ≤ (b + s) * n ∧ A + j * x = (v + s) * n ∧ B + j * y = (v + s) * n := by
  have hw : 1 * x + 1 * y ≤ t * (2 * j) := by
    rw [one_mul, one_mul, hxy, mul_comm t]
    exact (Nat.sub_le_sub_right hl (b * t)).trans
      (by rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right _ hspace)
  let C := ((Guard.chargeA j).times x).stack ((Guard.chargeB j).times y)
  apply (ordered j).assemble I b (2 * j) D hD C hw
  · rw [← hxy]
    exact le_of_eq (by ring)
  · ring
  · ring

#print axioms Plan.indexed
#print axioms Plan.idle
#print axioms Plan.stack
#print axioms Plan.times
#print axioms Plan.copies
#print axioms Plan.join
#print axioms Family.side
#print axioms Family.storage
#print axioms Family.beta
#print axioms Family.nearIndex
#print axioms Family.nearExcess
#print axioms Family.assemble
#print axioms Family.timeShare
#print axioms Family.near
#print axioms Five.active
#print axioms five
#print axioms Guard.chargeA
#print axioms Guard.suffix_local
#print axioms Guard.pair_eq
#print axioms Guard.chargeB
#print axioms ordered
#print axioms ordered_split

end NetworkCoding.TwoUnicast.Padded
