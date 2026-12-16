module

public import PositiveMultiUser.Picard

/-!
# A bounded push/relabel algorithm for the Picard closure problem

Work directly on the listed vertices. The balance starts at the signed
weight. Transfer positive balance up the order, or cancel an earlier
transfer along a reverse residual edge. No forward capacity is needed.

Every closed set's balance equals its original weight plus the flow
entering it. At termination a missing height separates all positive
balances from all negative ones without cutting any residual edge.
This gives a maximizing closure, hence also the Picard minimum cut.

For `m` vertices, `m² (m² + 1)²` iterations suffice independently of the
weights. Each iteration searches the input list at most twice. The
integer implementation clears denominators once, before the search.
-/

@[expose] public section

namespace PositiveMultiUser.UpSetCutTest.Closure

open Finset Picard

variable {d : ℕ}

abbrev Edge (d : ℕ) := Term d × Term d

structure State (d : ℕ) where
  bal : Term d → ℤ
  height : Term d → ℕ
  flow : Edge d → ℤ

def initial (w : Term d → ℤ) : State d := ⟨w, fun _ => 0, fun _ => 0⟩

namespace State

variable (s : State d)

def residual (i k : Term d) : Prop := i < k ∨ (k < i ∧ 0 < s.flow (k, i))

instance (i k : Term d) : Decidable (s.residual i k) := by unfold residual; infer_instance

def amount (i k : Term d) : ℤ :=
  if i < k then s.bal i else min (s.bal i) (s.flow (k, i))

/-- Only the strictly increasing entries of the skew flow are read. -/
def send (i k : Term d) (z : ℤ) : State d where
  bal x := s.bal x - (if x = i then z else 0) + (if x = k then z else 0)
  height := s.height
  flow e := s.flow e + (if e = (i, k) then z else 0) - (if e = (k, i) then z else 0)

def lift (i : Term d) : State d :=
  {s with height := fun x => s.height x + if x = i then 1 else 0}

def value (V : Finset (Term d)) := ∑ i ∈ V, max 0 (s.bal i)

def uphill (V : Finset (Term d)) :=
  (pairs V).filter fun e => 0 < s.flow e ∧ s.height e.1 < s.height e.2

def credit (i : Term d) := if 0 < s.bal i then s.height i else 0

/-- Lexicographic digits: remaining height budget, uphill edges carrying
flow, sum of heights of all positive-balance vertices. -/
def potential (V : Finset (Term d)) : ℕ :=
  let M := V.card ^ 2
  ((M - ∑ i ∈ V, s.height i) * (M + 1) + (s.uphill V).card) * (M + 1) + ∑ i ∈ V, s.credit i

def Stable (V : Finset (Term d)) := ∀ i ∈ V, 0 < s.bal i → V.card ≤ s.height i

theorem missing_height (V : Finset (Term d)) :
    (range (V.card + 1) \ V.image s.height).Nonempty :=
  sdiff_nonempty_of_card_lt_card (by rw [card_range]; exact Nat.lt_succ_of_le card_image_le)

/-- Extract a source side using just the `m` labels and the `m+1` possible heights. -/
def sourceSide (V : Finset (Term d)) :=
  let r := (range (V.card + 1) \ V.image s.height).min' (s.missing_height V)
  V.filter fun i => r < s.height i

end State

def incoming (V A : Finset (Term d)) :=
  (pairs V).filter fun e => e.1 ∉ A ∧ e.2 ∈ A

structure Valid (w : Term d → ℤ) (V : Finset (Term d)) (s : State d) : Prop where
  cap : ∀ i ∈ V, s.height i ≤ V.card
  low : ∀ i ∈ V, s.bal i < 0 → s.height i = 0
  nonneg : ∀ e ∈ pairs V, 0 ≤ s.flow e
  labels : ∀ i ∈ V, ∀ k ∈ V, s.residual i k → s.height i ≤ s.height k + 1
  balance : ∀ A ⊆ V, Closed V A →
    ∑ i ∈ A, s.bal i = (∑ i ∈ A, w i) + ∑ e ∈ incoming V A, s.flow e

def fuel (m : ℕ) := m ^ 2 * (m ^ 2 + 1) ^ 2

theorem initial_valid (w : Term d → ℤ) (V : Finset (Term d)) : Valid w V (initial w) := by
  constructor <;> simp [initial]

theorem initial_potential (w : Term d → ℤ) (V : Finset (Term d)) :
    (initial w).potential V = fuel V.card := by
  have hz (i) : (initial w).credit i = 0 := by unfold State.credit; split <;> rfl
  simp only [State.potential, hz, sum_const_zero]
  simp [State.uphill, initial, fuel]
  ring

variable {w : Term d → ℤ} {V : Finset (Term d)} {s : State d} {i k : Term d} {z : ℤ}

theorem Valid.upper_bound (hs : Valid w V s) {A : Finset (Term d)} (ha : A ⊆ V)
    (hc : Closed V A) : ∑ i ∈ A, w i ≤ s.value V := by
  have hn : 0 ≤ ∑ e ∈ incoming V A, s.flow e :=
    sum_nonneg fun e he => hs.nonneg e (mem_filter.mp he).1
  calc
    _ ≤ ∑ i ∈ A, s.bal i := by rw [hs.balance A ha hc]; exact le_add_of_nonneg_right hn
    _ ≤ ∑ i ∈ A, max 0 (s.bal i) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ s.value V := sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => le_max_left _ _

theorem Valid.sourceSide (hs : Valid w V s) (done : s.Stable V) :
    s.sourceSide V ⊆ V ∧ Closed V (s.sourceSide V) ∧
      ∑ i ∈ s.sourceSide V, w i = s.value V := by
  let r := (range (V.card + 1) \ V.image s.height).min' (s.missing_height V)
  obtain ⟨hr, gap⟩ := mem_sdiff.mp (min'_mem _ (s.missing_height V))
  have hgap (i) (hi : i ∈ V) : s.height i ≠ r := fun h => gap (mem_image.mpr ⟨i, hi, h⟩)
  let A := V.filter fun i => r < s.height i
  have ha : A ⊆ V := filter_subset _ _
  have res (i) (hi : i ∈ A) (k) (hk : k ∈ V) (h : s.residual i k) : k ∈ A := by
    have h₁ := hs.labels i (ha hi) k hk h
    have h₂ := (mem_filter.mp hi).2
    have h₃ := hgap k hk
    exact mem_filter.mpr ⟨hk, by omega⟩
  have hc : Closed V A := by
    intro i hi k hk hik
    rcases hik.eq_or_lt with rfl | h
    · exact hi
    · exact res i hi k hk (.inl h)
  have hz : ∑ e ∈ incoming V A, s.flow e = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp he
    have hn := hs.nonneg e he
    obtain ⟨hp, hlt⟩ := mem_filter.mp he
    exact le_antisymm (not_lt.mp fun hf =>
      h₁ (res e.2 h₂ e.1 (mem_product.mp hp).1 (.inr ⟨hlt, hf⟩))) hn
  refine ⟨ha, hc, ?_⟩
  have h := hs.balance A ha hc
  rw [hz, add_zero] at h
  change ∑ i ∈ A, w i = _
  rw [← h, State.value]
  unfold A
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  have h₁ := hs.low i hi
  have h₂ := done i hi
  have h₃ := hgap i hi
  have h₄ := mem_range.mp hr
  split <;> omega

theorem Valid.witness (hs : Valid w V s) (done : s.Stable V) :
    ∃ A ⊆ V, Closed V A ∧ ∑ i ∈ A, w i = s.value V :=
  ⟨s.sourceSide V, hs.sourceSide done⟩

theorem Valid.lift (hs : Valid w V s) (hb : 0 < s.bal i)
    (ht : s.height i < V.card)
    (hn : ∀ k ∈ V, s.residual i k → s.height i ≤ s.height k) : Valid w V (s.lift i) := by
  refine ⟨?_, ?_, hs.nonneg, ?_, hs.balance⟩
  · intro x hx
    by_cases h : x = i
    · subst x; simpa [State.lift] using ht
    · simpa [State.lift, h] using hs.cap x hx
  · intro x hx hneg
    have h : x ≠ i := fun h => hb.not_gt (h ▸ (show s.bal x < 0 from hneg))
    simpa [State.lift, h] using hs.low x hx hneg
  · intro x hx y hy hr
    change s.residual x y at hr
    simp only [State.lift]
    by_cases h : x = i
    · subst x
      have := hn y hy hr
      rw [ite_eq_left rfl]
      omega
    · have := hs.labels x hx y hy hr
      rw [ite_eq_right h]
      omega

theorem mem_incoming {A : Finset (Term d)} (hc : Closed V A)
    (hi : i ∈ V) (hk : k ∈ V) (h : i < k ∨ k < i) :
    (i, k) ∈ incoming V A ↔ i ∉ A ∧ k ∈ A := by
  refine ⟨fun he => (mem_filter.mp he).2, fun he => mem_filter.mpr ⟨?_, he⟩⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hk⟩,
    h.resolve_right fun hki => he.1 (hc k he.2 i hi hki.le)⟩

theorem Valid.send (hs : Valid w V s) (hi : i ∈ V) (hk : k ∈ V) (hr : s.residual i k)
    (ht : s.height k < s.height i) (hz : 0 < z) (hb : z ≤ s.bal i)
    (hf : k < i → z ≤ s.flow (k, i)) : Valid w V (s.send i k z) := by
  refine ⟨hs.cap, ?_, ?_, ?_, ?_⟩
  · intro x hx hneg
    apply hs.low x hx
    simp only [State.send] at hneg
    by_cases h : x = i
    · subst x; omega
    · rw [ite_eq_right h] at hneg
      omega
  · intro e he
    have h := hs.nonneg e he
    simp only [State.send]
    by_cases hki : e = (k, i)
    · subst e
      have := hf (mem_filter.mp he).2
      omega
    · rw [ite_eq_right hki]
      omega
  · intro x hx y hy h
    rcases h with hfwd | ⟨hyx, hv⟩
    · exact hs.labels x hx y hy (.inl hfwd)
    by_cases h : (y, x) = (i, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ht.le.trans (Nat.le_succ _)
    · apply hs.labels x hx y hy
      refine .inr ⟨hyx, ?_⟩
      simp only [State.send, ite_eq_right h, add_zero] at hv
      omega
  · intro A ha hc
    have cmp : i < k ∨ k < i := hr.imp_right And.left
    simp only [State.send, sum_add_distrib, sum_sub_distrib, sum_ite_eq', hs.balance A ha hc,
      mem_incoming hc hi hk cmp, mem_incoming hc hk hi cmp.symm]
    by_cases h₁ : i ∈ A <;> by_cases h₂ : k ∈ A <;> simp [h₁, h₂] <;> ring

/-! ## Strict polynomial descent -/

private theorem lex_lt {a b c d M : ℕ} (h : a < c) (hb : b ≤ M) :
    a * (M + 1) + b < c * (M + 1) + d := by
  have hh : (a + 1) * (M + 1) ≤ c * (M + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at hh
  omega

theorem Valid.sum_height (hs : Valid w V s) : ∑ i ∈ V, s.height i ≤ V.card ^ 2 := by
  simpa [sq] using sum_le_card_nsmul V s.height V.card hs.cap

theorem Valid.sum_credit (hs : Valid w V s) : ∑ i ∈ V, s.credit i ≤ V.card ^ 2 := by
  refine le_trans (sum_le_sum ?_) hs.sum_height
  intro i _
  unfold State.credit
  split <;> simp

theorem uphill_le (s : State d) (V : Finset (Term d)) : (s.uphill V).card ≤ V.card ^ 2 := by
  rw [sq, ← card_product]
  exact (card_filter_le _ _).trans (card_filter_le _ _)

theorem lift_lt (hi : i ∈ V) (hs : Valid w V (s.lift i)) :
    (s.lift i).potential V < s.potential V := by
  have he : ∑ x ∈ V, (s.lift i).height x = (∑ x ∈ V, s.height x) + 1 := by
    simp [State.lift, sum_add_distrib, hi]
  have hh := hs.sum_height
  dsimp only [State.potential]
  exact lex_lt (lex_lt (by omega) (uphill_le _ _)) hs.sum_credit

theorem uphill_subset (ht : s.height k < s.height i) (hz : 0 < z) :
    (s.send i k z).uphill V ⊆ s.uphill V := by
  intro e he
  obtain ⟨he, hf, hlt⟩ := mem_filter.mp he
  change s.height e.1 < s.height e.2 at hlt
  have hne : e ≠ (i, k) := by rintro rfl; exact ht.asymm hlt
  refine mem_filter.mpr ⟨he, ?_, hlt⟩
  simp only [State.send, ite_eq_right hne, add_zero] at hf
  omega

theorem credit_lt (hi : i ∈ V) (hk : k ∈ V) (ht : s.height k < s.height i)
    (hb : 0 < s.bal i) : ∑ x ∈ V, (s.send i k (s.bal i)).credit x < ∑ x ∈ V, s.credit x := by
  let t := s.send i k (s.bal i)
  have hne : i ≠ k := by rintro rfl; omega
  have hke := mem_erase.mpr ⟨hne.symm, hk⟩
  have outside : ∑ x ∈ (V.erase i).erase k, t.credit x =
      ∑ x ∈ (V.erase i).erase k, s.credit x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxk, hxi⟩ := mem_erase.mp hx
    simp [t, State.credit, State.send, hxk, (mem_erase.mp hxi).1]
  have ti : t.credit i = 0 := by simp [t, State.credit, State.send, hne]
  have tk : t.credit k ≤ s.height k := by
    unfold State.credit
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have si : s.credit i = s.height i := by simp [State.credit, hb]
  change V.sum t.credit < V.sum s.credit
  rw [← add_sum_erase V t.credit hi, ← add_sum_erase V s.credit hi,
    ← add_sum_erase _ t.credit hke, ← add_sum_erase _ s.credit hke, outside, ti, si]
  omega

theorem send_lt (hi : i ∈ V) (hk : k ∈ V) (ht : s.height k < s.height i)
    (hz : 0 < z) (full : z = s.bal i ∨ (k < i ∧ z = s.flow (k, i)))
    (hs : Valid w V (s.send i k z)) : (s.send i k z).potential V < s.potential V := by
  have hsub := uphill_subset (V := V) ht hz
  dsimp only [State.potential]
  rcases full with rfl | ⟨hki, rfl⟩
  · exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (card_le_card hsub) _))
      (credit_lt hi hk ht hz)
  · have hmem : (k, i) ∈ s.uphill V := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk, hi⟩, hki⟩, hz, ht⟩
    have hnot : (k, i) ∉ (s.send i k (s.flow (k, i))).uphill V := by
      simp [State.uphill, State.send, hki.ne]
    have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨_, hmem, hnot⟩)
    exact lex_lt (Nat.add_lt_add_left hlt _) hs.sum_credit

/-! ## List-based solver -/

theorem amount_spec (hb : 0 < s.bal i) (hr : s.residual i k) :
    0 < s.amount i k ∧ s.amount i k ≤ s.bal i ∧
    (k < i → s.amount i k ≤ s.flow (k, i)) ∧
    (s.amount i k = s.bal i ∨ (k < i ∧ s.amount i k = s.flow (k, i))) := by
  rcases hr with h | ⟨h, hf⟩
  · simp [State.amount, h, h.asymm, hb]
  · rw [State.amount, ite_eq_right h.asymm]
    exact ⟨lt_min hb hf, min_le_left _ _, fun _ => min_le_right _ _,
      (min_choice _ _).imp_right fun he => ⟨h, he⟩⟩

/-- Count one probe for every vertex tested, stopping at the first match. -/
def scan (p : Term d → Bool) : List (Term d) → Option (Term d) × ℕ
  | [] => (none, 0)
  | i :: L =>
    if p i then (some i, 1) else
      let r := scan p L
      (r.1, r.2 + 1)

theorem scan_spec (p : Term d → Bool) (L : List (Term d)) :
    (scan p L).1 = L.find? p ∧ (scan p L).2 ≤ L.length := by
  induction L with
  | nil => simp [scan]
  | cons i L ih => cases h : p i <;> simp [scan, h, ih.1, ih.2]

def active (s : State d) (m : ℕ) (i : Term d) := decide (0 < s.bal i ∧ s.height i < m)

def downhill (s : State d) (i k : Term d) :=
  decide (s.residual i k ∧ s.height k < s.height i)

/-- The cost counts probes plus one transition (send, lift, or stop). -/
def advance (L : List (Term d)) (m : ℕ) (s : State d) : Option (State d) × ℕ :=
  let a := scan (active s m) L
  match a.1 with
  | none => (none, a.2 + 1)
  | some i =>
    let b := scan (downhill s i) L
    let cost := a.2 + b.2 + 1
    match b.1 with
    | none => (some (s.lift i), cost)
    | some k => (some (s.send i k (s.amount i k)), cost)

theorem advance_cost (L : List (Term d)) (m : ℕ) (s : State d) :
    (advance L m s).2 ≤ 2 * L.length + 1 := by
  have ha := (scan_spec (active s m) L).2
  dsimp only [advance]
  split
  · dsimp only; omega
  · rename_i i _
    have hb := (scan_spec (downhill s i) L).2
    split <;> dsimp only <;> omega

def run (L : List (Term d)) (m : ℕ) : ℕ → State d → ℕ → State d × ℕ
  | 0, s, c => (s, c)
  | n + 1, s, c =>
    let next := advance L m s
    match next.1 with
    | none => (s, c + next.2)
    | some t => run L m n t (c + next.2)

def Small (V : Finset (Term d)) (B : ℕ) (s : State d) : Prop :=
  (∀ x ∈ V, |s.bal x| ≤ 2 ^ B) ∧ ∀ e ∈ V ×ˢ V, |s.flow e| ≤ 2 ^ B

theorem Small.mono {B C : ℕ} (h : Small V B s) (hle : B ≤ C) : Small V C s :=
  ⟨fun x hx => (h.1 x hx).trans (pow_le_pow_right₀ (by norm_num) hle),
   fun e he => (h.2 e he).trans (pow_le_pow_right₀ (by norm_num) hle)⟩

theorem Small.send {B : ℕ} (h : Small V B s) (hi : i ∈ V) (hz : 0 < z) (hb : z ≤ s.bal i) :
    Small V (B + 1) (s.send i k z) := by
  have hd := (abs_le.mp (h.1 i hi)).2
  constructor
  · intro x hx
    have := abs_le.mp (h.1 x hx)
    rw [abs_le, pow_succ]
    simp only [State.send]
    split_ifs <;> omega
  · intro e he
    have := abs_le.mp (h.2 e he)
    rw [abs_le, pow_succ]
    simp only [State.send]
    split_ifs <;> omega

theorem progress {L : List (Term d)} (hL : L.toFinset = V) (hs : Valid w V s) :
    ((advance L V.card s).1 = none ∧ s.Stable V) ∨
    ∃ t, (advance L V.card s).1 = some t ∧ Valid w V t ∧ t.potential V < s.potential V ∧
      ∀ B, Small V B s → Small V (B + 1) t := by
  have mem (x) : x ∈ L ↔ x ∈ V := by rw [← hL, List.mem_toFinset]
  simp only [advance, (scan_spec _ _).1]
  cases ha : L.find? (active s V.card) with
  | none =>
    left
    refine ⟨rfl, fun i hi hb => not_lt.mp fun hh => ?_⟩
    exact List.find?_eq_none.mp ha i ((mem i).mpr hi) (decide_eq_true ⟨hb, hh⟩)
  | some i =>
    right
    dsimp only
    have hi := (mem i).mp (List.mem_of_find?_eq_some ha)
    have ha' := List.find?_some ha
    unfold active at ha'
    obtain ⟨hb, ht⟩ := of_decide_eq_true ha'
    cases hr : L.find? (downhill s i) with
    | none =>
      have hn (k) (hk : k ∈ V) (h : s.residual i k) : s.height i ≤ s.height k :=
        not_lt.mp fun hlt => List.find?_eq_none.mp hr k ((mem k).mpr hk)
          (decide_eq_true ⟨h, hlt⟩)
      have hv := hs.lift hb ht hn
      exact ⟨s.lift i, rfl, hv, lift_lt hi hv, fun _ h => h.mono (Nat.le_succ _)⟩
    | some k =>
      have hk := (mem k).mp (List.mem_of_find?_eq_some hr)
      have hr' := List.find?_some hr
      unfold downhill at hr'
      obtain ⟨hres, hlt⟩ := of_decide_eq_true hr'
      obtain ⟨hz, hb', hf, full⟩ := amount_spec hb hres
      have hv := hs.send hi hk hres hlt hz hb' hf
      exact ⟨_, rfl, hv, send_lt hi hk hlt hz full hv, fun _ h => h.send hi hz hb'⟩

/-- At every prefix, the cut and label invariants hold; each step costs
at most one additional integer bit. Fuel exhaustion cannot truncate a
nonterminal state when started with the stated potential. -/
theorem run_spec {L : List (Term d)} (hL : L.toFinset = V) (hs : Valid w V s) (r c : ℕ) :
    let t := run L V.card r s c
    Valid w V t.1 ∧ (∀ B, Small V B s → Small V (B + r) t.1) ∧
      (s.potential V ≤ r → t.1.Stable V) ∧ t.2 ≤ c + r * (2 * L.length + 1) := by
  induction r generalizing s c with
  | zero =>
    refine ⟨hs, fun _ h => h, fun hf => ?_, by simp [run]⟩
    rcases progress hL hs with ⟨_, h⟩ | ⟨_, _, _, h, _⟩
    · exact h
    · omega
  | succ n ih =>
    have hc := advance_cost L V.card s
    rw [run, Nat.succ_mul]
    dsimp only
    rcases progress hL hs with ⟨h, hstable⟩ | ⟨t, h, hv, hlt, hb⟩
    · rw [h]
      exact ⟨hs, fun _ hb => hb.mono (Nat.le_add_right _ _), fun _ => hstable, by dsimp; omega⟩
    · rw [h]
      obtain ⟨hvalid, hsize, hdone, hcost⟩ := ih hv (c + (advance L V.card s).2)
      refine ⟨hvalid, fun B hB => ?_, fun hle => hdone (by omega), hcost.trans (by omega)⟩
      rw [show B + (n + 1) = B + 1 + n by omega]
      exact hsize _ (hb _ hB)

theorem run_optimal (L : List (Term d)) (w : Term d → ℤ) :
    let V := L.toFinset
    let t := (run L V.card (fuel V.card) (initial w) 0).1
    IsGreatest {u | ∃ A ⊆ V, Closed V A ∧ ∑ i ∈ A, w i = u} (t.value V) := by
  let V := L.toFinset
  obtain ⟨hv, _, hs, _⟩ := run_spec (L := L) rfl (initial_valid w V) (fuel V.card) 0
  refine ⟨hv.witness (hs (initial_potential _ _).le), ?_⟩
  rintro _ ⟨A, ha, hc, rfl⟩
  exact hv.upper_bound ha hc

/-! ## Rational inputs -/

/-- Exact closure weight, measured search cost and minimizing source side
from one run. Neither all subsets nor all cuts are constructed. -/
def solveWithCut (xs : Input d) : (ℚ × ℕ) × Finset (Term d) :=
  let L := xs.map Prod.fst
  let V := L.toFinset
  let a := coeff xs
  let D := denom a V
  let t := run L V.card (fuel V.card) (initial (units a D)) 0
  (((t.1.value V : ℚ) / D, t.2), t.1.sourceSide V)

def solve (xs : Input d) := (solveWithCut xs).1

def minimumSide (xs : Input d) := (solveWithCut xs).2

def accepts (xs : Input d) := decide ((solve xs).1 = 0)

theorem solve_minCut (xs : Input d) :
    (solve xs).1 = positive (coeff xs) (vertices xs) -
      minCut (vertices xs) (network (coeff xs) (vertices xs)) := by
  let V := vertices xs
  let a := coeff xs
  let D := denom a V
  have opt := run_optimal (xs.map Prod.fst) (units a D)
  apply le_antisymm
  · obtain ⟨A, ha, hc, hw⟩ := opt.1
    have hm := (minCut_spec V (network a V)).2 ⟨A, ha, rfl⟩
    rw [closed_cost a V ha hc, ← weight_units a V ha] at hm
    refine le_trans ?_ (le_sub_comm.mp hm)
    rw [hw]
    exact le_rfl
  · obtain ⟨A, ha, hm⟩ := (minCut_spec V (network a V)).1
    have hc := minimum_closed a V ha hm
    change positive a V - minCut V (network a V) ≤ _
    rw [← hm, closed_cost a V ha hc, sub_sub_cancel, ← weight_units a V ha]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (opt.2 ⟨A, ha, hc, rfl⟩)) (by positivity)

theorem solve_eq (xs : Input d) : (solve xs).1 = maxLoss (coeff xs) := by
  rw [solve_minCut, maxLoss_eq _ _ (support xs)]

theorem minimumSide_spec (xs : Input d) :
    let V := vertices xs
    let a := coeff xs
    let A := minimumSide xs
    A ⊆ V ∧ Closed V A ∧ weight a A = (solve xs).1 ∧
      cut (network a V) A = minCut V (network a V) := by
  intro V a A
  let w := units a (denom a V)
  obtain ⟨hv, _, hd, _⟩ :=
    run_spec (L := xs.map Prod.fst) rfl (initial_valid w V) (fuel V.card) 0
  obtain ⟨ha, hc, hw⟩ := hv.sourceSide (hd (initial_potential _ _).le)
  have he : weight a A = (solve xs).1 := by
    refine (weight_units a V ha).symm.trans ?_
    rw [hw]
    rfl
  refine ⟨ha, hc, he, ?_⟩
  rw [closed_cost a V (A := A) ha hc, he, solve_minCut, sub_sub_cancel]

theorem accepts_iff (xs : Input d) : accepts xs = true ↔ Test (coeff xs) := by
  rw [accepts, decide_eq_true_eq, solve_eq, test_iff_maxLoss_zero]

theorem input_bound {xs : Input d} {B : ℕ}
    (hb : ∀ e ∈ xs, e.2.num.natAbs.size ≤ B ∧ e.2.den.size ≤ B) :
    ∀ i ∈ vertices xs, (coeff xs i).num.natAbs ≤ 2 ^ B ∧ (coeff xs i).den ≤ 2 ^ B := by
  intro i hi
  unfold coeff
  cases h : xs.lookup i with
  | none =>
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact absurd heq.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h e he))
  | some b =>
    obtain ⟨L, R, he, _⟩ := List.lookup_eq_some_iff.mp h
    have hmem : (i, b) ∈ xs := by simp [he]
    exact ⟨(Nat.size_le.mp (hb _ hmem).1).le, (Nat.size_le.mp (hb _ hmem).2).le⟩

theorem initial_small {a : Coeff d} {B : ℕ}
    (hb : ∀ i ∈ V, (a i).num.natAbs ≤ 2 ^ B ∧ (a i).den ≤ 2 ^ B) :
    Small V (B * (V.card + 1)) (initial (units a (denom a V))) := by
  refine ⟨fun i hi => ?_, fun _ _ => by simp [initial]⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast units_le a V hb i hi

private theorem bit_count {z : ℤ} {B : ℕ} (h : |z| ≤ 2 ^ B) :
    z.natAbs.size ≤ B + 1 := by
  rw [← Int.natCast_natAbs] at h
  apply bits_of_le_pow
  exact_mod_cast h

theorem Small.value {B : ℕ} (h : Small V B s) :
    (s.value V).natAbs.size ≤ V.card + B + 1 := by
  apply bit_count
  rw [State.value, abs_of_nonneg (sum_nonneg fun _ _ => le_max_left _ _), pow_add]
  calc
    _ ≤ ∑ _i ∈ V, (2 : ℤ) ^ B := sum_le_sum fun i hi =>
      max_le (by positivity) ((le_abs_self _).trans (h.1 i hi))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.lt_two_pow_self (n := V.card)).le) (by positivity)

/-- With `m` listed terms of `B` bits each, there are at most `fuel m`
transitions, and at most `(2m+1) fuel m` probes plus transitions. At
*every prefix*, labels, balances, flows and the output numerator have
polynomial bit length. The input and output use a common denominator. -/
theorem polynomial_bounds (xs : Input d) (B : ℕ)
    (hb : ∀ e ∈ xs, e.2.num.natAbs.size ≤ B ∧ e.2.den.size ≤ B) :
    let m := xs.length
    let V := vertices xs
    let D := denom (coeff xs) V
    let K := B * (m + 1) + fuel m
    fuel V.card ≤ fuel m ∧ (solve xs).2 ≤ fuel m * (2 * m + 1) ∧
      D.size ≤ B * m + 1 ∧
      ∀ r ≤ fuel V.card,
        let t := (run (xs.map Prod.fst) V.card r (initial (units (coeff xs) D)) 0).1
        (∀ i ∈ V, t.height i ≤ m ∧ (t.bal i).natAbs.size ≤ K + 1) ∧
        (∀ e ∈ V ×ˢ V, (t.flow e).natAbs.size ≤ K + 1) ∧
        (t.value V).natAbs.size ≤ m + K + 1 := by
  let V := vertices xs
  let w := units (coeff xs) (denom (coeff xs) V)
  have hv : V.card ≤ xs.length := by simpa [V, vertices] using List.toFinset_card_le (xs.map Prod.fst)
  have hf : fuel V.card ≤ fuel xs.length := by unfold fuel; gcongr
  have hB := input_bound hb
  have hd := denom_le (coeff xs) V fun i hi => (hB i hi).2
  have runs := run_spec (L := xs.map Prod.fst) rfl (initial_valid w V)
  refine ⟨hf, ?_, (bits_of_le_pow hd).trans (by gcongr), fun r hr => ?_⟩
  · have hc := (runs (fuel V.card) 0).2.2.2
    rw [zero_add, List.length_map] at hc
    exact hc.trans (Nat.mul_le_mul_right _ hf)
  · obtain ⟨hvalid, hsize, _, _⟩ := runs r 0
    have small := (hsize _ (initial_small hB)).mono
      (Nat.add_le_add (Nat.mul_le_mul_left B (Nat.succ_le_succ hv)) (hr.trans hf))
    exact ⟨fun i hi => ⟨(hvalid.cap i hi).trans hv, bit_count (small.1 i hi)⟩,
      fun e he => bit_count (small.2 e he),
      small.value.trans (Nat.add_le_add_right (Nat.add_le_add_right hv _) _)⟩

#print axioms State.missing_height
#print axioms initial_valid
#print axioms initial_potential
#print axioms Valid.upper_bound
#print axioms Valid.sourceSide
#print axioms Valid.witness
#print axioms Valid.lift
#print axioms mem_incoming
#print axioms Valid.send
#print axioms lex_lt
#print axioms Valid.sum_height
#print axioms Valid.sum_credit
#print axioms uphill_le
#print axioms lift_lt
#print axioms uphill_subset
#print axioms credit_lt
#print axioms send_lt
#print axioms amount_spec
#print axioms scan_spec
#print axioms advance_cost
#print axioms Small.mono
#print axioms Small.send
#print axioms progress
#print axioms run_spec
#print axioms run_optimal
#print axioms solve_minCut
#print axioms solve_eq
#print axioms minimumSide_spec
#print axioms accepts_iff
#print axioms input_bound
#print axioms initial_small
#print axioms bit_count
#print axioms Small.value
#print axioms polynomial_bounds

end PositiveMultiUser.UpSetCutTest.Closure
