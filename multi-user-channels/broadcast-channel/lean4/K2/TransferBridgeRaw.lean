module

public import K2.Defs
public import K2.BoolAndTransfer.Booleanization

@[expose] public section

open scoped BigOperators
open Finset

namespace K2.TransferBridge

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1536

/-! ## Section 1: Primitive-Recursive Arithmetic & List Combinators -/

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

lemma primrec_list_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} {fd : α → β}
    (hl : Primrec fl) (hi : Primrec fi) (hd : Primrec fd) :
    Primrec (fun a => (fl a).getD (fi a) (fd a)) := by
  have h := Primrec.list_casesOn (Primrec.list_drop.comp hi hl) hd
    (Primrec.fst.comp Primrec.snd).to₂
  exact h.of_eq fun a => by
    cases hdrop : (fl a).drop (fi a) with
    | nil =>
      have hge : (fl a).length ≤ fi a := List.drop_eq_nil_iff.mp hdrop
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    | cons x xs =>
      have hlt : fi a < (fl a).length := by
        by_contra h
        push Not at h
        rw [List.drop_eq_nil_of_le h] at hdrop
        cases hdrop
      have hx : (fl a)[fi a]'hlt = x := by
        have h1 : ((fl a).drop (fi a))[0]'(by rw [hdrop]; simp) = x := by simp [hdrop]
        simpa [List.getElem_drop] using h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hx]

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec (fun a => (fl a).all (fp a)) := by
  have hstep : Primrec₂ (fun (a : α) (p : Bool × β) => p.1 && fp a p.2) :=
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldl hl (Primrec.const true) hstep).of_eq fun a => by
    have hfold : ∀ (l : List β) (b : Bool),
        l.foldl (fun acc x => acc && fp a x) b = (b && l.all (fp a)) := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons x xs ih =>
        intro b
        simp [List.foldl_cons, ih, Bool.and_assoc]
    simpa using hfold (fl a) true

lemma primrec_list_memBool {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (x : α) (l : List α) => l.foldl (fun acc y => acc || decide (x = y)) false) := by
  have hstep : Primrec₂ (fun (xl : α × List α) (p : Bool × α) => p.1 || decide (xl.1 = p.2)) :=
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (primrec_decide (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const false) hstep).to₂

def memBool {α : Type*} [DecidableEq α] (x : α) (l : List α) : Bool :=
  l.foldl (fun acc y => acc || decide (x = y)) false

lemma memBool_eq_true_iff {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    memBool x l = true ↔ x ∈ l := by
  unfold memBool
  have h : ∀ (l : List α) (b : Bool),
      l.foldl (fun acc y => acc || decide (x = y)) b = true ↔ b = true ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons y ys ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      tauto
  simpa using h l false

def dedupList (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => if memBool x acc then acc else x :: acc) []

lemma primrec_dedupList : Primrec dedupList := by
  unfold dedupList
  have hcond : PrimrecPred (fun p : List ℕ × List ℕ × ℕ => memBool p.2.2 p.2.1 = true) :=
    Primrec.eq.comp
      (primrec_list_memBool.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.const true)
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : List ℕ × ℕ) =>
      if memBool p.2 p.1 then p.1 else p.2 :: p.1) := by
    refine Primrec₂.of_eq (Primrec.ite hcond (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))).to₂ fun _ p => ?_
    by_cases h : memBool p.2 p.1 = true <;> simp [h]
  exact Primrec.list_foldl Primrec.id (Primrec.const []) hstep

lemma dedupList_nodup_and_mem (l : List ℕ) :
    (dedupList l).Nodup ∧ ∀ x, x ∈ dedupList l ↔ x ∈ l := by
  unfold dedupList
  suffices ∀ (xs acc : List ℕ), acc.Nodup →
      let r := xs.foldl (fun a x => if memBool x a then a else x :: a) acc
      r.Nodup ∧ ∀ y, y ∈ r ↔ y ∈ acc ∨ y ∈ xs by
    simpa using this l [] List.nodup_nil
  intro xs
  induction xs with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun y => by simp⟩
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hm : memBool x acc = true
    · rw [ite_eq_left hm]
      have hxacc : x ∈ acc := (memBool_eq_true_iff x acc).mp hm
      obtain ⟨hnd, hmem⟩ := ih acc hacc
      exact ⟨hnd, fun y => by
        rw [hmem, List.mem_cons]
        constructor
        · rintro (hy | hy)
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)
        · rintro (hy | rfl | hy)
          · exact Or.inl hy
          · exact Or.inl hxacc
          · exact Or.inr hy⟩
    · rw [ite_eq_right hm]
      have hxnot : x ∉ acc := by
        intro hmem; exact hm ((memBool_eq_true_iff x acc).mpr hmem)
      obtain ⟨hnd, hmem⟩ := ih (x :: acc) (List.nodup_cons.mpr ⟨hxnot, hacc⟩)
      exact ⟨hnd, fun y => by
        rw [hmem, List.mem_cons, List.mem_cons]
        tauto⟩

/-- Primitive-recursive count of elements in `0, ..., n` satisfying predicate `p`. -/
lemma primrec_count_range {α : Type*} [Primcodable α]
    {fn : α → ℕ} {fp : α → ℕ → Bool}
    (hn : Primrec fn) (hp : Primrec₂ fp) :
    Primrec (fun a => (List.range (fn a)).foldl (fun acc i => if fp a i then acc + 1 else acc) 0) := by
  have hcond : PrimrecPred (fun p : α × ℕ × ℕ => fp p.1 p.2.2 = true) :=
    Primrec.eq.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => if fp a p.2 then p.1 + 1 else p.1) := by
    refine Primrec₂.of_eq (Primrec.ite hcond
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)).to₂ fun a p => ?_
    by_cases h : fp a p.2 = true <;> simp [h]
  exact Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const 0) hstep

lemma foldl_count_eq_card (n : ℕ) (p : ℕ → Bool) :
    (List.range n).foldl (fun acc i => if p i then acc + 1 else acc) 0 =
      ((Finset.range n).filter (fun i => p i = true)).card := by
  have h : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a i => if p i then a + 1 else a) acc = acc + (l.filter p).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      cases p x
      · simp [ih]
      · simp [ih]; omega
  rw [h (List.range n) 0, zero_add]
  have hnd : ((List.range n).filter p).Nodup := (List.nodup_range).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [List.mem_range, Finset.mem_filter, Finset.mem_range]

lemma nat_log2_eq_count (n : ℕ) :
    Nat.log 2 n =
      ((List.range (n + 1)).foldl (fun acc e => if decide (2 ^ e ≤ n) then acc + 1 else acc) 0) - 1 := by
  rw [foldl_count_eq_card]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hset :
        (Finset.range (n + 1)).filter (fun e => decide (2 ^ e ≤ n) = true) =
          Finset.range (Nat.log 2 n + 1) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hle⟩
        have hlt : e < Nat.log 2 n + 1 := by
          by_contra hge
          push Not at hge
          have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hge
          have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
          omega
        exact hlt
      · intro he
        have hle_log : e ≤ Nat.log 2 n := Nat.lt_succ_iff.mp he
        have hpow : 2 ^ e ≤ n :=
          (Nat.pow_le_pow_right (by norm_num) hle_log).trans (Nat.pow_log_le_self 2 hn.ne')
        have he_le_n : e < n + 1 := by
          have : e < 2 ^ e := Nat.lt_two_pow_self
          omega
        exact ⟨he_le_n, hpow⟩
    rw [hset, Finset.card_range]
    omega

lemma nat_clog2_eq_count (n : ℕ) :
    Nat.clog 2 n =
      (List.range (n + 1)).foldl (fun acc e => if decide (2 ^ e < n) then acc + 1 else acc) 0 := by
  rw [foldl_count_eq_card]
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  · push Not at hn
    have hset :
        (Finset.range (n + 1)).filter (fun e => decide (2 ^ e < n) = true) =
          Finset.range (Nat.clog 2 n) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hlt⟩
        by_contra hge
        push Not at hge
        have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
        have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hge
        omega
      · intro he
        have hlt : 2 ^ e < n := by
          by_contra hge
          push Not at hge
          have hcl : Nat.clog 2 n ≤ e := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
          omega
        have he_lt : e < n + 1 := by
          have : e < 2 ^ e := Nat.lt_two_pow_self
          omega
        exact ⟨he_lt, hlt⟩
    rw [hset, Finset.card_range]

lemma primrec_nat_log2 : Primrec (Nat.log 2) := by
  have hp : Primrec₂ (fun n e : ℕ => decide (2 ^ e ≤ n)) :=
    (primrec_decide (Primrec.nat_le.comp
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).to₂
  have hc := primrec_count_range (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) hp
  exact (Primrec.nat_sub.comp hc (Primrec.const 1)).of_eq fun n => (nat_log2_eq_count n).symm

lemma primrec_nat_clog2 : Primrec (Nat.clog 2) := by
  have hp : Primrec₂ (fun n e : ℕ => decide (2 ^ e < n)) :=
    (primrec_decide (Primrec.nat_lt.comp
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).to₂
  exact (primrec_count_range (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) hp).of_eq
    fun n => (nat_clog2_eq_count n).symm

/-! ## Section 2: Nonnegative Padded Payload Width & Benchmark (`ℕ` Arithmetic) -/

/-- Padded first payload width `b₁ ≥ b₁₀` ensuring the integer benchmark `benchNat ≥ k ≥ 0`. -/
def padWidth (b₁₀ b₂ k N D : ℕ) : ℕ :=
  if D ≤ N then
    b₁₀ + (k - (b₁₀ + b₂ + Nat.log 2 (N / D)))
  else
    b₁₀ + ((k + Nat.clog 2 ((D + N - 1) / N)) - (b₁₀ + b₂))

/-- Nonnegative integer benchmark `R_nat ≥ k` corresponding to padded width `padWidth`. -/
def benchNat (b₁₀ b₂ k N D : ℕ) : ℕ :=
  if D ≤ N then
    padWidth b₁₀ b₂ k N D + b₂ + Nat.log 2 (N / D)
  else
    (padWidth b₁₀ b₂ k N D + b₂) - Nat.clog 2 ((D + N - 1) / N)

lemma le_padWidth (b₁₀ b₂ k N D : ℕ) : b₁₀ ≤ padWidth b₁₀ b₂ k N D := by
  unfold padWidth
  split_ifs <;> omega

lemma le_benchNat (b₁₀ b₂ k N D : ℕ) : k ≤ benchNat b₁₀ b₂ k N D := by
  unfold benchNat padWidth
  split_ifs <;> omega

lemma benchNat_cast_eq (b₁₀ b₂ k N D : ℕ) :
    (benchNat b₁₀ b₂ k N D : ℝ) =
      ((padWidth b₁₀ b₂ k N D + b₂ : ℕ) : ℝ) +
        ((if D ≤ N then (Nat.log 2 (N / D) : ℤ)
          else -((Nat.clog 2 ((D + N - 1) / N) : ℤ))) : ℝ) := by
  unfold benchNat padWidth
  split_ifs with hDN
  · push_cast; ring
  · have hge : Nat.clog 2 ((D + N - 1) / N) ≤
        b₁₀ + (k + Nat.clog 2 ((D + N - 1) / N) - (b₁₀ + b₂)) + b₂ := by omega
    rw [Nat.cast_sub hge]
    push_cast
    ring

lemma primrec_padWidth :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => padWidth t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  have hb1 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.1) := Primrec.fst
  have hb2 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hD : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond : PrimrecPred (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.2 ≤ t.2.2.2.1) :=
    Primrec.nat_le.comp hD hN
  have hlog : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => Nat.log 2 (t.2.2.2.1 / t.2.2.2.2)) :=
    primrec_nat_log2.comp (Primrec.nat_div.comp hN hD)
  have hclog : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
      Nat.clog 2 ((t.2.2.2.2 + t.2.2.2.1 - 1) / t.2.2.2.1)) :=
    primrec_nat_clog2.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp hD hN) (Primrec.const 1)) hN)
  have hthen := Primrec.nat_add.comp hb1
    (Primrec.nat_sub.comp hk (Primrec.nat_add.comp (Primrec.nat_add.comp hb1 hb2) hlog))
  have helse := Primrec.nat_add.comp hb1
    (Primrec.nat_sub.comp (Primrec.nat_add.comp hk hclog) (Primrec.nat_add.comp hb1 hb2))
  exact Primrec.ite hcond hthen helse

lemma primrec_benchNat :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => benchNat t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  have hb2 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hN : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hD : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond : PrimrecPred (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.2 ≤ t.2.2.2.1) :=
    Primrec.nat_le.comp hD hN
  have hlog : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => Nat.log 2 (t.2.2.2.1 / t.2.2.2.2)) :=
    primrec_nat_log2.comp (Primrec.nat_div.comp hN hD)
  have hclog : Primrec (fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
      Nat.clog 2 ((t.2.2.2.2 + t.2.2.2.1 - 1) / t.2.2.2.1)) :=
    primrec_nat_clog2.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp hD hN) (Primrec.const 1)) hN)
  have hsum := Primrec.nat_add.comp primrec_padWidth hb2
  exact Primrec.ite hcond (Primrec.nat_add.comp hsum hlog) (Primrec.nat_sub.comp hsum hclog)

/-! ## Section 3: Converting `K2.RatFreeGame` to `K2.BoolAndTransfer.RatFreeGame` -/

/-- Product of all denominators in a raw rational pair list. -/
def commonDen (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun acc p => acc * p.2) 1

lemma primrec_commonDen : Primrec commonDen :=
  Primrec.list_foldl Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂

lemma commonDen_pos {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, 0 < p.2) : 0 < commonDen l := by
  unfold commonDen
  suffices ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), 0 < acc → (∀ p ∈ xs, 0 < p.2) →
      0 < xs.foldl (fun a p => a * p.2) acc from this l 1 Nat.one_pos hl
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons p xs ih =>
    intro acc hacc hxs
    exact ih (acc * p.2) (Nat.mul_pos hacc (hxs p (List.mem_cons_self ..)))
      (fun q hq => hxs q (List.mem_cons_of_mem p hq))

lemma dvd_commonDen {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) : p.2 ∣ commonDen l := by
  unfold commonDen
  suffices ∀ (xs : List (ℕ × ℕ)) (acc : ℕ),
      (p.2 ∣ acc ∨ p ∈ xs) → p.2 ∣ xs.foldl (fun a q => a * q.2) acc from
    this l 1 (Or.inr hp)
  intro xs
  induction xs with
  | nil =>
    intro acc h
    rcases h with hd | hmem
    · exact hd
    · simp at hmem
  | cons q xs ih =>
    intro acc h
    apply ih
    rcases h with hd | hmem
    · exact Or.inl (dvd_mul_of_dvd_left hd q.2)
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Or.inl (dvd_mul_left p.2 acc)
      · exact Or.inr hmem'

/-- Scaled integer numerators with common denominator `commonDen l`. -/
def scaledNums (l : List (ℕ × ℕ)) : List ℕ :=
  let d := commonDen l
  l.map (fun p => p.1 * (d / p.2))

lemma primrec_scaledNums : Primrec scaledNums := by
  unfold scaledNums
  exact Primrec.list_map Primrec.id
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_div.comp (primrec_commonDen.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂

/-- Extracting the canonical raw table of a `K2.RatFreeGame` is primitive recursive. -/
lemma primrec_ratFreeGame_toRaw : Primrec K2.RatFreeGame.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

lemma ratFreeGame_toRaw_mem (G : K2.RatFreeGame)
    (x : Fin G.qA) (y : Fin G.qB) (a : Fin G.aA) (b : Fin G.aB) :
    ratToPair (G.payoff x y a b) ∈ G.toRaw.2.2.2.2 := by
  dsimp [K2.RatFreeGame.toRaw]
  rw [List.mem_ofFn]
  refine ⟨fin4Equiv G.qA G.qB G.aA G.aB (((x, y), a), b), ?_⟩
  simp

lemma ratFreeGame_toRaw_den_pos (G : K2.RatFreeGame) :
    ∀ p ∈ G.toRaw.2.2.2.2, 0 < p.2 := by
  intro p hp
  change p ∈ List.ofFn (fun k : Fin (((G.qA * G.qB) * G.aA) * G.aB) =>
      let q := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
      ratToPair (G.payoff q.1.1.1 q.1.1.2 q.1.2 q.2)) at hp
  rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
  dsimp only
  let q := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
  exact (ratToPair_valid _ (G.payoff_nonneg q.1.1.1 q.1.1.2 q.1.2 q.2)).1

/-- Common-denominator `K2.BoolAndTransfer.RatFreeGame` associated to `G : K2.RatFreeGame`. -/
def toBATRatGame (G : K2.RatFreeGame) : K2.BoolAndTransfer.RatFreeGame where
  qA := G.qA
  qB := G.qB
  aA := G.aA
  aB := G.aB
  den := commonDen G.toRaw.2.2.2.2
  hqA := G.qA_pos
  hqB := G.qB_pos
  haA := G.aA_pos
  haB := G.aB_pos
  hden := commonDen_pos (ratFreeGame_toRaw_den_pos G)
  num x y a b :=
    let p := ratToPair (G.payoff x y a b)
    p.1 * (commonDen G.toRaw.2.2.2.2 / p.2)
  hnum x y a b := by
    dsimp only
    let p := ratToPair (G.payoff x y a b)
    have hle : p.1 ≤ p.2 :=
      ratToPair_le_of_le_one _ (G.payoff_nonneg x y a b) (G.payoff_le_one x y a b)
    have hdvd : p.2 ∣ commonDen G.toRaw.2.2.2.2 := dvd_commonDen (ratFreeGame_toRaw_mem G x y a b)
    calc p.1 * (commonDen G.toRaw.2.2.2.2 / p.2)
        ≤ p.2 * (commonDen G.toRaw.2.2.2.2 / p.2) := Nat.mul_le_mul_right _ hle
      _ = commonDen G.toRaw.2.2.2.2 := Nat.mul_div_cancel' hdvd

lemma toBATRatGame_weight_eq (G : K2.RatFreeGame)
    (x : Fin G.qA) (y : Fin G.qB) (a : Fin G.aA) (b : Fin G.aB) :
    (toBATRatGame G).toPoly.weight x y a b = (G.payoff x y a b : ℝ) := by
  dsimp [K2.BoolAndTransfer.Poly.RatFreeGame.weight, K2.BoolAndTransfer.RatFreeGame.toPoly,
    toBATRatGame]
  let p := ratToPair (G.payoff x y a b)
  have hvalid := ratToPair_valid (G.payoff x y a b) (G.payoff_nonneg x y a b)
  have hdvd : p.2 ∣ commonDen G.toRaw.2.2.2.2 := dvd_commonDen (ratFreeGame_toRaw_mem G x y a b)
  have hmul : p.2 * (commonDen G.toRaw.2.2.2.2 / p.2) = commonDen G.toRaw.2.2.2.2 :=
    Nat.mul_div_cancel' hdvd
  have hDpos : (0 : ℝ) < (commonDen G.toRaw.2.2.2.2 : ℝ) :=
    Nat.cast_pos.mpr (commonDen_pos (ratFreeGame_toRaw_den_pos G))
  have hp2pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hvalid.1
  have hq : (G.payoff x y a b : ℝ) = (p.1 : ℝ) / (p.2 : ℝ) := by
    have h1 : G.payoff x y a b = (p.1 : ℚ) / (p.2 : ℚ) := by
      rw [← pairToRat_eq_div p hvalid.1 hvalid.2,
        pairToRat_ratToPair _ (G.payoff_nonneg x y a b)]
    simpa using congrArg ((↑) : ℚ → ℝ) h1
  rw [hq, div_eq_div_iff hDpos.ne' hp2pos.ne']
  have hmul_r : (p.2 : ℝ) * ((commonDen G.toRaw.2.2.2.2 / p.2 : ℕ) : ℝ) =
      (commonDen G.toRaw.2.2.2.2 : ℝ) := by exact_mod_cast hmul
  push_cast
  calc (p.1 : ℝ) * ((commonDen G.toRaw.2.2.2.2 / p.2 : ℕ) : ℝ) * (p.2 : ℝ)
      = (p.1 : ℝ) * ((p.2 : ℝ) * ((commonDen G.toRaw.2.2.2.2 / p.2 : ℕ) : ℝ)) := by ring
    _ = (p.1 : ℝ) * (commonDen G.toRaw.2.2.2.2 : ℝ) := by rw [hmul_r]

lemma ratScore_toBATRatGame_eq (G : K2.RatFreeGame) (n : ℕ)
    (f : (Fin n → Fin G.qA) → Fin n → Fin G.aA)
    (g : (Fin n → Fin G.qB) → Fin n → Fin G.aB) :
    K2.BoolAndTransfer.ratScore (toBATRatGame G) n f g = G.stratVal n f g := by
  unfold K2.BoolAndTransfer.ratScore K2.BoolAndTransfer.Poly.ratScore K2.RatFreeGame.stratVal
  have hcard : ((Fintype.card (Fin (toBATRatGame G).qA) : ℝ) ^ n *
      (Fintype.card (Fin (toBATRatGame G).qB) : ℝ) ^ n) =
      (((G.qA * G.qB : ℕ) : ℝ) ^ n) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_pow]
    rfl
  rw [hcard]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.prod_congr rfl; intro i _
  exact toBATRatGame_weight_eq G (x i) (y i) (f x i) (g y i)

theorem ratVal_toBATRatGame_eq (G : K2.RatFreeGame) (n : ℕ) :
    K2.BoolAndTransfer.ratVal (toBATRatGame G) n = G.val n := by
  apply le_antisymm
  · obtain ⟨f, g, hfg⟩ := K2.BoolAndTransfer.exists_strat_eq_ratVal (toBATRatGame G) n
    rw [← hfg]
    have hEq : K2.BoolAndTransfer.ratScore (toBATRatGame G) n f g = G.stratVal n f g :=
      ratScore_toBATRatGame_eq G n f g
    rw [hEq]
    exact G.stratVal_le_val n f g
  · apply csSup_le (G.val_nonempty n)
    rintro r ⟨f, g, rfl⟩
    rw [← ratScore_toBATRatGame_eq G n f g]
    exact K2.BoolAndTransfer.ratScore_le_ratVal (toBATRatGame G) n f g

lemma scaledNums_getD_eq (G : K2.RatFreeGame)
    (x : Fin G.qA) (y : Fin G.qB) (a : Fin G.aA) (b : Fin G.aB) :
    (scaledNums G.toRaw.2.2.2.2).getD ((((x.val * G.qB + y.val) * G.aA + a.val) * G.aB) + b.val) 0 =
      (toBATRatGame G).num x y a b := by
  let idx := fin4Equiv G.qA G.qB G.aA G.aB (((x, y), a), b)
  have hidx_val : idx.val = (((x.val * G.qB + y.val) * G.aA + a.val) * G.aB) + b.val := by
    simp only [idx, fin4Equiv, finProdFinEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  rw [← hidx_val]
  have hlen : (scaledNums G.toRaw.2.2.2.2).length = (((G.qA * G.qB) * G.aA) * G.aB) := by
    simp [scaledNums, K2.RatFreeGame.toRaw]
  have hlt : idx.val < (scaledNums G.toRaw.2.2.2.2).length := by rw [hlen]; exact idx.2
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [scaledNums, K2.RatFreeGame.toRaw, List.getElem_map, List.getElem_ofFn, Fin.eta,
    idx, Equiv.symm_apply_apply, toBATRatGame]

lemma distinctNumCount_toBATRatGame_eq (G : K2.RatFreeGame) :
    K2.BoolAndTransfer.distinctNumCount (toBATRatGame G) =
      (dedupList (scaledNums G.toRaw.2.2.2.2)).length := by
  unfold K2.BoolAndTransfer.distinctNumCount K2.BoolAndTransfer.Poly.distinctNumCount
  obtain ⟨hnd, hmem⟩ := dedupList_nodup_and_mem (scaledNums G.toRaw.2.2.2.2)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  rw [Finset.mem_image, List.mem_toFinset, hmem]
  simp only [Finset.mem_univ, true_and, scaledNums, List.mem_map, K2.RatFreeGame.toRaw, List.mem_ofFn]
  constructor
  · rintro ⟨⟨x, y, a, b⟩, rfl⟩
    refine ⟨ratToPair (G.payoff x y a b), ⟨fin4Equiv G.qA G.qB G.aA G.aB (((x, y), a), b), ?_⟩, rfl⟩
    simp
  · rintro ⟨p, ⟨k, rfl⟩, rfl⟩
    let q := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
    exact ⟨(q.1.1.1, q.1.1.2, q.1.2, q.2), rfl⟩

lemma primrec_distinctNumCount :
    Primrec (fun G : K2.RatFreeGame => K2.BoolAndTransfer.distinctNumCount (toBATRatGame G)) := by
  have hl : Primrec (fun G : K2.RatFreeGame => G.toRaw.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_ratFreeGame_toRaw)))
  exact (Primrec.list_length.comp (primrec_dedupList.comp (primrec_scaledNums.comp hl))).of_eq
    fun G => (distinctNumCount_toBATRatGame_eq G).symm

lemma primrec_chooseBlockSize : Primrec₂ K2.BoolAndTransfer.chooseBlockSize := by
  have h : Primrec (fun p : ℕ × ℕ => K2.BoolAndTransfer.chooseBlockSize p.1 p.2) := by
    unfold K2.BoolAndTransfer.chooseBlockSize K2.BoolAndTransfer.Poly.chooseBlockSize
    exact primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 4))
        Primrec.snd)
  exact h.to₂

/-! ## Section 4: Primitive-Recursive Threshold-Booleanized Block Game & Winning Quadruples -/

/-- Raw arithmetic predicate computing `(boolBlockGame (toBATRatGame G) k).pred`. -/
def blockPredRaw (qA qB aA aB den : ℕ) (nums : List ℕ) (k xθ y a b : ℕ) : Bool :=
  let denPow := den ^ k
  let xv := xθ / denPow
  let θ := xθ % denPow
  let prod := (List.range k).foldl (fun acc i =>
    let xi := xv / qA ^ i % qA
    let yi := y / qB ^ i % qB
    let ai := a / aA ^ i % aA
    let bi := b / aB ^ i % aB
    acc * nums.getD ((((xi * qB + yi) * aA + ai) * aB) + bi) 0) 1
  decide (θ < prod)

lemma finFunctionFinEquiv_symm_val {m k : ℕ} (x : Fin (m ^ k)) (i : Fin k) :
    (finFunctionFinEquiv.symm x i).val = x.val / m ^ i.val % m := rfl

lemma finProdFinEquiv_symm_fst_val {m n : ℕ} (x : Fin (m * n)) :
    (finProdFinEquiv.symm x).1.val = x.val / n := rfl

lemma finProdFinEquiv_symm_snd_val {m n : ℕ} (x : Fin (m * n)) :
    (finProdFinEquiv.symm x).2.val = x.val % n := rfl

lemma foldl_mul_range_eq_prod (k : ℕ) (f : ℕ → ℕ) :
    (List.range k).foldl (fun acc i => acc * f i) 1 = ∏ i : Fin k, f i.val := by
  have h : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a i => a * f i) acc = acc * (l.map f).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  rw [h (List.range k) 1, one_mul]
  have hof : (List.range k).map f = List.ofFn (fun i : Fin k => f i.val) := by
    apply List.ext_getElem <;> simp
  rw [hof, List.prod_ofFn]

lemma blockPredRaw_eq (G : K2.RatFreeGame) (k : ℕ)
    (xθ : Fin ((toBATRatGame G).qA ^ k * (toBATRatGame G).den ^ k))
    (y : Fin ((toBATRatGame G).qB ^ k))
    (a : Fin ((toBATRatGame G).aA ^ k))
    (b : Fin ((toBATRatGame G).aB ^ k)) :
    blockPredRaw G.qA G.qB G.aA G.aB (commonDen G.toRaw.2.2.2.2)
      (scaledNums G.toRaw.2.2.2.2) k xθ.val y.val a.val b.val =
      (K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k).pred xθ y a b := by
  unfold blockPredRaw K2.BoolAndTransfer.boolBlockGame
  dsimp only
  rw [foldl_mul_range_eq_prod]
  have hprod :
      (∏ i : Fin k, (scaledNums G.toRaw.2.2.2.2).getD
        ((((xθ.val / commonDen G.toRaw.2.2.2.2 ^ k / G.qA ^ i.val % G.qA * G.qB +
            y.val / G.qB ^ i.val % G.qB) * G.aA +
            a.val / G.aA ^ i.val % G.aA) * G.aB) + b.val / G.aB ^ i.val % G.aB) 0) =
      ∏ i : Fin k, (toBATRatGame G).num
        (finFunctionFinEquiv.symm (finProdFinEquiv.symm xθ).1 i)
        (finFunctionFinEquiv.symm y i)
        (finFunctionFinEquiv.symm a i)
        (finFunctionFinEquiv.symm b i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact scaledNums_getD_eq G
      (finFunctionFinEquiv.symm (finProdFinEquiv.symm xθ).1 i)
      (finFunctionFinEquiv.symm y i)
      (finFunctionFinEquiv.symm a i)
      (finFunctionFinEquiv.symm b i)
  rw [hprod]
  rfl

lemma primrec_blockPredRaw :
    Primrec (fun t : ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      blockPredRaw t.1.1.1 t.1.1.2.1 t.1.1.2.2.1 t.1.1.2.2.2.1 t.1.1.2.2.2.2
        t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  let S := ((ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
  have hqA : Primrec (fun t : S => t.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hqB : Primrec (fun t : S => t.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have haA : Primrec (fun t : S => t.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have haB : Primrec (fun t : S => t.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.fst))))
  have hden : Primrec (fun t : S => t.1.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.fst))))
  have hnums : Primrec (fun t : S => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun t : S => t.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hxθ : Primrec (fun t : S => t.2.1) := Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun t : S => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun t : S => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun t : S => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdenPow := primrec_nat_pow.comp hden hk
  have hxv := Primrec.nat_div.comp hxθ hdenPow
  have hθ := Primrec.nat_mod.comp hxθ hdenPow
  have hstep : Primrec₂ (fun (t : S) (acc_i : ℕ × ℕ) =>
      let i := acc_i.2
      let xi := (t.2.1 / t.1.1.2.2.2.2 ^ t.1.2.2) / t.1.1.1 ^ i % t.1.1.1
      let yi := t.2.2.1 / t.1.1.2.1 ^ i % t.1.1.2.1
      let ai := t.2.2.2.1 / t.1.1.2.2.1 ^ i % t.1.1.2.2.1
      let bi := t.2.2.2.2 / t.1.1.2.2.2.1 ^ i % t.1.1.2.2.2.1
      acc_i.1 * t.1.2.1.getD ((((xi * t.1.1.2.1 + yi) * t.1.1.2.2.1 + ai) * t.1.1.2.2.2.1) + bi) 0) := by
    have hi : Primrec (fun p : S × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have hacc : Primrec (fun p : S × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hxi := Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hxv.comp Primrec.fst) (primrec_nat_pow.comp (hqA.comp Primrec.fst) hi))
      (hqA.comp Primrec.fst)
    have hyi := Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hy.comp Primrec.fst) (primrec_nat_pow.comp (hqB.comp Primrec.fst) hi))
      (hqB.comp Primrec.fst)
    have hai := Primrec.nat_mod.comp
      (Primrec.nat_div.comp (ha.comp Primrec.fst) (primrec_nat_pow.comp (haA.comp Primrec.fst) hi))
      (haA.comp Primrec.fst)
    have hbi := Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hb.comp Primrec.fst) (primrec_nat_pow.comp (haB.comp Primrec.fst) hi))
      (haB.comp Primrec.fst)
    have hidx := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hxi (hqB.comp Primrec.fst)) hyi)
            (haA.comp Primrec.fst))
          hai)
        (haB.comp Primrec.fst))
      hbi
    have hget := primrec_list_getD (hnums.comp Primrec.fst) hidx (Primrec.const 0)
    exact (Primrec.nat_mul.comp hacc hget).to₂
  have hprod := Primrec.list_foldl (Primrec.list_range.comp hk) (Primrec.const 1) hstep
  exact primrec_decide (Primrec.nat_lt.comp hθ hprod)

/-- Unpack a flat index in `Fin (((qA * qB) * aA) * aB)` to `(x, y, a, b)` matching `fin4Equiv.symm`. -/
def unpack4 (qB aA aB idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let b := idx % aB
  let r1 := idx / aB
  let a := r1 % aA
  let r2 := r1 / aA
  let y := r2 % qB
  let x := r2 / qB
  (x, y, a, b)

lemma unpack4_eq_fin4Equiv_symm {qA qB aA aB : ℕ} (k : Fin (((qA * qB) * aA) * aB)) :
    let q := (fin4Equiv qA qB aA aB).symm k
    unpack4 qB aA aB k.val = (q.1.1.1.val, q.1.1.2.val, q.1.2.val, q.2.val) := by
  rfl

lemma primrec_unpack4 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => unpack4 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hqB : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.1) := Primrec.fst
  have haA : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have haB : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hidx : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb := Primrec.nat_mod.comp hidx haB
  have hr1 := Primrec.nat_div.comp hidx haB
  have ha := Primrec.nat_mod.comp hr1 haA
  have hr2 := Primrec.nat_div.comp hr1 haA
  have hy := Primrec.nat_mod.comp hr2 hqB
  have hx := Primrec.nat_div.comp hr2 hqB
  exact hx.pair (hy.pair (ha.pair hb))

/-- Primitive-recursive list of winning quadruples `(xθ, y, a, b)` of `boolBlockGame G k`. -/
def winsListRaw (qA qB aA aB den : ℕ) (nums : List ℕ) (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let qAH := qA ^ k * den ^ k
  let qBH := qB ^ k
  let aAH := aA ^ k
  let aBH := aB ^ k
  (List.range (((qAH * qBH) * aAH) * aBH)).foldl (fun acc idx =>
    let q := unpack4 qBH aAH aBH idx
    if blockPredRaw qA qB aA aB den nums k q.1 q.2.1 q.2.2.1 q.2.2.2 then q :: acc else acc) []

def winsList (G : K2.RatFreeGame) (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  winsListRaw G.qA G.qB G.aA G.aB (commonDen G.toRaw.2.2.2.2) (scaledNums G.toRaw.2.2.2.2) k

private lemma primrec_cons_ite₂ {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α × (List β × γ) → β} {p : α × (List β × γ) → Bool}
    (hf : Primrec f) (hp : Primrec p) :
    Primrec₂ (fun (a : α) (s : List β × γ) => if p (a, s) = true then f (a, s) :: s.1 else s.1) :=
  (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
    (Primrec.list_cons.comp hf (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp Primrec.snd)).to₂

lemma primrec_winsListRaw :
    Primrec (fun t : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ =>
      winsListRaw t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 t.2.1 t.2.2) := by
  let S := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ
  have hqA : Primrec (fun t : S => t.1.1) := Primrec.fst.comp Primrec.fst
  have hqB : Primrec (fun t : S => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have haA : Primrec (fun t : S => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have haB : Primrec (fun t : S => t.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hden : Primrec (fun t : S => t.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hk : Primrec (fun t : S => t.2.2) := Primrec.snd.comp Primrec.snd
  have hqAH := Primrec.nat_mul.comp (primrec_nat_pow.comp hqA hk) (primrec_nat_pow.comp hden hk)
  have hqBH := primrec_nat_pow.comp hqB hk
  have haAH := primrec_nat_pow.comp haA hk
  have haBH := primrec_nat_pow.comp haB hk
  have htot := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hqAH hqBH) haAH) haBH
  let P := S × (List (ℕ × ℕ × ℕ × ℕ) × ℕ)
  have hpfst : Primrec (fun p : P => p.1) := Primrec.fst
  have hpidx : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hq := primrec_unpack4.comp
    ((hqBH.comp hpfst).pair ((haAH.comp hpfst).pair ((haBH.comp hpfst).pair hpidx)))
  have hp := primrec_blockPredRaw.comp (hpfst.pair hq)
  have hstep := primrec_cons_ite₂ hq hp
  have hfold := Primrec.list_foldl (Primrec.list_range.comp htot) (Primrec.const []) hstep
  exact hfold.of_eq fun _ => rfl

lemma foldl_filter_cons_eq {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    l.foldl (fun acc x => if p (f x) then f x :: acc else acc) [] =
      ((l.map f).filter p).reverse := by
  suffices ∀ (xs : List α) (acc : List β),
      xs.foldl (fun a x => if p (f x) then f x :: a else a) acc =
        ((xs.map f).filter p).reverse ++ acc by
    simpa using this l []
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.filter_cons]
    cases hp : p (f x)
    · simp [ih]
    · simp [ih, List.reverse_cons, List.append_assoc]

lemma winsList_eq_reverse_filter (G : K2.RatFreeGame) (k : ℕ) :
    let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
    winsList G k =
      ((List.ofFn (fun idx : Fin (((H.qA * H.qB) * H.aA) * H.aB) =>
          let q := (fin4Equiv H.qA H.qB H.aA H.aB).symm idx
          (q.1.1.1.val, q.1.1.2.val, q.1.2.val, q.2.val))).filter (fun q =>
        blockPredRaw G.qA G.qB G.aA G.aB (commonDen G.toRaw.2.2.2.2)
          (scaledNums G.toRaw.2.2.2.2) k q.1 q.2.1 q.2.2.1 q.2.2.2)).reverse := by
  intro H
  unfold winsList winsListRaw
  dsimp only
  rw [foldl_filter_cons_eq
    (f := fun idx => unpack4 (G.qB ^ k) (G.aA ^ k) (G.aB ^ k) idx)
    (p := fun q => blockPredRaw G.qA G.qB G.aA G.aB (commonDen G.toRaw.2.2.2.2)
      (scaledNums G.toRaw.2.2.2.2) k q.1 q.2.1 q.2.2.1 q.2.2.2)]
  congr 2
  apply List.ext_getElem
  · simp [H, K2.BoolAndTransfer.boolBlockGame, toBATRatGame]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hlt : i < (((H.qA * H.qB) * H.aA) * H.aB) := by
      simpa [H, K2.BoolAndTransfer.boolBlockGame, toBATRatGame] using h1
    exact unpack4_eq_fin4Equiv_symm ⟨i, hlt⟩

lemma winsList_nodup (G : K2.RatFreeGame) (k : ℕ) : (winsList G k).Nodup := by
  let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
  rw [winsList_eq_reverse_filter G k, List.nodup_reverse]
  apply List.Nodup.filter
  rw [List.nodup_ofFn]
  intro i j hij
  apply (fin4Equiv H.qA H.qB H.aA H.aB).symm.injective
  simp only [Prod.mk.injEq] at hij
  rcases hij with ⟨h1, h2, h3, h4⟩
  exact Prod.ext (Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)) (Fin.ext h4)

lemma winsList_mem_iff (G : K2.RatFreeGame) (k : ℕ) (w : ℕ × ℕ × ℕ × ℕ) :
    let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
    w ∈ winsList G k ↔
      ∃ (hx : w.1 < H.qA) (hy : w.2.1 < H.qB) (ha : w.2.2.1 < H.aA) (hb : w.2.2.2 < H.aB),
        H.pred ⟨w.1, hx⟩ ⟨w.2.1, hy⟩ ⟨w.2.2.1, ha⟩ ⟨w.2.2.2, hb⟩ = true := by
  intro H
  rw [winsList_eq_reverse_filter G k, List.mem_reverse, List.mem_filter, List.mem_ofFn]
  constructor
  · rintro ⟨⟨idx, hidx⟩, hpred⟩
    let q := (fin4Equiv H.qA H.qB H.aA H.aB).symm idx
    have hw : w = (q.1.1.1.val, q.1.1.2.val, q.1.2.val, q.2.val) := hidx.symm
    rcases w with ⟨wx, wy, wa, wb⟩
    simp only [Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨q.1.1.1.2, q.1.1.2.2, q.1.2.2, q.2.2, ?_⟩
    have hEq := blockPredRaw_eq G k q.1.1.1 q.1.1.2 q.1.2 q.2
    exact hEq.symm.trans hpred
  · rcases w with ⟨w1, w2, w3, w4⟩
    rintro ⟨hx, hy, ha, hb, hpred⟩
    let x : Fin H.qA := ⟨w1, hx⟩
    let y : Fin H.qB := ⟨w2, hy⟩
    let a : Fin H.aA := ⟨w3, ha⟩
    let b : Fin H.aB := ⟨w4, hb⟩
    refine ⟨⟨fin4Equiv H.qA H.qB H.aA H.aB (((x, y), a), b), ?_⟩, ?_⟩
    · simp [H, x, y, a, b]
    · exact (blockPredRaw_eq G k x y a b).trans hpred

/-! ## Section 5: Primitive-Recursive Hash-Mask Channel Printer (`K2.RationalDMBC`) -/

/-- Check `p = z + fa` in `Fin b → ZMod 2` via bit-by-bit parity test. -/
def padEqXor (b p z fa : ℕ) : Bool :=
  (List.range b).all (fun i =>
    decide (p / 2 ^ i % 2 = (z / 2 ^ i % 2 + fa / 2 ^ i % 2) % 2))

lemma primrec_padEqXor :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ => padEqXor t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hb : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.1) := Primrec.fst
  have hp : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hz : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hfa : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h2i : Primrec (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 ^ p.2) :=
    primrec_nat_pow.comp (Primrec.const 2) Primrec.snd
  have hlhs := Primrec.nat_mod.comp (Primrec.nat_div.comp (hp.comp Primrec.fst) h2i) (Primrec.const 2)
  have hzbit := Primrec.nat_mod.comp (Primrec.nat_div.comp (hz.comp Primrec.fst) h2i) (Primrec.const 2)
  have hfbit := Primrec.nat_mod.comp (Primrec.nat_div.comp (hfa.comp Primrec.fst) h2i) (Primrec.const 2)
  have hrhs := Primrec.nat_mod.comp (Primrec.nat_add.comp hzbit hfbit) (Primrec.const 2)
  exact primrec_list_all (Primrec.list_range.comp hb) (primrec_decide (Primrec.eq.comp hlhs hrhs)).to₂

/-- Canonical equivalence `Fin (2^b) ≃ (Fin b → ZMod 2)`. -/
def padEquiv (b : ℕ) : Fin (2 ^ b) ≃ (Fin b → ZMod 2) :=
  finFunctionFinEquiv.symm

/-- Canonical equivalence `Fin ((2^b)^T) ≃ (Fin T → Fin b → ZMod 2)`. -/
def hashEquiv (T b : ℕ) : Fin ((2 ^ b) ^ T) ≃ (Fin T → Fin b → ZMod 2) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => padEquiv b)

lemma padEqXor_iff (b : ℕ) (p z fa : Fin (2 ^ b)) :
    padEqXor b p.val z.val fa.val = true ↔ padEquiv b p = padEquiv b z + padEquiv b fa := by
  unfold padEqXor
  rw [List.all_eq_true]
  constructor
  · intro hall
    funext i
    have hi := hall i.val (List.mem_range.mpr i.2)
    rw [decide_eq_true_eq] at hi
    apply Fin.ext
    change p.val / 2 ^ i.val % 2 = ((z.val / 2 ^ i.val % 2) + (fa.val / 2 ^ i.val % 2)) % 2
    exact hi
  · intro heq i hi
    rw [List.mem_range] at hi
    rw [decide_eq_true_eq]
    have hi' := congrArg Fin.val (congrFun heq ⟨i, hi⟩)
    exact hi'

lemma hashEquiv_apply_eq (T b : ℕ) (fCode : Fin ((2 ^ b) ^ T)) (t : Fin T) :
    hashEquiv T b fCode t =
      padEquiv b ⟨fCode.val / (2 ^ b) ^ t.val % (2 ^ b),
        Nat.mod_lt _ (pow_pos (by norm_num) b)⟩ := rfl

lemma ratToPair_inv_nat {d : ℕ} (hd : 0 < d) : ratToPair ((d : ℚ)⁻¹) = (1, d) := by
  have h1 : ((d : ℚ)⁻¹) = pairToRat (1, d) hd (Nat.coprime_one_left d) := by
    rw [pairToRat_eq_div]
    simp
  rw [h1, ratToPair_pairToRat]

lemma ratToPair_zero : ratToPair (0 : ℚ) = (0, 1) := by
  have h1 : (0 : ℚ) = pairToRat (0, 1) Nat.one_pos ((Nat.coprime_zero_left 1).mpr rfl) := by
    rw [pairToRat_eq_div]
    simp
  rw [h1, ratToPair_pairToRat]

/-- Trivial constant 1×1×1 broadcast channel in `K2.RationalDMBC`. -/
def constDefsDMBC : K2.RationalDMBC where
  a := 1
  b := 1
  c := 1
  a_pos := Nat.one_pos
  b_pos := Nat.one_pos
  c_pos := Nat.one_pos
  W_Y _ _ := 1
  W_Z _ _ := 1
  W_Y_nonneg _ _ := by norm_num
  W_Z_nonneg _ _ := by norm_num
  W_Y_sum_one _ := by simp
  W_Z_sum_one _ := by simp

lemma constDefsDMBC_toRaw :
    constDefsDMBC.toRaw = (1, 1, 1, [(1, 1)], [(1, 1)]) := by
  have h1 : ratToPair (1 : ℚ) = (1, 1) := by
    simpa using ratToPair_inv_nat Nat.one_pos
  simp [K2.RationalDMBC.toRaw, constDefsDMBC, h1]

/-- Concrete `K2.RationalDMBC` realizing `hashMaskDMBC H b₁ b₂` on `Fin` alphabets when
`wins` is a nonempty list of winning quadruples of `H`. -/
def hashMaskDefsDMBC (qA qB aA aB : ℕ) (hqA : 0 < qA) (hqB : 0 < qB) (_haA : 0 < aA) (_haB : 0 < aB)
    (wins : List (ℕ × ℕ × ℕ × ℕ)) (hwins_ne : 0 < wins.length) (b₁ b₂ : ℕ)
    (hwins_lt : ∀ w ∈ wins, w.1 < qA ∧ w.2.1 < qB ∧ w.2.2.1 < aA ∧ w.2.2.2 < aB) :
    K2.RationalDMBC where
  a := wins.length * (2 ^ b₁ * 2 ^ b₂)
  b := qA * ((2 ^ b₁) ^ aA * 2 ^ b₁)
  c := qB * ((2 ^ b₂) ^ aB * 2 ^ b₂)
  a_pos := Nat.mul_pos hwins_ne (Nat.mul_pos (pow_pos (by norm_num) b₁) (pow_pos (by norm_num) b₂))
  b_pos := Nat.mul_pos hqA (Nat.mul_pos (pow_pos (pow_pos (by norm_num) b₁) aA) (pow_pos (by norm_num) b₁))
  c_pos := Nat.mul_pos hqB (Nat.mul_pos (pow_pos (pow_pos (by norm_num) b₂) aB) (pow_pos (by norm_num) b₂))
  W_Y x y :=
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let w := wins.getD px.1.val (0, 0, 0, 0)
    let py := finProdFinEquiv.symm y
    let fp := finProdFinEquiv.symm py.2
    let fa := fp.1.val / (2 ^ b₁) ^ w.2.2.1 % (2 ^ b₁)
    if py.1.val = w.1 ∧ padEqXor b₁ fp.2.val z12.1.val fa then
      (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹
    else 0
  W_Z x z :=
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let w := wins.getD px.1.val (0, 0, 0, 0)
    let pz := finProdFinEquiv.symm z
    let fp := finProdFinEquiv.symm pz.2
    let fb := fp.1.val / (2 ^ b₂) ^ w.2.2.2 % (2 ^ b₂)
    if pz.1.val = w.2.1 ∧ padEqXor b₂ fp.2.val z12.2.val fb then
      (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹
    else 0
  W_Y_nonneg x y := by dsimp only; split_ifs <;> positivity
  W_Z_nonneg x z := by dsimp only; split_ifs <;> positivity
  W_Y_sum_one x := by
    dsimp only
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let w := wins.getD px.1.val (0, 0, 0, 0)
    have hw_mem : w ∈ wins := by
      have hget : w = wins[px.1.val]'px.1.2 := List.getD_eq_getElem wins (0, 0, 0, 0) px.1.2
      rw [hget]
      exact List.getElem_mem px.1.2
    have hw_qA : w.1 < qA := (hwins_lt w hw_mem).1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hq : ∀ q : Fin qA,
        (∑ fpIdx : Fin ((2 ^ b₁) ^ aA * 2 ^ b₁),
          if q.val = w.1 ∧
              padEqXor b₁ (finProdFinEquiv.symm fpIdx).2.val z12.1.val
                ((finProdFinEquiv.symm fpIdx).1.val / (2 ^ b₁) ^ w.2.2.1 % 2 ^ b₁)
          then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
        if q.val = w.1 then 1 else 0 := by
      intro q
      by_cases hqw : q.val = w.1
      · rw [ite_eq_left hqw]
        simp_rw [hqw, true_and]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hf : ∀ fCode : Fin ((2 ^ b₁) ^ aA),
            (∑ p : Fin (2 ^ b₁),
              if padEqXor b₁ p.val z12.1.val (fCode.val / (2 ^ b₁) ^ w.2.2.1 % 2 ^ b₁)
              then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
            (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ := by
          intro fCode
          let fa : Fin (2 ^ b₁) := ⟨fCode.val / (2 ^ b₁) ^ w.2.2.1 % 2 ^ b₁,
            Nat.mod_lt _ (pow_pos (by norm_num) b₁)⟩
          let p0 : Fin (2 ^ b₁) := (padEquiv b₁).symm (padEquiv b₁ z12.1 + padEquiv b₁ fa)
          have hiff : ∀ p : Fin (2 ^ b₁),
              padEqXor b₁ p.val z12.1.val fa.val = true ↔ p = p0 := by
            intro p
            rw [padEqXor_iff b₁ p z12.1 fa]
            constructor
            · intro h; apply (padEquiv b₁).injective; simpa [p0] using h
            · intro h; subst h; simp [p0]
          have hsum : (∑ p : Fin (2 ^ b₁),
              if padEqXor b₁ p.val z12.1.val fa.val = true
              then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
            ∑ p : Fin (2 ^ b₁), if p = p0 then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0 := by
            apply Finset.sum_congr rfl; intro p _
            by_cases hp : p = p0
            · rw [ite_eq_left hp, ite_eq_left ((hiff p).mpr hp)]
            · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hiff p).mp h))]
          simpa using hsum
        have hinner : (∑ fCode : Fin ((2 ^ b₁) ^ aA), ∑ p : Fin (2 ^ b₁),
            if padEqXor b₁ p.val z12.1.val (fCode.val / (2 ^ b₁) ^ w.2.2.1 % 2 ^ b₁)
            then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
          ∑ _fCode : Fin ((2 ^ b₁) ^ aA), (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ := by
          apply Finset.sum_congr rfl; intro fCode _; exact hf fCode
        simpa only [Equiv.symm_apply_apply] using
          hinner.trans (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (pow_pos (by norm_num) b₁) aA).ne'))
      · rw [ite_eq_right hqw]
        exact Finset.sum_eq_zero fun _ _ => by simp [hqw]
    have houter : (∑ q : Fin qA, ∑ fpIdx : Fin ((2 ^ b₁) ^ aA * 2 ^ b₁),
        if q.val = w.1 ∧
            padEqXor b₁ (finProdFinEquiv.symm fpIdx).2.val z12.1.val
              ((finProdFinEquiv.symm fpIdx).1.val / (2 ^ b₁) ^ w.2.2.1 % 2 ^ b₁)
        then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
      ∑ q : Fin qA, if q.val = w.1 then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro q _; exact hq q
    have hfin : (∑ q : Fin qA, if q.val = w.1 then (1 : ℚ) else 0) = 1 := by
      have h1 : (∑ q : Fin qA, if q = ⟨w.1, hw_qA⟩ then (1 : ℚ) else 0) = 1 := by simp
      convert h1 using 2 with q
      simp [Fin.ext_iff]
    simpa only [Equiv.symm_apply_apply] using houter.trans hfin
  W_Z_sum_one x := by
    dsimp only
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let w := wins.getD px.1.val (0, 0, 0, 0)
    have hw_mem : w ∈ wins := by
      have hget : w = wins[px.1.val]'px.1.2 := List.getD_eq_getElem wins (0, 0, 0, 0) px.1.2
      rw [hget]
      exact List.getElem_mem px.1.2
    have hw_qB : w.2.1 < qB := (hwins_lt w hw_mem).2.1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hq : ∀ q : Fin qB,
        (∑ fpIdx : Fin ((2 ^ b₂) ^ aB * 2 ^ b₂),
          if q.val = w.2.1 ∧
              padEqXor b₂ (finProdFinEquiv.symm fpIdx).2.val z12.2.val
                ((finProdFinEquiv.symm fpIdx).1.val / (2 ^ b₂) ^ w.2.2.2 % 2 ^ b₂)
          then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
        if q.val = w.2.1 then 1 else 0 := by
      intro q
      by_cases hqw : q.val = w.2.1
      · rw [ite_eq_left hqw]
        simp_rw [hqw, true_and]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hf : ∀ fCode : Fin ((2 ^ b₂) ^ aB),
            (∑ p : Fin (2 ^ b₂),
              if padEqXor b₂ p.val z12.2.val (fCode.val / (2 ^ b₂) ^ w.2.2.2 % 2 ^ b₂)
              then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
            (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ := by
          intro fCode
          let fb : Fin (2 ^ b₂) := ⟨fCode.val / (2 ^ b₂) ^ w.2.2.2 % 2 ^ b₂,
            Nat.mod_lt _ (pow_pos (by norm_num) b₂)⟩
          let p0 : Fin (2 ^ b₂) := (padEquiv b₂).symm (padEquiv b₂ z12.2 + padEquiv b₂ fb)
          have hiff : ∀ p : Fin (2 ^ b₂),
              padEqXor b₂ p.val z12.2.val fb.val = true ↔ p = p0 := by
            intro p
            rw [padEqXor_iff b₂ p z12.2 fb]
            constructor
            · intro h; apply (padEquiv b₂).injective; simpa [p0] using h
            · intro h; subst h; simp [p0]
          have hsum : (∑ p : Fin (2 ^ b₂),
              if padEqXor b₂ p.val z12.2.val fb.val = true
              then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
            ∑ p : Fin (2 ^ b₂), if p = p0 then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0 := by
            apply Finset.sum_congr rfl; intro p _
            by_cases hp : p = p0
            · rw [ite_eq_left hp, ite_eq_left ((hiff p).mpr hp)]
            · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hiff p).mp h))]
          simpa using hsum
        have hinner : (∑ fCode : Fin ((2 ^ b₂) ^ aB), ∑ p : Fin (2 ^ b₂),
            if padEqXor b₂ p.val z12.2.val (fCode.val / (2 ^ b₂) ^ w.2.2.2 % 2 ^ b₂)
            then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
          ∑ _fCode : Fin ((2 ^ b₂) ^ aB), (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ := by
          apply Finset.sum_congr rfl; intro fCode _; exact hf fCode
        simpa only [Equiv.symm_apply_apply] using
          hinner.trans (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (pow_pos (by norm_num) b₂) aB).ne'))
      · rw [ite_eq_right hqw]
        exact Finset.sum_eq_zero fun _ _ => by simp [hqw]
    have houter : (∑ q : Fin qB, ∑ fpIdx : Fin ((2 ^ b₂) ^ aB * 2 ^ b₂),
        if q.val = w.2.1 ∧
            padEqXor b₂ (finProdFinEquiv.symm fpIdx).2.val z12.2.val
              ((finProdFinEquiv.symm fpIdx).1.val / (2 ^ b₂) ^ w.2.2.2 % 2 ^ b₂)
        then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
      ∑ q : Fin qB, if q.val = w.2.1 then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro q _; exact hq q
    have hfin : (∑ q : Fin qB, if q.val = w.2.1 then (1 : ℚ) else 0) = 1 := by
      have h1 : (∑ q : Fin qB, if q = ⟨w.2.1, hw_qB⟩ then (1 : ℚ) else 0) = 1 := by simp
      convert h1 using 2 with q
      simp [Fin.ext_iff]
    simpa only [Equiv.symm_apply_apply] using houter.trans hfin

/-- Primitive-recursive raw DMBC table matching `hashMaskDefsDMBC.toRaw` (or `constDefsDMBC.toRaw`
when `wins = []`). -/
def hashMaskRawDMBC (qA qB aA aB : ℕ) (wins : List (ℕ × ℕ × ℕ × ℕ)) (b₁ b₂ : ℕ) : RawDMBC :=
  if wins.length = 0 then
    (1, 1, 1, [(1, 1)], [(1, 1)])
  else
    let p1 := 2 ^ b₁
    let p2 := 2 ^ b₂
    let h1 := p1 ^ aA
    let h2 := p2 ^ aB
    let inA := wins.length * (p1 * p2)
    let outB := qA * (h1 * p1)
    let outC := qB * (h2 * p2)
    let lY := (List.range (inA * outB)).map (fun k =>
      let x := k / outB
      let y := k % outB
      let wIdx := x / (p1 * p2)
      let z12 := x % (p1 * p2)
      let z1 := z12 / p2
      let w := wins.getD wIdx (0, 0, 0, 0)
      let q := y / (h1 * p1)
      let fp := y % (h1 * p1)
      let fCode := fp / p1
      let p := fp % p1
      let fa := fCode / p1 ^ w.2.2.1 % p1
      if q = w.1 ∧ padEqXor b₁ p z1 fa then (1, h1) else (0, 1))
    let lZ := (List.range (inA * outC)).map (fun k =>
      let x := k / outC
      let z := k % outC
      let wIdx := x / (p1 * p2)
      let z12 := x % (p1 * p2)
      let z2 := z12 % p2
      let w := wins.getD wIdx (0, 0, 0, 0)
      let q := z / (h2 * p2)
      let fp := z % (h2 * p2)
      let fCode := fp / p2
      let p := fp % p2
      let fb := fCode / p2 ^ w.2.2.2 % p2
      if q = w.2.1 ∧ padEqXor b₂ p z2 fb then (1, h2) else (0, 1))
    (inA, outB, outC, lY, lZ)

lemma hashMaskDefsDMBC_toRaw (qA qB aA aB : ℕ) (hqA : 0 < qA) (hqB : 0 < qB)
    (haA : 0 < aA) (haB : 0 < aB)
    (wins : List (ℕ × ℕ × ℕ × ℕ)) (hwins_ne : 0 < wins.length) (b₁ b₂ : ℕ)
    (hwins_lt : ∀ w ∈ wins, w.1 < qA ∧ w.2.1 < qB ∧ w.2.2.1 < aA ∧ w.2.2.2 < aB) :
    (hashMaskDefsDMBC qA qB aA aB hqA hqB haA haB wins hwins_ne b₁ b₂ hwins_lt).toRaw =
      hashMaskRawDMBC qA qB aA aB wins b₁ b₂ := by
  unfold K2.RationalDMBC.toRaw hashMaskDefsDMBC hashMaskRawDMBC
  rw [ite_eq_right hwins_ne.ne']
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hd1 : 0 < (2 ^ b₁) ^ aA := pow_pos (pow_pos (by norm_num) b₁) aA
      let cond :=
        (i % (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) / ((2 ^ b₁) ^ aA * 2 ^ b₁) =
          (wins.getD ((i / (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) / (2 ^ b₁ * 2 ^ b₂)) (0, 0, 0, 0)).1 ∧
        padEqXor b₁
          ((i % (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) % ((2 ^ b₁) ^ aA * 2 ^ b₁) % 2 ^ b₁)
          ((i / (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) % (2 ^ b₁ * 2 ^ b₂) / 2 ^ b₂)
          (((i % (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) % ((2 ^ b₁) ^ aA * 2 ^ b₁) / 2 ^ b₁) /
            (2 ^ b₁) ^ (wins.getD ((i / (qA * ((2 ^ b₁) ^ aA * 2 ^ b₁))) / (2 ^ b₁ * 2 ^ b₂))
              (0, 0, 0, 0)).2.2.1 % 2 ^ b₁) = true
      change ratToPair (if cond then (((2 ^ b₁) ^ aA : ℕ) : ℚ)⁻¹ else 0) =
        if cond then (1, (2 ^ b₁) ^ aA) else (0, 1)
      by_cases hc : cond
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact ratToPair_inv_nat hd1
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact ratToPair_zero
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hd2 : 0 < (2 ^ b₂) ^ aB := pow_pos (pow_pos (by norm_num) b₂) aB
      let cond :=
        (i % (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) / ((2 ^ b₂) ^ aB * 2 ^ b₂) =
          (wins.getD ((i / (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) / (2 ^ b₁ * 2 ^ b₂)) (0, 0, 0, 0)).2.1 ∧
        padEqXor b₂
          ((i % (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) % ((2 ^ b₂) ^ aB * 2 ^ b₂) % 2 ^ b₂)
          ((i / (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) % (2 ^ b₁ * 2 ^ b₂) % 2 ^ b₂)
          (((i % (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) % ((2 ^ b₂) ^ aB * 2 ^ b₂) / 2 ^ b₂) /
            (2 ^ b₂) ^ (wins.getD ((i / (qB * ((2 ^ b₂) ^ aB * 2 ^ b₂))) / (2 ^ b₁ * 2 ^ b₂))
              (0, 0, 0, 0)).2.2.2 % 2 ^ b₂) = true
      change ratToPair (if cond then (((2 ^ b₂) ^ aB : ℕ) : ℚ)⁻¹ else 0) =
        if cond then (1, (2 ^ b₂) ^ aB) else (0, 1)
      by_cases hc : cond
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact ratToPair_inv_nat hd2
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact ratToPair_zero

lemma primrec_hashMaskRawDMBC :
    Primrec (fun t : (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ =>
      hashMaskRawDMBC t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 t.2.2.1 t.2.2.2) := by
  let S := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ
  have hqA : Primrec (fun t : S => t.1.1) := Primrec.fst.comp Primrec.fst
  have hqB : Primrec (fun t : S => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have haA : Primrec (fun t : S => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have haB : Primrec (fun t : S => t.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hwins : Primrec (fun t : S => t.2.1) := Primrec.fst.comp Primrec.snd
  have hb1 : Primrec (fun t : S => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb2 : Primrec (fun t : S => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hwlen := Primrec.list_length.comp hwins
  have hp1 := primrec_nat_pow.comp (Primrec.const 2) hb1
  have hp2 := primrec_nat_pow.comp (Primrec.const 2) hb2
  have hh1 := primrec_nat_pow.comp hp1 haA
  have hh2 := primrec_nat_pow.comp hp2 haB
  have hp12 := Primrec.nat_mul.comp hp1 hp2
  have hinA := Primrec.nat_mul.comp hwlen hp12
  have hhp1 := Primrec.nat_mul.comp hh1 hp1
  have hhp2 := Primrec.nat_mul.comp hh2 hp2
  have houtB := Primrec.nat_mul.comp hqA hhp1
  have houtC := Primrec.nat_mul.comp hqB hhp2
  -- Map step for lY
  have hlY : Primrec (fun t : S =>
      let p1 := 2 ^ t.2.2.1
      let p2 := 2 ^ t.2.2.2
      let h1 := p1 ^ t.1.2.2.1
      let inA := t.2.1.length * (p1 * p2)
      let outB := t.1.1 * (h1 * p1)
      (List.range (inA * outB)).map (fun k =>
        let x := k / outB
        let y := k % outB
        let wIdx := x / (p1 * p2)
        let z12 := x % (p1 * p2)
        let z1 := z12 / p2
        let w := t.2.1.getD wIdx (0, 0, 0, 0)
        let q := y / (h1 * p1)
        let fp := y % (h1 * p1)
        let fCode := fp / p1
        let p := fp % p1
        let fa := fCode / p1 ^ w.2.2.1 % p1
        if q = w.1 ∧ padEqXor t.2.2.1 p z1 fa then (1, h1) else (0, 1))) := by
    have hx := Primrec.nat_div.comp Primrec.snd (houtB.comp Primrec.fst)
    have hy := Primrec.nat_mod.comp Primrec.snd (houtB.comp Primrec.fst)
    have hwIdx := Primrec.nat_div.comp hx (hp12.comp Primrec.fst)
    have hz12 := Primrec.nat_mod.comp hx (hp12.comp Primrec.fst)
    have hz1 := Primrec.nat_div.comp hz12 (hp2.comp Primrec.fst)
    have hw := primrec_list_getD (hwins.comp Primrec.fst) hwIdx (Primrec.const (0, 0, 0, 0))
    have hq := Primrec.nat_div.comp hy (hhp1.comp Primrec.fst)
    have hfp := Primrec.nat_mod.comp hy (hhp1.comp Primrec.fst)
    have hfCode := Primrec.nat_div.comp hfp (hp1.comp Primrec.fst)
    have hp := Primrec.nat_mod.comp hfp (hp1.comp Primrec.fst)
    have hwaA := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw))
    have hfa := Primrec.nat_mod.comp
      (Primrec.nat_div.comp hfCode (primrec_nat_pow.comp (hp1.comp Primrec.fst) hwaA))
      (hp1.comp Primrec.fst)
    have hcond : PrimrecPred (fun p : S × ℕ =>
        let t := p.1; let k := p.2
        let p1 := 2 ^ t.2.2.1; let p2 := 2 ^ t.2.2.2; let h1 := p1 ^ t.1.2.2.1
        let outB := t.1.1 * (h1 * p1)
        let x := k / outB; let y := k % outB
        let w := t.2.1.getD (x / (p1 * p2)) (0, 0, 0, 0)
        let fp := y % (h1 * p1)
        (y / (h1 * p1) = w.1) ∧
          (padEqXor t.2.2.1 (fp % p1) ((x % (p1 * p2)) / p2)
            ((fp / p1) / p1 ^ w.2.2.1 % p1) = true)) :=
      (Primrec.eq.comp hq (Primrec.fst.comp hw)).and
        (Primrec.eq.comp
          (primrec_padEqXor.comp ((hb1.comp Primrec.fst).pair (hp.pair (hz1.pair hfa))))
          (Primrec.const true))
    have hfn := Primrec.ite hcond
      ((Primrec.const 1).pair (hh1.comp Primrec.fst)) (Primrec.const (0, 1))
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hinA houtB)) hfn.to₂
  -- Map step for lZ
  have hlZ : Primrec (fun t : S =>
      let p1 := 2 ^ t.2.2.1
      let p2 := 2 ^ t.2.2.2
      let h2 := p2 ^ t.1.2.2.2
      let inA := t.2.1.length * (p1 * p2)
      let outC := t.1.2.1 * (h2 * p2)
      (List.range (inA * outC)).map (fun k =>
        let x := k / outC
        let z := k % outC
        let wIdx := x / (p1 * p2)
        let z12 := x % (p1 * p2)
        let z2 := z12 % p2
        let w := t.2.1.getD wIdx (0, 0, 0, 0)
        let q := z / (h2 * p2)
        let fp := z % (h2 * p2)
        let fCode := fp / p2
        let p := fp % p2
        let fb := fCode / p2 ^ w.2.2.2 % p2
        if q = w.2.1 ∧ padEqXor t.2.2.2 p z2 fb then (1, h2) else (0, 1))) := by
    have hx := Primrec.nat_div.comp Primrec.snd (houtC.comp Primrec.fst)
    have hz := Primrec.nat_mod.comp Primrec.snd (houtC.comp Primrec.fst)
    have hwIdx := Primrec.nat_div.comp hx (hp12.comp Primrec.fst)
    have hz12 := Primrec.nat_mod.comp hx (hp12.comp Primrec.fst)
    have hz2 := Primrec.nat_mod.comp hz12 (hp2.comp Primrec.fst)
    have hw := primrec_list_getD (hwins.comp Primrec.fst) hwIdx (Primrec.const (0, 0, 0, 0))
    have hq := Primrec.nat_div.comp hz (hhp2.comp Primrec.fst)
    have hfp := Primrec.nat_mod.comp hz (hhp2.comp Primrec.fst)
    have hfCode := Primrec.nat_div.comp hfp (hp2.comp Primrec.fst)
    have hp := Primrec.nat_mod.comp hfp (hp2.comp Primrec.fst)
    have hwaB := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw))
    have hfb := Primrec.nat_mod.comp
      (Primrec.nat_div.comp hfCode (primrec_nat_pow.comp (hp2.comp Primrec.fst) hwaB))
      (hp2.comp Primrec.fst)
    have hcond : PrimrecPred (fun p : S × ℕ =>
        let t := p.1; let k := p.2
        let p1 := 2 ^ t.2.2.1; let p2 := 2 ^ t.2.2.2; let h2 := p2 ^ t.1.2.2.2
        let outC := t.1.2.1 * (h2 * p2)
        let x := k / outC; let z := k % outC
        let w := t.2.1.getD (x / (p1 * p2)) (0, 0, 0, 0)
        let fp := z % (h2 * p2)
        (z / (h2 * p2) = w.2.1) ∧
          (padEqXor t.2.2.2 (fp % p2) ((x % (p1 * p2)) % p2)
            ((fp / p2) / p2 ^ w.2.2.2 % p2) = true)) :=
      (Primrec.eq.comp hq (Primrec.fst.comp (Primrec.snd.comp hw))).and
        (Primrec.eq.comp
          (primrec_padEqXor.comp ((hb2.comp Primrec.fst).pair (hp.pair (hz2.pair hfb))))
          (Primrec.const true))
    have hfn := Primrec.ite hcond
      ((Primrec.const 1).pair (hh2.comp Primrec.fst)) (Primrec.const (0, 1))
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hinA houtC)) hfn.to₂
  have hcond : PrimrecPred (fun t : S => t.2.1.length = 0) :=
    Primrec.eq.comp hwlen (Primrec.const 0)
  exact Primrec.ite hcond
    (Primrec.const (1, 1, 1, [(1, 1)], [(1, 1)]))
    (hinA.pair (houtB.pair (houtC.pair (hlY.pair hlZ))))

/-! ## Section 6: Computable `chanDefs` and `benchDefs` -/

/-- Computable channel construction `chanDefs (G, uNum, uDen, gap)` in `K2.RationalDMBC`. -/
def chanDefs (p : K2.RatFreeGame × ℕ × ℕ × ℕ) : K2.RationalDMBC :=
  let G := p.1
  let uNum := p.2.1
  let uDen := p.2.2.1
  let gap := p.2.2.2
  let k := K2.BoolAndTransfer.chooseBlockSize (K2.BoolAndTransfer.distinctNumCount (toBATRatGame G)) gap
  let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
  let wins := winsList G k
  if hne : 0 < wins.length then
    let b₁₀ := Nat.clog 2 H.aA + 3
    let b₂ := Nat.clog 2 H.aB + 3
    let N := H.qA * H.qB * uNum ^ k
    let D := uDen ^ k
    let b₁ := padWidth b₁₀ b₂ k N D
    hashMaskDefsDMBC H.qA H.qB H.aA H.aB H.hqA H.hqB H.haA H.haB wins hne b₁ b₂
      (fun w hw => by
        obtain ⟨hx, hy, ha, hb, _⟩ := (winsList_mem_iff G k w).mp hw
        exact ⟨hx, hy, ha, hb⟩)
  else
    constDefsDMBC

/-- Computable nonnegative integer benchmark `benchDefs (G, uNum, uDen, gap)`. -/
def benchDefs (p : K2.RatFreeGame × ℕ × ℕ × ℕ) : ℕ :=
  let G := p.1
  let uNum := p.2.1
  let uDen := p.2.2.1
  let gap := p.2.2.2
  let k := K2.BoolAndTransfer.chooseBlockSize (K2.BoolAndTransfer.distinctNumCount (toBATRatGame G)) gap
  let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
  let wins := winsList G k
  if 0 < wins.length then
    let b₁₀ := Nat.clog 2 H.aA + 3
    let b₂ := Nat.clog 2 H.aB + 3
    let N := H.qA * H.qB * uNum ^ k
    let D := uDen ^ k
    benchNat b₁₀ b₂ k N D
  else
    gap

/-- Stage 1: precompute `(den, nums, k)` from `(RawRatFreeGame, uNum, uDen, gap)` without duplicating `k`. -/
def rawStage1 (r : RawRatFreeGame × ℕ × ℕ × ℕ) :
    (RawRatFreeGame × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) :=
  let den := commonDen r.1.2.2.2.2
  let nums := scaledNums r.1.2.2.2.2
  let k := K2.BoolAndTransfer.chooseBlockSize (dedupList nums).length r.2.2.2
  (r, (den, nums, k))

/-- Stage 2: precompute block sizes, wins, widths, and rational numerator/denominator. -/
def rawStage2 (s : (RawRatFreeGame × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ)) :
    (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ :=
  let r := s.1
  let den := s.2.1
  let nums := s.2.2.1
  let k := s.2.2.2
  let qAH := r.1.1 ^ k * den ^ k
  let qBH := r.1.2.1 ^ k
  let aAH := r.1.2.2.1 ^ k
  let aBH := r.1.2.2.2.1 ^ k
  let wins := winsListRaw r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 den nums k
  let b₁₀ := Nat.clog 2 aAH + 3
  let b₂ := Nat.clog 2 aBH + 3
  let N := qAH * qBH * r.2.1 ^ k
  let D := r.2.2.1 ^ k
  ((qAH, qBH, aAH, aBH), wins, (b₁₀, b₂, k, N, D), r.2.2.2)

/-- Primitive-recursive channel raw table from `(RawRatFreeGame, uNum, uDen, gap)`. -/
def chanRawFromRaw (r : RawRatFreeGame × ℕ × ℕ × ℕ) : RawDMBC :=
  let t := rawStage2 (rawStage1 r)
  let b₁ := padWidth t.2.2.1.1 t.2.2.1.2.1 t.2.2.1.2.2.1 t.2.2.1.2.2.2.1 t.2.2.1.2.2.2.2
  let b₂ := t.2.2.1.2.1
  hashMaskRawDMBC t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 b₁ b₂

/-- Primitive-recursive benchmark from `(RawRatFreeGame, uNum, uDen, gap)`. -/
def benchFromRaw (r : RawRatFreeGame × ℕ × ℕ × ℕ) : ℕ :=
  let t := rawStage2 (rawStage1 r)
  if 0 < t.2.1.length then
    benchNat t.2.2.1.1 t.2.2.1.2.1 t.2.2.1.2.2.1 t.2.2.1.2.2.2.1 t.2.2.1.2.2.2.2
  else
    t.2.2.2

lemma primrec_rawStage1 : Primrec rawStage1 := by
  let R := RawRatFreeGame × ℕ × ℕ × ℕ
  have hl : Primrec (fun r : R => r.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hgap : Primrec (fun r : R => r.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hden := primrec_commonDen.comp hl
  have hnums := primrec_scaledNums.comp hl
  have hk := primrec_chooseBlockSize.comp (Primrec.list_length.comp (primrec_dedupList.comp hnums)) hgap
  exact Primrec.id.pair (hden.pair (hnums.pair hk))

lemma primrec_rawStage2 : Primrec rawStage2 := by
  let S := (RawRatFreeGame × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ)
  have hr : Primrec (fun s : S => s.1) := Primrec.fst
  have hqA : Primrec (fun s : S => s.1.1.1) := Primrec.fst.comp (Primrec.fst.comp hr)
  have hqB : Primrec (fun s : S => s.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hr))
  have haA : Primrec (fun s : S => s.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hr)))
  have haB : Primrec (fun s : S => s.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hr))))
  have huN : Primrec (fun s : S => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hr)
  have huD : Primrec (fun s : S => s.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  have hgap : Primrec (fun s : S => s.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  have hden : Primrec (fun s : S => s.2.1) := Primrec.fst.comp Primrec.snd
  have hnums : Primrec (fun s : S => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun s : S => s.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hqAH := Primrec.nat_mul.comp (primrec_nat_pow.comp hqA hk) (primrec_nat_pow.comp hden hk)
  have hqBH := primrec_nat_pow.comp hqB hk
  have haAH := primrec_nat_pow.comp haA hk
  have haBH := primrec_nat_pow.comp haB hk
  have hwins := primrec_winsListRaw.comp
    ((hqA.pair (hqB.pair (haA.pair (haB.pair hden)))).pair (hnums.pair hk))
  have hb10 := Primrec.nat_add.comp (primrec_nat_clog2.comp haAH) (Primrec.const 3)
  have hb2 := Primrec.nat_add.comp (primrec_nat_clog2.comp haBH) (Primrec.const 3)
  have hN := Primrec.nat_mul.comp (Primrec.nat_mul.comp hqAH hqBH) (primrec_nat_pow.comp huN hk)
  have hD := primrec_nat_pow.comp huD hk
  exact (hqAH.pair (hqBH.pair (haAH.pair haBH))).pair
    (hwins.pair ((hb10.pair (hb2.pair (hk.pair (hN.pair hD)))).pair hgap))

lemma primrec_chanRawFromRaw : Primrec chanRawFromRaw := by
  let T := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  have hst : Primrec (fun r : RawRatFreeGame × ℕ × ℕ × ℕ => rawStage2 (rawStage1 r)) :=
    primrec_rawStage2.comp primrec_rawStage1
  have hfin : Primrec (fun t : T =>
      hashMaskRawDMBC t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1
        (padWidth t.2.2.1.1 t.2.2.1.2.1 t.2.2.1.2.2.1 t.2.2.1.2.2.2.1 t.2.2.1.2.2.2.2)
        t.2.2.1.2.1) := by
    have h1 : Primrec (fun t : T => t.1) := Primrec.fst
    have hwins : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
    have hp : Primrec (fun t : T => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hb1 := primrec_padWidth.comp hp
    have hb2 : Primrec (fun t : T => t.2.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hp)
    exact primrec_hashMaskRawDMBC.comp (h1.pair (hwins.pair (hb1.pair hb2)))
  exact hfin.comp hst

lemma primrec_benchFromRaw : Primrec benchFromRaw := by
  let T := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  have hst : Primrec (fun r : RawRatFreeGame × ℕ × ℕ × ℕ => rawStage2 (rawStage1 r)) :=
    primrec_rawStage2.comp primrec_rawStage1
  have hfin : Primrec (fun t : T =>
      if 0 < t.2.1.length then
        benchNat t.2.2.1.1 t.2.2.1.2.1 t.2.2.1.2.2.1 t.2.2.1.2.2.2.1 t.2.2.1.2.2.2.2
      else
        t.2.2.2) := by
    have hwins : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
    have hp : Primrec (fun t : T => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hgap : Primrec (fun t : T => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hcond : PrimrecPred (fun t : T => 0 < t.2.1.length) :=
      Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp hwins)
    exact Primrec.ite hcond (primrec_benchNat.comp hp) hgap
  exact hfin.comp hst

theorem computable_chanDefs : Computable chanDefs := by
  rw [K2.RationalDMBC.computable_iff]
  have hcomp : Primrec (fun p : K2.RatFreeGame × ℕ × ℕ × ℕ => chanRawFromRaw (p.1.toRaw, p.2)) :=
    primrec_chanRawFromRaw.comp ((primrec_ratFreeGame_toRaw.comp Primrec.fst).pair Primrec.snd)
  refine hcomp.to_comp.of_eq fun p => ?_
  unfold chanDefs chanRawFromRaw rawStage2 rawStage1
  dsimp only
  rw [← distinctNumCount_toBATRatGame_eq p.1]
  set k := K2.BoolAndTransfer.chooseBlockSize
    (K2.BoolAndTransfer.distinctNumCount (toBATRatGame p.1)) p.2.2.2
  have hqA0 : p.1.toRaw.1 = p.1.qA := rfl
  have hqB0 : p.1.toRaw.2.1 = p.1.qB := rfl
  have haA0 : p.1.toRaw.2.2.1 = p.1.aA := rfl
  have haB0 : p.1.toRaw.2.2.2.1 = p.1.aB := rfl
  simp only [hqA0, hqB0, haA0, haB0]
  change hashMaskRawDMBC _ _ _ _ (winsList p.1 k) _ _ = _
  by_cases hne : 0 < (winsList p.1 k).length
  · rw [dite_eq_left hne]
    exact (hashMaskDefsDMBC_toRaw _ _ _ _ _ _ _ _ _ hne _ _ _).symm
  · rw [dite_eq_right hne, constDefsDMBC_toRaw]
    have hlen0 : (winsList p.1 k).length = 0 := by omega
    unfold hashMaskRawDMBC
    rw [ite_eq_left hlen0]

theorem computable_benchDefs : Computable benchDefs := by
  have hcomp : Primrec (fun p : K2.RatFreeGame × ℕ × ℕ × ℕ => benchFromRaw (p.1.toRaw, p.2)) :=
    primrec_benchFromRaw.comp ((primrec_ratFreeGame_toRaw.comp Primrec.fst).pair Primrec.snd)
  refine hcomp.to_comp.of_eq fun p => ?_
  unfold benchDefs benchFromRaw rawStage2 rawStage1
  dsimp only
  rw [← distinctNumCount_toBATRatGame_eq p.1]
  rfl

#print axioms ratVal_toBATRatGame_eq
#print axioms computable_chanDefs
#print axioms computable_benchDefs

end K2.TransferBridge
