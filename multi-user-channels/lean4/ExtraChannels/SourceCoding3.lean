module

public import K2.ZPCtoFA
public import IC.FourColor
public import IC.Registry
public import Relay.Defs
public import ExtraChannels.SourceCoding3Effective

/-!
# Uncomputability of the three-encoder minimum sum rate

Even restricted to feasible binary losses at target zero, no single
algorithm approximates the operational sum rate to any fixed additive
accuracy. The same reduction works for exact, all-words validity.
Both minima are unchanged if codes are required at every sufficiently
large blocklength, with rate slack and, only in the first case, loss slack.
The program formulation requires termination only on the promised tables,
whether given as equiprobable tickets or as explicit rational masses.
The canonical interface uses Mathlib's `Encodable ℚ` for probabilities,
distortion entries and returned estimates.
The latter determine both operational rates independently of the choice
of tickets and of the names of the observation and reproduction symbols.
One program takes the grouping factor and the input machine and prints
the rational table, rate benchmark and reciprocal distortion threshold.
The positive masses are all equal and dyadic. Below the threshold the gap
persists, even if an estimator is queried only at positive targets.
-/

@[expose] public section
noncomputable section
namespace ExtraChannels

open IC (ICRat)
open Nat.Partrec (Code)
open scoped BigOperators Classical

namespace DistSource3

def NoProgram (rate : DistSource3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Nat.Partrec.Code, ∀ (W : DistSource3) (t : Raw),
    W.Binary → W.Feasible → W.Presents t →
    ∃ q : ICRat, Encodable.encode q ∈ p.eval (Encodable.encode t) ∧ |q.toReal - rate W| ≤ ε

def Uncomputable (rate : DistSource3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : Raw → ICRat, Computable f ∧
    ∀ (W : DistSource3) (t : Raw), W.Binary → W.Feasible → W.Presents t →
      |(f t).toReal - rate W| ≤ ε

theorem NoProgram.uncomputable {rate : DistSource3 → ℝ} (h : NoProgram rate) :
    Uncomputable rate := by
  intro ε hε
  rintro ⟨f,hf,ha⟩
  obtain ⟨p,hp⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact h ε hε ⟨p,fun W t hb hfe ht => ⟨f t,by rw [hp]; simp,ha W t hb hfe ht⟩⟩

section Law
open Finset

theorem mass_nonneg (W : DistSource3) (a : W.S₁) (b : W.S₂) (c : W.S₃) :
    0 ≤ W.mass a b c := by unfold mass; positivity

theorem mass_total (W : DistSource3) [Fintype W.S₁] [Fintype W.S₂] [Fintype W.S₃] :
    ∑ a, ∑ b, ∑ c, W.mass a b c = 1 := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := fun x => (W.obs₁ x, W.obs₂ x, W.obs₃ x)) (fun _ _ => mem_univ _)
  simp only [card_univ, Fintype.sum_prod_type, Prod.mk.injEq] at h
  simp only [mass, ← sum_div, ← Nat.cast_sum]
  rw [← h, div_self (by positivity)]

section Joint

variable {A B C Y : Type} [Fintype A] [Fintype B] [Fintype C] [Finite Y]
  (p : A × B × C → ℚ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
  (d : A → B → C → Y → ℚ) (hd : ∀ a b c y, 0 ≤ d a b c y)

def jointMultiplicity (x : A × B × C) : ℕ :=
  (p x).num.natAbs * ((∏ z, (p z).den) / (p x).den)

include hp in
theorem jointMultiplicity_eq (x : A × B × C) :
    (jointMultiplicity p x : ℚ) = p x * ↑(∏ z, (p z).den) := by
  have h := dvd_prod_of_mem (fun z => (p z).den) (mem_univ x)
  rw [jointMultiplicity, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr (hp x)),
    ← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]

include hp hs in
theorem card_deck :
    Fintype.card (Σ x, Fin (jointMultiplicity p x)) = ∏ z, (p z).den := by
  apply Nat.cast_injective (R := ℚ)
  simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, jointMultiplicity_eq p hp,
    ← sum_mul, hs, one_mul]

/-- Realize a joint rational PMF without any independence assumption between
the three observations. Zero-mass triples receive no tickets. -/
def ofJoint : DistSource3 where
  Ω := Σ x, Fin (jointMultiplicity p x)
  S₁ := A
  S₂ := B
  S₃ := C
  Out := Y
  inhabitedSamples := Fintype.card_pos_iff.mp (by
    rw [card_deck p hp hs]
    exact prod_pos fun _ _ => Rat.den_pos _)
  obs₁ x := x.1.1
  obs₂ x := x.1.2.1
  obs₃ x := x.1.2.2
  d := d
  nonneg := hd

theorem ofJoint_mass (a : A) (b : B) (c : C) :
    (ofJoint p hp hs d hd).mass a b c = p (a,b,c) := by
  have key (z : A × B × C) : (z.1 = a ∧ z.2.1 = b ∧ z.2.2 = c) ↔ z = (a,b,c) := by
    rcases z with ⟨i,j,k⟩
    simp
  have hc : #{x : Σ z, Fin (jointMultiplicity p z) | x.1.1 = a ∧ x.1.2.1 = b ∧ x.1.2.2 = c} =
      jointMultiplicity p (a,b,c) := by
    rw [card_filter, Fintype.sum_sigma]
    simp [key]
  have h : (↑(∏ z, (p z).den) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_pos fun _ _ => Rat.den_pos _).ne'
  refine (congrArg₂ (fun x y : ℕ => (x : ℚ) / y) hc (card_deck p hp hs)).trans ?_
  rw [jointMultiplicity_eq p hp, mul_div_cancel_right₀ _ h]

end Joint

def FlatDyadic (W : DistSource3) : Prop :=
  ∃ e : ℕ, ∀ a b c, W.mass a b c = 0 ∨ W.mass a b c = 1 / (2 : ℚ) ^ e

theorem flatDyadic_of_injective (W : DistSource3) {e : ℕ} (hc : Fintype.card W.Ω = 2 ^ e)
    (hi : Function.Injective fun x => (W.obs₁ x, W.obs₂ x, W.obs₃ x)) : W.FlatDyadic := by
  refine ⟨e,fun a b c => ?_⟩
  let S := univ.filter fun x => W.obs₁ x = a ∧ W.obs₂ x = b ∧ W.obs₃ x = c
  have h (x) (hx : x ∈ S) : (W.obs₁ x,W.obs₂ x,W.obs₃ x) = (a,b,c) := by
    simpa only [Prod.mk.injEq] using (mem_filter.mp hx).2
  have hs : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => hi ((h x hx).trans (h y hy).symm)
  change (S.card : ℚ) / Fintype.card W.Ω = 0 ∨ (S.card : ℚ) / Fintype.card W.Ω = _
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h₀ | h₁
  · left; simp [h₀]
  · right; simp [h₁,hc]

/-- Counting equiprobable ticket words gives exactly the product of the
one-letter rational masses, even when several tickets have the same triple. -/
theorem iid_mass (W : DistSource3) {n : ℕ} (a : Fin n → W.S₁) (b : Fin n → W.S₂)
    (c : Fin n → W.S₃) :
    (#{x : Fin n → W.Ω | ∀ i, W.obs₁ (x i) = a i ∧ W.obs₂ (x i) = b i ∧
      W.obs₃ (x i) = c i} : ℚ) / Fintype.card (Fin n → W.Ω) = ∏ i, W.mass (a i) (b i) (c i) := by
  let S (i) := univ.filter fun x => W.obs₁ x = a i ∧ W.obs₂ x = b i ∧ W.obs₃ x = c i
  have he : univ.filter (fun x : Fin n → W.Ω => ∀ i, W.obs₁ (x i) = a i ∧
      W.obs₂ (x i) = b i ∧ W.obs₃ (x i) = c i) = Fintype.piFinset S := by
    ext x
    simp [S, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_pi_const]
  simp only [S, mass, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]

/-- The ticket expectation is precisely the i.i.d. product-law sum over the
three observed words, with each encoder applied only to its own word. -/
theorem Code.distortion_eq_iid {W : DistSource3} [Fintype W.S₁] [Fintype W.S₂] [Fintype W.S₃]
    {n : ℕ} {I J K : Type} (C : W.Code n I J K) :
    C.distortion =
      ∑ a : Fin n → W.S₁, ∑ b : Fin n → W.S₂, ∑ c : Fin n → W.S₃,
        ((∏ i, W.mass (a i) (b i) (c i) : ℚ) : ℝ) *
          𝔼 i, (W.d (a i) (b i) (c i) (C.dec (C.enc₁ a) (C.enc₂ b) (C.enc₃ c) i) : ℝ) := by
  let obs (x : Fin n → W.Ω) := (W.obs₁ ∘ x, W.obs₂ ∘ x, W.obs₃ ∘ x)
  let cost (s : (Fin n → W.S₁) × (Fin n → W.S₂) × (Fin n → W.S₃)) :=
    𝔼 i, (W.d (s.1 i) (s.2.1 i) (s.2.2 i)
      (C.dec (C.enc₁ s.1) (C.enc₂ s.2.1) (C.enc₃ s.2.2) i) : ℝ)
  have fiber (s) : (∑ x ∈ univ.filter (fun x => obs x = s), cost (obs x)) =
      (#{x | obs x = s} : ℝ) * cost s := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg cost (mem_filter.mp hx).2
  change (𝔼 x, cost (obs x)) = _
  rw [Fintype.expect_eq_sum_div_card, ← sum_fiberwise univ obs]
  simp only [fiber, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← W.iid_mass, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div]
  simp only [obs, cost, Prod.mk.injEq, funext_iff, Function.comp_apply, forall_and]

theorem Code.distortion_eq_zero_iff {W : DistSource3} {n : ℕ} {I J K : Type}
    (C : W.Code n I J K) : C.distortion = 0 ↔ C.ZeroDistortion := by
  have h (x : Fin n → W.Ω) (i : Fin n) (_ : i ∈ univ) :
      0 ≤ (W.loss (x i) (C.reconstruct x i) : ℝ) := Rat.cast_nonneg.mpr (W.nonneg ..)
  rw [Code.distortion, expect_eq_zero_iff_of_nonneg (fun x _ => expect_nonneg (h x))]
  simp only [mem_univ, forall_const, expect_eq_zero_iff_of_nonneg (h _),
    Rat.cast_eq_zero, Code.ZeroDistortion]

theorem has_presentation (W : DistSource3) : ∃ t, W.Presents t := by
  let e (A : Type) [Finite A] := @Fintype.equivFin A (Fintype.ofFinite A)
  let name (A : Type) [Finite A] := Fin.val ∘ e A
  have inj (A : Type) [Finite A] : Function.Injective (name A) :=
    Fin.val_injective.comp (e A).injective
  let _ := Fintype.ofFinite W.Out
  exact ⟨_, name _, name _, name _, univ.toList, univ.toList, inj _, inj _, inj _,
    nodup_toList _, by simp, nodup_toList _, by simp, rfl⟩

end Law

section Length
open Finset

def AllLengths (W : DistSource3) (D R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N > 0, ∀ n ≥ N, W.AchievableAt n (D + ε) (R + ε)

def ZeroAllLengths (W : DistSource3) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N > 0, ∀ n ≥ N, W.PerfectAt n (R + ε)

variable {W : DistSource3} {D R : ℝ}

theorem achievable_iff_all_lengths : W.Achievable D R ↔ W.AllLengths D R := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun ε hε => ?_⟩
    obtain ⟨n,I,J,K,i,j,k,C,_,hn,hb,hd⟩ := h (ε/2) (half_pos hε) 0
    have hc : W.AchievableAt n (D + ε) (R + ε/2) :=
      ⟨I,J,K,i,j,k,C,hb,hd.trans (by linarith)⟩
    exact hc.eventually hn (by positivity) (by linarith)
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun ε hε m => ?_⟩
    obtain ⟨N,hN,hs⟩ := h ε hε
    obtain ⟨I,J,K,i,j,k,C,hb,hd⟩ := hs (max N m) (le_max_left ..)
    exact ⟨_,I,J,K,i,j,k,C,le_max_right ..,hN.trans_le (le_max_left ..),hb,hd⟩

theorem minSumRate_isLeast_all_lengths (h : ∃ r, W.Achievable D r) :
    IsLeast {r | W.AllLengths D r} (W.minSumRate D) := by
  have hne : {r | W.Achievable D r}.Nonempty := h
  refine ⟨achievable_iff_all_lengths.mp ⟨le_csInf hne (fun _ hr => hr.1),?_⟩,
    fun _ hr => W.minSumRate_le (achievable_iff_all_lengths.mpr hr)⟩
  intro ε hε N
  obtain ⟨r,hr,hs⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨n,I,J,K,i,j,k,C,hN,hn,hb,hd⟩ := hr.2 (ε/2) (half_pos hε) N
  change r < W.minSumRate D + ε / 2 at hs
  exact ⟨n,I,J,K,i,j,k,C,hN,hn,hb.trans (mul_le_mul_of_nonneg_left (by linarith)
    (Nat.cast_nonneg _)),hd.trans (by linarith)⟩

theorem zeroSumRate_isLeast_all_lengths (hf : W.Feasible) :
    IsLeast {r | W.ZeroAllLengths r} W.zeroSumRate := by
  obtain ⟨r,_,hz⟩ := W.nonempty hf
  have hne : W.zeroRates.Nonempty := ⟨r,hz⟩
  refine ⟨⟨le_csInf hne (fun _ h => h.1),fun ε hε => ?_⟩,fun s hs => ?_⟩
  · obtain ⟨s,⟨hs,n,I,J,K,i,j,k,C,hn,hb,hc⟩,hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    have h : W.AchievableAt n 0 s := ⟨I,J,K,i,j,k,C,hb,(C.distortion_eq_zero hc).le⟩
    obtain ⟨N,hN,hm⟩ := h.eventually hn hs hlt
    refine ⟨N,hN,fun m hm' => ?_⟩
    obtain ⟨A,B,E,a,b,e,F,hb',hd⟩ := hm m hm'
    have h₀ : 0 ≤ F.distortion :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => Rat.cast_nonneg.mpr (W.nonneg ..)
    exact ⟨A,B,E,a,b,e,F,hb',F.distortion_eq_zero_iff.mp (le_antisymm hd h₀)⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N,hN,hm⟩ := hs.2 ε hε
    obtain ⟨I,J,K,i,j,k,C,hb,hc⟩ := hm N le_rfl
    exact csInf_le ⟨0,fun _ h => h.1⟩
      ⟨add_nonneg hs.1 hε.le,N,I,J,K,i,j,k,C,hN,hb,hc⟩

end Length

section RationalTables
open Finset Primrec

/-- One row per positive-mass triple, with its probability and the losses
in a common reproduction order. Each rational is a numerator-denominator pair. -/
abbrev RationalTable := List ((ℕ × ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ))

def PresentsRational (W : DistSource3) (t : RationalTable) : Prop :=
  ∃ (a : W.S₁ → ℕ) (b : W.S₂ → ℕ) (c : W.S₃ → ℕ) (ys : List W.Out),
    Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
    ys.Nodup ∧ (∀ y, y ∈ ys) ∧ (t.map Prod.fst).Nodup ∧
    (∀ i j k, 0 < W.mass i j k → (a i, b j, c k) ∈ t.map Prod.fst) ∧
    ∀ r ∈ t, ∃ i j k, r.1 = (a i, b j, c k) ∧ 0 < r.2.1.1 ∧ 0 < r.2.1.2 ∧
      (r.2.1.1 : ℚ) / r.2.1.2 = W.mass i j k ∧
      r.2.2 = ys.map fun y => ((W.d i j k y).num.natAbs, (W.d i j k y).den)

def rationalize (t : Raw) : RationalTable :=
  t.dedup.map fun r => (r.1, (t.count r, t.length), r.2)

private theorem pr_count {A : Type} [Primcodable A] [BEq A] [LawfulBEq A] :
    Primrec₂ fun (l : List A) (a : A) => l.count a := by
  let step (p : List A × A) (q : A × ℕ) := if q.1 = p.2 then q.2 + 1 else q.2
  have hs : Primrec₂ step := (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
    (succ.comp (snd.comp snd)) (snd.comp snd)).to₂
  change Primrec fun p : List A × A => p.1.count p.2
  refine (list_foldr fst (const 0) hs).of_eq ?_
  rintro ⟨l,a⟩
  change l.foldr (fun x n => if x = a then n + 1 else n) 0 = l.count a
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : x = a <;> simp [ih, h]

private theorem pr_dedup {A : Type} [Primcodable A] [DecidableEq A] :
    Primrec (List.dedup (α := A)) := by
  let step (_ : List A) (p : A × List A) :=
    if 0 < p.2.count p.1 then p.2 else p.1 :: p.2
  have hs : Primrec₂ step := (Primrec.ite (nat_lt.comp (const 0)
    (pr_count.comp (snd.comp snd) (fst.comp snd))) (snd.comp snd)
    (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂
  refine (list_foldr Primrec.id (const []) hs).of_eq fun l => ?_
  change l.foldr (fun x s => if 0 < s.count x then s else x :: s) [] = l.dedup
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ih]
    simp only [List.count_pos_iff, List.mem_dedup, List.dedup_cons]

theorem pr_rationalize : Primrec rationalize :=
  list_map pr_dedup ((fst.comp snd).pair
    (((pr_count.comp fst snd).pair (list_length.comp fst)).pair (snd.comp snd))).to₂

/-- Equal observation triples necessarily have equal loss rows: the decoder
is scored on the three observations, never on the hidden ticket number. -/
theorem Presents.rational {W : DistSource3} {t : Raw} (ht : W.Presents t) :
    W.PresentsRational (rationalize t) := by
  obtain ⟨a,b,c,xs,ys,ha,hb,hc,hxs,hX,hys,hY,rfl⟩ := ht
  let row (x : W.Ω) := ((a (W.obs₁ x), b (W.obs₂ x), c (W.obs₃ x)),
    ys.map fun y => ((W.loss x y).num.natAbs, (W.loss x y).den))
  let rows := xs.map row
  have obs (x y) : (row x).1 = (row y).1 ↔
      W.obs₁ x = W.obs₁ y ∧ W.obs₂ x = W.obs₂ y ∧ W.obs₃ x = W.obs₃ y := by
    simp only [row, Prod.mk.injEq, ha.eq_iff, hb.eq_iff, hc.eq_iff]
  have same (x y) : row x = row y ↔
      W.obs₁ x = W.obs₁ y ∧ W.obs₂ x = W.obs₂ y ∧ W.obs₃ x = W.obs₃ y := by
    refine ⟨fun h => (obs x y).mp (congrArg Prod.fst h), ?_⟩
    rintro ⟨h₁,h₂,h₃⟩
    simp only [row, loss, h₁, h₂, h₃]
  have hmem (r) : r ∈ rows.dedup ↔ ∃ x, row x = r := by
    simp [rows, List.mem_map, hX]
  have hcount (x) : rows.count (row x) = #{u | W.obs₁ u = W.obs₁ x ∧
      W.obs₂ u = W.obs₂ x ∧ W.obs₃ u = W.obs₃ x} := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hxs.filter _), List.toFinset_filter]
    congr 1
    ext u
    simp [hX, same]
  have hlen : rows.length = Fintype.card W.Ω := by
    have hx : xs.toFinset = univ := by ext; simp [hX]
    rw [List.length_map, ← List.toFinset_card_of_nodup hxs, hx, card_univ]
  change W.PresentsRational (rationalize rows)
  refine ⟨a,b,c,ys,ha,hb,hc,hys,hY,?_,?_,?_⟩
  · rw [rationalize, List.map_map]
    refine rows.nodup_dedup.map_on ?_
    intro r hr s hs he
    obtain ⟨x,rfl⟩ := (hmem r).mp hr
    obtain ⟨y,rfl⟩ := (hmem s).mp hs
    exact (same x y).mpr ((obs x y).mp he)
  · intro i j k h
    have hp : 0 < #{x | W.obs₁ x = i ∧ W.obs₂ x = j ∧ W.obs₃ x = k} := by
      by_contra! he
      simp [mass, Nat.eq_zero_of_le_zero he] at h
    obtain ⟨x,hx⟩ := card_pos.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hx).2
    rw [rationalize, List.map_map]
    exact List.mem_map.mpr ⟨row x, (hmem _).mpr ⟨x,rfl⟩,
      Prod.ext (congrArg a h₁) (Prod.ext (congrArg b h₂) (congrArg c h₃))⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have hp := List.count_pos_iff.mpr (List.mem_dedup.mp hr)
    obtain ⟨x,rfl⟩ := (hmem _).mp hr
    refine ⟨W.obs₁ x,W.obs₂ x,W.obs₃ x,rfl,hp,?_,?_,rfl⟩
    · exact hlen.symm ▸ Fintype.card_pos
    · change (rows.count (row x) : ℚ) / rows.length = _
      rw [hcount, hlen]
      rfl

section Invariance
variable {t : RationalTable} {W V : DistSource3}

private theorem PresentsRational.index (ht : W.PresentsRational t) :
    ∃ (a : W.S₁ → ℕ) (b : W.S₂ → ℕ) (c : W.S₃ → ℕ) (ys : List W.Out)
      (r : W.Ω → ↥t.toFinset),
      Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      (∀ y, y ∈ ys) ∧
      (∀ x, (r x).val.1 = (a (W.obs₁ x), b (W.obs₂ x), c (W.obs₃ x)) ∧
        (r x).val.2.2 = ys.map fun y => ((W.loss x y).num.natAbs, (W.loss x y).den)) ∧
      ∀ z, z.val.2.2.length = ys.length ∧
        (#{x | r x = z} : ℚ) / Fintype.card W.Ω = (z.val.2.1.1 : ℚ) / z.val.2.1.2 := by
  obtain ⟨a,b,c,ys,ha,hb,hc,_,hy,hn,hcover,hrows⟩ := ht
  have hp (x : W.Ω) : 0 < W.mass (W.obs₁ x) (W.obs₂ x) (W.obs₃ x) :=
    div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,by simp⟩)) (by positivity)
  choose row hmem hkey using fun x => List.mem_map.mp (hcover _ _ _ (hp x))
  let r (x : W.Ω) : ↥t.toFinset := ⟨row x,List.mem_toFinset.mpr (hmem x)⟩
  have inj : Function.Injective (fun z : ↥t.toFinset => z.val.1) := fun u v e =>
    Subtype.ext (List.inj_on_of_nodup_map hn (List.mem_toFinset.mp u.property)
      (List.mem_toFinset.mp v.property) e)
  refine ⟨a,b,c,ys,r,ha,hb,hc,hy,fun x => ⟨hkey x,?_⟩,fun z => ?_⟩
  · obtain ⟨i,j,k,he,_,_,_,hl⟩ := hrows _ (hmem x)
    obtain ⟨rfl,rfl,rfl⟩ := (show i = W.obs₁ x ∧ j = W.obs₂ x ∧ k = W.obs₃ x by
      simpa only [Prod.mk.injEq,ha.eq_iff,hb.eq_iff,hc.eq_iff] using he.symm.trans (hkey x))
    exact hl
  · obtain ⟨i,j,k,he,_,_,hm,hl⟩ := hrows _ (List.mem_toFinset.mp z.property)
    refine ⟨by rw [hl,List.length_map],?_⟩
    have eq (x) : r x = z ↔ W.obs₁ x = i ∧ W.obs₂ x = j ∧ W.obs₃ x = k := by
      rw [← inj.eq_iff]
      change (row x).1 = z.val.1 ↔ _
      simp only [hkey x,he,Prod.mk.injEq,ha.eq_iff,hb.eq_iff,hc.eq_iff]
    simp only [eq, hm, mass]

/-- The two decks need not have equal sizes. On their product the same
row has equal multiplicity on either side, so a permutation couples the
two draws. Applying it independently at every time couples whole words. -/
private theorem match_words {X Y R : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq R] (r : X → R) (s : Y → R)
    (hm : ∀ z, (#{x | r x = z} : ℚ) / Fintype.card X =
      (#{y | s y = z} : ℚ) / Fintype.card Y)
    {n : ℕ} (f : (Fin n → X) → ℝ) (g : (Fin n → Y) → ℝ)
    (h : ∀ x y, (∀ i, r (x i) = s (y i)) → f x = g y) :
    (𝔼 x, f x) = 𝔼 y, g y := by
  let a (p : X × Y) := r p.1
  let b (p : X × Y) := s p.2
  have card (z) : Fintype.card {p // a p = z} = Fintype.card {p // b p = z} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,← univ_product_univ,
      filter_product_left (fun x => r x = z),filter_product_right (fun y => s y = z),
      card_product,card_product,card_univ,card_univ,mul_comm (Fintype.card X)]
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp (hm z)
  let e := ((Equiv.sigmaFiberEquiv a).symm.trans
    (Equiv.sigmaCongrRight fun z => Fintype.equivOfCardEq (card z))).trans
    (Equiv.sigmaFiberEquiv b)
  have he (p : X × Y) : r p.1 = s (e p).2 :=
    ((Fintype.equivOfCardEq (card (a p))) ⟨p,rfl⟩).property.symm
  let split := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)
  let ew := (split.symm.trans (Equiv.piCongrRight fun _ => e)).trans split
  have hi := Fintype.expect_equiv ew (fun x => f x.1) (fun y => g y.2)
    fun x => h _ _ fun i => he (x.1 i,x.2 i)
  simpa only [← univ_product_univ,expect_product,Fintype.expect_const] using hi

/-- Reproduce any code at the same blocklength and the same three message
sizes. Each encoder translates only its own observation names. -/
theorem PresentsRational.transfer (hw : W.PresentsRational t) (hv : V.PresentsRational t)
    {n : ℕ} {I J K : Type} (C : W.Code n I J K) :
    ∃ C' : V.Code n I J K, C'.distortion = C.distortion := by
  obtain ⟨a,b,c,ys,r,ha,hb,hc,hy,hr,hm⟩ := hw.index
  obtain ⟨a',b',c',zs,s,_,_,_,_,hs,hm'⟩ := hv.index
  let _ : Nonempty W.S₁ := Nonempty.map W.obs₁ inferInstance
  let _ : Nonempty W.S₂ := Nonempty.map W.obs₂ inferInstance
  let _ : Nonempty W.S₃ := Nonempty.map W.obs₃ inferInstance
  let u := Function.invFun a ∘ a'
  let v := Function.invFun b ∘ b'
  let w := Function.invFun c ∘ c'
  let z := r (Classical.arbitrary W.Ω)
  have len : ys.length = zs.length := (hm z).1.symm.trans (hm' z).1
  choose idx hidx using fun y => List.mem_iff_get.mp (hy y)
  let out (y : W.Out) := zs.get ((idx y).cast len)
  have loss_eq (x y) (e : r x = s y) (o : W.Out) : W.loss x o = V.loss y (out o) := by
    have hl := (hr x).2.symm.trans ((congrArg (fun j => j.val.2.2) e).trans (hs y).2)
    have he := congrArg (fun l : List (ℕ × ℕ) => l[(idx o).val]?) hl
    have ho : ys[(idx o).val] = o := hidx o
    have hi : (idx o).val < zs.length := len ▸ (idx o).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem (idx o).isLt,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq,ho] at he
    have decode (q : ℚ) (hq : 0 ≤ q) : (q.num.natAbs : ℚ) / q.den = q := by
      rw [Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hq),Rat.num_div_den]
    have hh := congrArg (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) he
    exact (decode _ (W.nonneg ..)).symm.trans (hh.trans (decode _ (V.nonneg ..)))
  let C' : V.Code n I J K :=
    ⟨fun x => C.enc₁ (u ∘ x),fun x => C.enc₂ (v ∘ x),fun x => C.enc₃ (w ∘ x),
      fun i j k => out ∘ C.dec i j k⟩
  refine ⟨C',Eq.symm (match_words r s (fun l => (hm l).2.trans (hm' l).2.symm) _ _ ?_)⟩
  intro x y he
  have key (i) := (hs (y i)).1.symm.trans
    ((congrArg (fun j => j.val.1) (he i).symm).trans (hr (x i)).1)
  have h₁ : u ∘ (V.obs₁ ∘ y) = W.obs₁ ∘ x := funext fun i =>
    (congrArg (Function.invFun a) (Prod.mk.inj (key i)).1).trans (Function.leftInverse_invFun ha _)
  have h₂ : v ∘ (V.obs₂ ∘ y) = W.obs₂ ∘ x := funext fun i =>
    (congrArg (Function.invFun b) (Prod.mk.inj (Prod.mk.inj (key i)).2).1).trans
      (Function.leftInverse_invFun hb _)
  have h₃ : w ∘ (V.obs₃ ∘ y) = W.obs₃ ∘ x := funext fun i =>
    (congrArg (Function.invFun c) (Prod.mk.inj (Prod.mk.inj (key i)).2).2).trans
      (Function.leftInverse_invFun hc _)
  have hd : C'.reconstruct y = out ∘ C.reconstruct x := by
    simp only [C',Code.reconstruct,h₁,h₂,h₃]
  rw [hd]
  exact expect_congr rfl fun i _ => congrArg Rat.cast (loss_eq _ _ (he i) _)

def RationalTable.minSumRate (t : RationalTable) (D : ℝ) : ℝ :=
  sInf {R | ∃ W : DistSource3, W.PresentsRational t ∧ W.Achievable D R}

def RationalTable.zeroSumRate (t : RationalTable) : ℝ :=
  sInf {R | ∃ W : DistSource3, W.PresentsRational t ∧ R ∈ W.zeroRates}

/-- On a presented table the two infima are intrinsic: changing the deck
cannot lower either rate, even when the loss is not binary. -/
theorem PresentsRational.rates (ht : W.PresentsRational t) :
    (∀ D, t.minSumRate D = W.minSumRate D) ∧ t.zeroSumRate = W.zeroSumRate := by
  unfold RationalTable.minSumRate RationalTable.zeroSumRate minSumRate zeroSumRate
  constructor
  · intro D
    refine congrArg sInf (Set.ext fun R => ⟨?_,fun h => ⟨W,ht,h⟩⟩)
    rintro ⟨V,hv,hR,h⟩
    refine ⟨hR,fun ε hε N => ?_⟩
    obtain ⟨n,I,J,K,i,j,k,C,hN,hn,hr,hd⟩ := h ε hε N
    obtain ⟨C',he⟩ := hv.transfer ht C
    exact ⟨n,I,J,K,i,j,k,C',hN,hn,hr,he.trans_le hd⟩
  · refine congrArg sInf (Set.ext fun R => ⟨?_,fun h => ⟨W,ht,h⟩⟩)
    rintro ⟨V,hv,hR,n,I,J,K,i,j,k,C,hn,hr,hz⟩
    obtain ⟨C',he⟩ := hv.transfer ht C
    exact ⟨hR,n,I,J,K,i,j,k,C',hn,hr,C'.distortion_eq_zero_iff.mp
      (he.trans (C.distortion_eq_zero hz))⟩

end Invariance

/-- One row per supported triple with its mass and distortion vector.
The input contains no ticket counts, block parameters or benchmark. -/
abbrev CanonicalTable := List ((ℕ × ℕ × ℕ) × ℚ × List ℚ)

def RationalTable.canonical (t : RationalTable) : CanonicalTable :=
  t.map fun r => (r.1, (r.2.1.1 : ℚ) / r.2.1.2, r.2.2.map fun p => (p.1 : ℚ) / p.2)

def PresentsCanonical (W : DistSource3) (t : CanonicalTable) : Prop :=
  ∃ (a : W.S₁ → ℕ) (b : W.S₂ → ℕ) (c : W.S₃ → ℕ) (ys : List W.Out),
    Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
    ys.Nodup ∧ (∀ y, y ∈ ys) ∧ (t.map Prod.fst).Nodup ∧
    ∀ r, r ∈ t ↔ ∃ i j k, 0 < W.mass i j k ∧
      r = ((a i, b j, c k), W.mass i j k, ys.map (W.d i j k))

theorem PresentsRational.canonical {W : DistSource3} {t : RationalTable}
    (ht : W.PresentsRational t) : W.PresentsCanonical t.canonical := by
  obtain ⟨a,b,c,ys,ha,hb,hc,hn,hy,hu,hp,hr⟩ := ht
  refine ⟨a,b,c,ys,ha,hb,hc,hn,hy,?_,fun r => ?_⟩
  · rw [RationalTable.canonical,List.map_map]
    exact hu
  have row (s) (hs : s ∈ t) : ∃ i j k, 0 < W.mass i j k ∧ s.1 = (a i,b j,c k) ∧
      (s.2.1.1 : ℚ) / s.2.1.2 = W.mass i j k ∧
      (s.2.2.map fun p => (p.1 : ℚ) / p.2) = ys.map (W.d i j k) := by
    obtain ⟨i,j,k,he,hn',hd,hm,hl⟩ := hr s hs
    refine ⟨i,j,k,hm ▸ div_pos (Nat.cast_pos.mpr hn') (Nat.cast_pos.mpr hd),he,hm,?_⟩
    rw [hl,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply,Nat.cast_natAbs,
      abs_of_nonneg (Rat.num_nonneg.mpr (W.nonneg i j k y)),Rat.num_div_den]
  rw [RationalTable.canonical,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨i,j,k,h,he,hm,hl⟩ := row s hs
    exact ⟨i,j,k,h,Prod.ext he (Prod.ext hm hl)⟩
  · rintro ⟨i,j,k,h,rfl⟩
    obtain ⟨s,hs,he⟩ := List.mem_map.mp (hp i j k h)
    obtain ⟨u,v,w,_,he',hm,hl⟩ := row s hs
    obtain ⟨rfl,rfl,rfl⟩ := (show u = i ∧ v = j ∧ w = k by
      simpa only [Prod.mk.injEq,ha.eq_iff,hb.eq_iff,hc.eq_iff] using he'.symm.trans he)
    exact ⟨s,hs,Prod.ext he (Prod.ext hm hl)⟩

private theorem pr_encode_map {A B : Type} [Primcodable A] [Encodable B] {f : A → B}
    (hf : Primrec fun a => Encodable.encode (f a)) :
    Primrec fun l : List A => Encodable.encode (l.map f) := by
  refine (Primrec.encode.comp (list_map .id (hf.comp₂ .right))).of_eq fun l => ?_
  dsimp only [id_eq]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Encodable.encode_list_cons, Encodable.encode_nat, ih]

theorem pr_encode_canonical : Primrec fun t : RationalTable => Encodable.encode t.canonical := by
  let val (p : ℕ × ℕ) := (p.1 : ℚ) / p.2
  have hv : Primrec fun p => Encodable.encode (val p) := by
    have h := Relay.RatRep.primrec_encode_toRat.comp
      (Relay.RatRep.primrec_mk.comp ((const false).pair (fst.pair (nat_sub.comp snd (const 1)))))
    refine (Primrec.ite (Primrec.eq.comp snd (const 0)) (const (Encodable.encode (0 : ℚ)))
      h).of_eq ?_
    rintro ⟨a, _ | b⟩ <;> simp [val, Relay.RatRep.toRat, Relay.RatRep.den]
  unfold RationalTable.canonical
  apply pr_encode_map
  exact Primrec₂.natPair.comp (Primrec.encode.comp fst) (Primrec₂.natPair.comp
    (hv.comp (fst.comp snd)) ((pr_encode_map hv).comp (snd.comp snd)))

def NoRationalPartrec (rate : DistSource3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalTable →. ICRat, Partrec f ∧
    ∀ (W : DistSource3) (t : RationalTable), W.Binary → W.Feasible → W.PresentsRational t →
      ∃ q ∈ f t, |q.toReal - rate W| ≤ ε

theorem NoProgram.rational {rate : DistSource3 → ℝ} (h : NoProgram rate) :
    NoRationalPartrec rate := by
  intro ε hε
  rintro ⟨f,hf,hs⟩
  obtain ⟨p,hp⟩ := Nat.Partrec.Code.exists_code.mp (hf.comp pr_rationalize.to_comp)
  refine h ε hε ⟨p,fun W t hb hfe ht => ?_⟩
  obtain ⟨q,hq,he⟩ := hs W _ hb hfe ht.rational
  refine ⟨q,?_,he⟩
  simp only [hp, Encodable.encodek, Part.coe_some, Part.bind_some]
  exact Part.mem_map _ hq

theorem NoRationalPartrec.no_program {rate : DistSource3 → ℝ} (h : NoRationalPartrec rate) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Nat.Partrec.Code, ∀ (W : DistSource3) (t : RationalTable),
      W.Binary → W.Feasible → W.PresentsRational t →
      ∃ q : ICRat, Encodable.encode q ∈ p.eval (Encodable.encode t) ∧ |q.toReal - rate W| ≤ ε := by
  intro ε hε
  rintro ⟨p,hp⟩
  have run : Partrec (fun t : RationalTable => p.eval (Encodable.encode t)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const p) Computable.encode
  have decode : Partrec₂ (fun (_ : RationalTable) (n : ℕ) =>
      (Encodable.decode (α := ICRat) n : Part ICRat)) :=
    (Computable.decode.comp Computable.snd).ofOption.to₂
  refine h ε hε ⟨_,run.bind decode,fun W t hb hfe ht => ?_⟩
  obtain ⟨q,hq,he⟩ := hp W t hb hfe ht
  exact ⟨q,Part.mem_bind_iff.mpr ⟨_,hq,by simp⟩,he⟩

theorem NoRationalPartrec.uncomputable {rate : DistSource3 → ℝ} (h : NoRationalPartrec rate) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalTable → ICRat, Computable f ∧
      ∀ (W : DistSource3) (t : RationalTable), W.Binary → W.Feasible → W.PresentsRational t →
        |(f t).toReal - rate W| ≤ ε := by
  intro ε hε
  rintro ⟨f,hf,hs⟩
  exact h ε hε ⟨f,hf,fun W t hb hfe ht => ⟨f t,by simp,hs W t hb hfe ht⟩⟩

end RationalTables

theorem group_binary (W : DistSource3) (k : ℕ) : (W.group k).Binary := by
  intro x y
  rw [W.group_loss k x y]
  split <;> simp

theorem sharedBit_table : sharedBit.Binary ∧ sharedBit.Feasible ∧
    sharedBit.Presents [((0,0,0),[(0,1),(1,1)]), ((1,0,1),[(1,1),(0,1)])] := by
  have hi : Function.Injective Bool.toNat := by
    intro x y
    cases x <;> cases y <;> decide
  have hu : Function.Injective (fun _ : Unit => (0 : ℕ)) := fun _ _ _ => Subsingleton.elim ..
  refine ⟨?_,fun x => ⟨x,by simp [loss,sharedBit]; rfl⟩,Bool.toNat,fun _ => 0,Bool.toNat,
    [false,true],[false,true],hi,hu,hi,SC3.Book.bit.nodup,SC3.Book.bit.all,
    SC3.Book.bit.nodup,SC3.Book.bit.all,rfl⟩
  intro x y
  simp only [loss,sharedBit]
  split <;> simp

theorem sharedBit_rational : sharedBit.PresentsRational
    [((0,0,0),(1,2),[(0,1),(1,1)]), ((1,0,1),(1,2),[(1,1),(0,1)])] :=
  sharedBit_table.2.2.rational

theorem sharedBit_canonical : sharedBit.PresentsCanonical
    [((0,0,0),1/2,[0,1]), ((1,0,1),1/2,[1,0])] := by
  simpa [RationalTable.canonical] using sharedBit_rational.canonical

section SharedBit
open Finset Relay.Budget SC3

/-- Score the true word against a product law centered on the decoder's word.
This charges errors per letter, not the probability of a whole-block error. -/
theorem sharedBit_converse {R : ℝ} (hr : R < 1) : sharedBit.Converse R := by
  let p := (1 - R) * Real.log 2 / 2
  let c := |Real.log p| + 1
  have hp : 0 < p := half_pos (mul_pos (sub_pos.mpr hr) logTwo_pos)
  have hc : 0 < c := by unfold c; positivity
  let w (y x : Bool) := (if x = y then 1 else p) / (1 + p)
  have hw (y x) : 0 < w y x := by unfold w; split <;> positivity
  have hs (y) : ∑ x, w y x = 1 := by
    unfold w
    rw [← sum_div, Fintype.sum_bool, div_eq_iff (by positivity)]
    cases y <;> simp [add_comm]
  have cost (y x : Bool) : -Real.log (w y x) ≤ p + (sharedBit.loss x y : ℝ) * c := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + p by positivity)
    have hl : sharedBit.loss x y = if x = y then 0 else 1 := rfl
    rw [hl]
    unfold w c
    split <;> simp only [Rat.cast_zero, Rat.cast_one, Real.log_div one_ne_zero
      (by positivity : 1 + p ≠ 0), Real.log_div hp.ne' (by positivity : 1 + p ≠ 0),
      Real.log_one] <;> linarith only [h, neg_le_abs (Real.log p)]
  refine ⟨p / c, div_pos hp hc, fun n I J K _ _ _ C hn hd => ?_⟩
  let out : (Fin n → Bool) → Fin n → Bool := C.reconstruct
  let msg (x : Fin n → Bool) := (C.enc₁ x, C.enc₂ (fun _ => ()), C.enc₃ x)
  have hdec : H out ≤ bits I + bits J + bits K := by
    rw [add_assoc]
    refine (H_le_of_factors out msg (fun _ _ e =>
      congrArg (fun a : I × J × K => C.dec a.1 a.2.1 a.2.2) e)).trans ?_
    exact joint_le (Hwidth fun x => (msg x).1)
      (joint_le (Hwidth fun x => (msg x).2.1) (Hwidth fun x => (msg x).2.2))
  have hsrc : (n : ℝ) ≤ H (fun x => (x, out x)) := by
    have h := H_inj (fun x => (x, out x)) (fun _ _ e => (Prod.mk.inj e).1)
    rwa [width_bits, Fintype.card_fin] at h
  let q (y x : Fin n → Bool) := ∏ i, w (y i) (x i)
  have hq := condH_le_score (@id (Fin n → Bool)) out q
    (fun _ _ => prod_nonneg fun _ _ => (hw _ _).le)
    (by
      intro x
      unfold q
      rw [← Fintype.prod_sum (fun i a => w (out x i) a)]
      exact prod_eq_one fun i _ => hs (out x i))
    (fun _ => prod_pos fun _ _ => hw _ _)
  let err (x : Fin n → Bool) (i : Fin n) := (sharedBit.loss (x i) (out x i) : ℝ)
  have step (x) : -Real.log (q (out x) x) / Real.log 2 ≤
      n * ((p + (𝔼 i, err x i) * c) / Real.log 2) := by
    unfold q
    rw [Real.log_prod (fun _ _ => (hw _ _).ne'), ← sum_neg_distrib, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right
      ((sum_le_sum fun i _ => cost (out x i) (x i)).trans_eq ?_) logTwo_pos.le
    change ∑ i, (p + err x i * c) = _
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_mul, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    field_simp
  have h := (show (n : ℝ) - (bits I + bits J + bits K) ≤ condH (@id (Fin n → Bool)) out
    from sub_le_sub hsrc hdec).trans (hq.trans (expect_le_expect fun x _ => step x))
  rw [← mul_expect, ← expect_div, expect_add_distrib, Fintype.expect_const, ← expect_mul] at h
  have hslack : (p + C.distortion * c) / Real.log 2 ≤ 1 - R := by
    apply (div_le_iff₀ logTwo_pos).mpr
    linarith only [(le_div_iff₀ hc).mp hd, show p = (1 - R) * Real.log 2 / 2 from rfl]
  have h' := h.trans (mul_le_mul_of_nonneg_left hslack (Nat.cast_nonneg n))
  linarith only [h']

theorem sharedBit_rates : sharedBit.minSumRate 0 = 1 ∧ sharedBit.zeroSumRate = 1 := by
  have up := sharedBit.upper zero_le_one (by
    intro N
    obtain ⟨C,h,_,he⟩ := sharedBit_exact (N + 1)
    exact ⟨N + 1, N.le_succ, N.succ_pos, _, _, _, inferInstance, inferInstance, inferInstance,
      C, by rw [he, mul_one], h⟩)
  have lo {R : ℝ} (hr : R < 1) := sharedBit.lower sharedBit_table.2.1 (sharedBit_converse hr)
  refine ⟨le_antisymm up.1 (le_of_not_gt fun h => ?_),
    le_antisymm up.2 (le_of_not_gt fun h => ?_)⟩
  · obtain ⟨_,hl,hr⟩ := exists_between h
    exact hl.not_ge (lo hr).1
  · obtain ⟨_,hl,hr⟩ := exists_between h
    exact hl.not_ge (lo hr).2

theorem sharedBit_table_rates :
    let t : RationalTable := [((0,0,0),(1,2),[(0,1),(1,1)]), ((1,0,1),(1,2),[(1,1),(0,1)])]
    t.minSumRate 0 = 1 ∧ t.zeroSumRate = 1 :=
  ⟨(sharedBit_rational.rates.1 0).trans sharedBit_rates.1,
    sharedBit_rational.rates.2.trans sharedBit_rates.2⟩

theorem sharedBit_group_rates {t : ℕ} (ht : 0 < t) :
    (sharedBit.group t).minSumRate 0 = t ∧ (sharedBit.group t).zeroSumRate = t := by
  rw [sharedBit.minSumRate_group_zero ht sharedBit_table.1, sharedBit.zeroSumRate_group ht,
    sharedBit_rates.1, sharedBit_rates.2, mul_one]
  exact ⟨rfl,rfl⟩

end SharedBit

end DistSource3

namespace SC3

theorem Book.names_length {A B : Type} [Fintype A] (b : Book A B) :
    b.names.length = Fintype.card A := by
  have h : b.elems.toFinset = Finset.univ := by ext; simp [b.all]
  rw [Book.names, List.length_map, ← List.toFinset_card_of_nodup b.nodup, h, Finset.card_univ]

theorem FA.pr_card_ticket : Primrec fun T => Fintype.card (FA.gadget T).source.Ω :=
  (Primrec.list_length.comp FA.pr_ticket).of_eq fun T =>
    Book.names_length (A := (FA.gadget T).source.Ω) (Printing.ticket (FA.gadget T))

set_option synthInstance.maxSize 4096 in
theorem Gadget.group_flatDyadic (G : Gadget) (k : ℕ) : (G.source.group k).FlatDyadic := by
  have hx : Fintype.card G.X = 2 ^ (G.u * G.F) := by
    simp only [Gadget.X, Relay.Budget.Tape, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin, Relay.Budget.card_pos_type, Gadget.F]
  have hq : Fintype.card G.Q = 2 ^ (2 * G.u + G.z) := by
    simp only [Gadget.Q, Query, Fintype.card_prod, Relay.Budget.card_word,
      IC.Registry.Challenge, Fintype.card_fin, pow_add]
  let e := G.u * G.F + (G.u * G.F + G.u * G.F) + (2 * G.u + G.z)
  have hc : Fintype.card G.Ticket = 2 ^ e := by
    change Fintype.card ((G.X × G.X × G.X) × G.Q) = _
    simp only [Fintype.card_prod, hx, hq, ← pow_add, e]
  refine DistSource3.flatDyadic_of_injective _ (e := e * k) ?_ ?_
  · change Fintype.card (Fin k → G.Ticket) = _
    rw [Fintype.card_pi_const, hc, pow_mul]
  intro x y h
  funext i
  have ha := Prod.mk.inj (congrFun (Prod.mk.inj h).1 i)
  have hb := Prod.mk.inj (congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 i)
  exact Prod.ext (Prod.ext ha.1 (Prod.ext ha.2 hb.1)) hb.2

def BlockGap (k : ℕ) (c : Code) (W : DistSource3) (B d : ℕ) : Prop :=
  W.Binary ∧ W.Feasible ∧ W.FlatDyadic ∧ 0 < d ∧
    ((c.eval 0).Dom → ∀ N, ∃ n, N ≤ n ∧ 0 < n ∧ W.PerfectAt n B) ∧
    (¬(c.eval 0).Dom → W.StrictConverse (d : ℝ)⁻¹ (B + (k : ℝ)))

/-- The denominator is the ungrouped repair length `u(F + 2h)`. Neither it
nor the amplification factor needs a bound on the witness length. -/
theorem uniform_halting_block_gap :
    ∃ f : ℕ → Code → DistSource3.Raw × ℕ × ℕ, Computable₂ f ∧
      ∀ k, 0 < k → ∀ c, ∃ W : DistSource3, W.Presents (f k c).1 ∧
        BlockGap k c W (f k c).2.1 (f k c).2.2 := by
  obtain ⟨f,hf,h⟩ :=
    K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  let G (c : Code) := FA.gadget (f c)
  have ht : Computable (fun p : ℕ × Code => f p.2) := hf.comp Computable.snd
  refine ⟨fun k c => (FA.table (f c) k,k * (G c).bench,(G c).repairBits),
    ((FA.pr_table₂.to_comp.comp ht Computable.fst).pair
      ((Primrec.nat_mul.to_comp.comp Computable.fst (FA.pr_bench.to_comp.comp ht)).pair
        (FA.pr_repairBits.to_comp.comp ht))).to₂,fun k hk c => ?_⟩
  obtain ⟨hw,hy,hn⟩ := h c
  refine ⟨(G c).source.group k,FA.presents_table (f c) k,(G c).source.group_binary k,
    (G c).source.group_feasible k (G c).feasible,(G c).group_flatDyadic k,
    (G c).repairBits_pos (FA.tuned _).hj (FA.tuned _).hm,?_,?_⟩
  · intro hc
    obtain ⟨σ,hσ⟩ := hy hc
    rw [Nat.cast_mul]
    exact FA.amplified_perfect (f c) hσ hk
  · intro hc
    rw [Nat.cast_mul, ← mul_add_one]
    exact (G c).source.parallel_strict (δ := (G c).δ) hk (G c).binary
      (FA.no_strict (f c) hw.weight_pos (hn hc))

theorem halting_block_program :
    ∃ p : Code, ∀ k : ℕ, 0 < k → ∀ c : Code,
      ∃ (t : DistSource3.RationalTable) (B d : ℕ) (W : DistSource3),
        Encodable.encode (t,B,d) ∈ p.eval (Encodable.encode (k,c)) ∧
        W.PresentsRational t ∧ BlockGap k c W B d := by
  obtain ⟨f,hf,h⟩ := uniform_halting_block_gap
  have hf' := hf.comp Computable.fst Computable.snd
  have hg := (DistSource3.pr_rationalize.to_comp.comp (Computable.fst.comp hf')).pair
    (Computable.snd.comp hf')
  obtain ⟨p,hp⟩ := Nat.Partrec.Code.exists_code.mp hg
  refine ⟨p,fun k hk c => ?_⟩
  obtain ⟨W,ht,hgap⟩ := h k hk c
  exact ⟨_,_,_,W,by rw [hp]; simp,ht.rational,hgap⟩

theorem halting_block_gap (k : ℕ) (hk : 0 < k) :
    ∃ (W : Code → DistSource3) (t : Code → DistSource3.Raw) (B d : Code → ℕ),
      Computable t ∧ Computable B ∧ Computable d ∧ ∀ c,
        (W c).Binary ∧ (W c).Feasible ∧ (W c).Presents (t c) ∧ 0 < d c ∧
        ((c.eval 0).Dom → ∀ N, ∃ n, N ≤ n ∧ 0 < n ∧ (W c).PerfectAt n (B c)) ∧
        (¬(c.eval 0).Dom → (W c).StrictConverse (d c : ℝ)⁻¹ (B c + (k : ℝ))) := by
  obtain ⟨f,hf,h⟩ := uniform_halting_block_gap
  choose W ht hgap using h k hk
  have hc := hf.comp (Computable.const k) Computable.id
  have hr := Computable.snd.comp hc
  refine ⟨W,_,_,_,Computable.fst.comp hc,Computable.fst.comp hr,Computable.snd.comp hr,
    fun c => ?_⟩
  obtain ⟨hb,hfe,_,hd,hy,hn⟩ := hgap c
  exact ⟨hb,hfe,ht c,hd,hy,hn⟩

theorem halting_gap (k : ℕ) (hk : 0 < k) :
    ∃ (W : Code → DistSource3) (t : Code → DistSource3.Raw) (B : Code → ℕ),
      Computable t ∧ Computable B ∧ ∀ c,
        (W c).Binary ∧ (W c).Feasible ∧ (W c).Presents (t c) ∧
        ((c.eval 0).Dom →
          (W c).minSumRate 0 ≤ B c ∧ (W c).zeroSumRate ≤ B c) ∧
        (¬(c.eval 0).Dom →
          B c + (k : ℝ) ≤ (W c).minSumRate 0 ∧ B c + (k : ℝ) ≤ (W c).zeroSumRate) := by
  obtain ⟨W,t,B,d,ht,hB,_,hs⟩ := halting_block_gap k hk
  refine ⟨W,t,B,ht,hB,fun c => ?_⟩
  obtain ⟨hb,hf,hp,hd,hy,hn⟩ := hs c
  exact ⟨hb,hf,hp,fun h => (W c).upper (Nat.cast_nonneg _) (hy h),
    fun h => (W c).lower hf ((hn h).weaken (by positivity))⟩

private theorem no_estimate {ε : ℝ} {m : ℕ} (hm : ε ≤ (m : ℝ))
    {B : Code → ℕ} (hB : Computable B) {q : Code → ICRat} (hc : Computable q)
    {r : Code → ℝ} (ha : ∀ c, |(q c).toReal - r c| ≤ ε)
    (hs : ∀ c, ((c.eval 0).Dom → r c ≤ B c) ∧
      (¬(c.eval 0).Dom → B c + ((2 * m + 1 : ℕ) : ℝ) ≤ r c)) : False := by
  let cut (c : Code) : ICRat := (false, B c + m, 0)
  have hcut : Computable cut := (Computable.const false).pair
    ((Primrec.nat_add.to_comp.comp hB (Computable.const m)).pair (Computable.const 0))
  have hd : ComputablePred fun c => (q c).toReal ≤ (cut c).toReal :=
    ⟨inferInstance,ICRat.primrec_le.decide.to_comp.comp hc hcut⟩
  refine ComputablePred.halting_problem 0 (hd.of_eq fun c => ?_)
  have he : (cut c).toReal = (B c : ℝ) + m := by simp [cut,ICRat.toReal,ICRat.toRat]
  rw [he]
  obtain ⟨hy,hn⟩ := hs c
  obtain ⟨hl,hu⟩ := abs_le.mp (ha c)
  constructor
  · intro hle
    by_contra h
    have hno := hn h
    push_cast at hno
    linarith only [hno,hl,hle,hm]
  · intro h
    linarith only [hy h,hu,hm]

theorem no_program (rate : DistSource3 → ℝ)
    (hr : ∀ W, rate W = W.minSumRate 0 ∨ rate W = W.zeroSumRate) :
    DistSource3.NoProgram rate := by
  intro ε _
  rintro ⟨p,hp⟩
  obtain ⟨W,t,B,ht,hB,hs⟩ := halting_gap (2 * ⌈ε⌉₊ + 1) (Nat.succ_pos _)
  choose q hq ha using fun c => hp (W c) (t c) (hs c).1 (hs c).2.1 (hs c).2.2.1
  have hc : Computable q := Computable.encode_iff.mp
    ((Nat.Partrec.Code.eval_part.comp (Computable.const p)
      (Computable.encode.comp ht)).of_eq_tot hq)
  refine no_estimate (Nat.le_ceil ε) hB hc (r := fun c => rate (W c)) ha fun c => ?_
  obtain ⟨_,_,_,hy,hn⟩ := hs c
  rcases hr (W c) with h | h <;> rw [h]
  · exact ⟨fun h => (hy h).1,fun h => (hn h).1⟩
  · exact ⟨fun h => (hy h).2,fun h => (hn h).2⟩

end SC3

theorem sourceCoding3_min_sum_rate_no_program :
    DistSource3.NoProgram (fun W => W.minSumRate 0) :=
  SC3.no_program _ (fun _ => Or.inl rfl)

/-- No uniform computable approximation, for any fixed additive tolerance
in bits per letter, even for binary loss and vanishing expected distortion. -/
theorem sourceCoding3_min_sum_rate_uncomputable :
    DistSource3.Uncomputable (fun W => W.minSumRate 0) :=
  sourceCoding3_min_sum_rate_no_program.uncomputable

theorem sourceCoding3_zero_sum_rate_no_program :
    DistSource3.NoProgram DistSource3.zeroSumRate :=
  SC3.no_program _ (fun _ => Or.inr rfl)

theorem sourceCoding3_zero_sum_rate_uncomputable :
    DistSource3.Uncomputable DistSource3.zeroSumRate :=
  sourceCoding3_zero_sum_rate_no_program.uncomputable

/-- Partial estimators on explicit rational probability and distortion tables
are impossible even if required to halt only on feasible binary instances. -/
theorem sourceCoding3_rational_partrec :
    DistSource3.NoRationalPartrec (fun W => W.minSumRate 0) ∧
      DistSource3.NoRationalPartrec DistSource3.zeroSumRate :=
  ⟨sourceCoding3_min_sum_rate_no_program.rational, sourceCoding3_zero_sum_rate_no_program.rational⟩

/-- Both input and output use reduced Mathlib rationals. A partial machine
only needs to halt on feasible binary-loss tables. -/
theorem sourceCoding3_canonical_no_partrec (exactLoss : Bool) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : ℕ →. ℕ, Partrec f ∧
      ∀ (W : DistSource3) (t : DistSource3.CanonicalTable),
        W.Binary → W.Feasible → W.PresentsCanonical t →
        ∃ q : ℚ, Encodable.encode q ∈ f (Encodable.encode t) ∧
          |(q : ℝ) - (if exactLoss then W.zeroSumRate else W.minSumRate 0)| ≤ ε := by
  rintro ε _ ⟨f,hf,ha⟩
  obtain ⟨W,t,B,ht,hB,hs⟩ := SC3.halting_gap (2 * ⌈ε⌉₊ + 1) (Nat.succ_pos _)
  choose q hq he using fun c => ha (W c) _ (hs c).1 (hs c).2.1 (hs c).2.2.1.rational.canonical
  have hc : Computable fun c => Encodable.encode (q c) :=
    (hf.comp (DistSource3.pr_encode_canonical.to_comp.comp
      (DistSource3.pr_rationalize.to_comp.comp ht))).of_eq_tot hq
  have ho : Computable fun c => ICRat.ofRat (q c) :=
    (Primrec.of_equiv (e := Relay.RatRep.equivTriple)).to_comp.comp
      ((Relay.RatRep.computable_ofRat_iff q).mpr hc)
  refine SC3.no_estimate (Nat.le_ceil ε) hB ho
    (r := fun c => if exactLoss then (W c).zeroSumRate else (W c).minSumRate 0)
    (by simpa only [ICRat.toReal_ofRat] using he) fun c => ?_
  obtain ⟨_,_,_,hy,hn⟩ := hs c
  split
  · exact ⟨fun h => (hy h).2,fun h => (hn h).2⟩
  · exact ⟨fun h => (hy h).1,fun h => (hn h).1⟩

theorem sourceCoding3_canonical_no_program (exactLoss : Bool) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Nat.Partrec.Code,
      ∀ (W : DistSource3) (t : DistSource3.CanonicalTable),
        W.Binary → W.Feasible → W.PresentsCanonical t →
        ∃ q : ℚ, Encodable.encode q ∈ p.eval (Encodable.encode t) ∧
          |(q : ℝ) - (if exactLoss then W.zeroSumRate else W.minSumRate 0)| ≤ ε := by
  rintro ε hε ⟨p,hp⟩
  exact sourceCoding3_canonical_no_partrec exactLoss ε hε ⟨_,Nat.Partrec.Code.eval_part.comp
    (Computable.const p) Computable.id,hp⟩

theorem sourceCoding3_canonical_uncomputable (exactLoss : Bool) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DistSource3.CanonicalTable → ℚ,
      (∃ g : ℕ → ℕ, Computable g ∧ ∀ t, g (Encodable.encode t) = Encodable.encode (f t)) ∧
      ∀ (W : DistSource3) t, W.Binary → W.Feasible → W.PresentsCanonical t →
        |(f t : ℝ) - (if exactLoss then W.zeroSumRate else W.minSumRate 0)| ≤ ε := by
  rintro ε hε ⟨f,⟨g,hg,h⟩,ha⟩
  refine sourceCoding3_canonical_no_partrec exactLoss ε hε ⟨_,hg,fun W t hb hf ht => ?_⟩
  exact ⟨f t,by simp [h],ha W t hb hf ht⟩

theorem sourceCoding3_all_lengths_partrec :
    DistSource3.NoRationalPartrec (fun W => sInf {r | W.AllLengths 0 r}) ∧
      DistSource3.NoRationalPartrec (fun W => sInf {r | W.ZeroAllLengths r}) := by
  constructor <;> intro ε hε <;> rintro ⟨f,hf,h⟩
  · refine sourceCoding3_rational_partrec.1 ε hε ⟨f,hf,fun W t hb hfe ht => ?_⟩
    obtain ⟨r,hr,_⟩ := W.nonempty hfe
    simpa only [(DistSource3.minSumRate_isLeast_all_lengths ⟨r,hr⟩).csInf_eq] using h W t hb hfe ht
  · refine sourceCoding3_rational_partrec.2 ε hε ⟨f,hf,fun W t hb hfe ht => ?_⟩
    simpa only [(DistSource3.zeroSumRate_isLeast_all_lengths hfe).csInf_eq] using h W t hb hfe ht

/-- Only the rational table is supplied, with all its positive masses equal
and dyadic. Even allowing the estimator to approximate either of the two
operational minima, independently on each input, does not suffice. -/
theorem sourceCoding3_dyadic_table_partrec :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DistSource3.RationalTable →. ICRat, Partrec f ∧
      ∀ t, (∃ W : DistSource3, W.PresentsRational t ∧ W.Binary ∧ W.Feasible ∧ W.FlatDyadic) →
        ∃ q ∈ f t, |q.toReal - t.minSumRate 0| ≤ ε ∨ |q.toReal - t.zeroSumRate| ≤ ε := by
  intro ε _
  rintro ⟨f,hf,ha⟩
  let k := 2 * ⌈ε⌉₊ + 1
  obtain ⟨g,hg,hgap⟩ := SC3.uniform_halting_block_gap
  have hg' := hg.comp (Computable.const k) Computable.id
  let t (c : Code) := DistSource3.rationalize (g k c).1
  have ht : Computable t := DistSource3.pr_rationalize.to_comp.comp (Computable.fst.comp hg')
  choose W hp hs using hgap k (Nat.succ_pos _)
  have spec (c) : ∃ q ∈ f (t c), ∃ r : ℝ,
      (r = (W c).minSumRate 0 ∨ r = (W c).zeroSumRate) ∧ |q.toReal - r| ≤ ε := by
    obtain ⟨hb,hfe,hdy,_⟩ := hs c
    have hr : (W c).PresentsRational (t c) := (hp c).rational
    obtain ⟨q,hq,he⟩ := ha _ ⟨W c,hr,hb,hfe,hdy⟩
    rw [hr.rates.1,hr.rates.2] at he
    rcases he with h | h
    · exact ⟨q,hq,_,Or.inl rfl,h⟩
    · exact ⟨q,hq,_,Or.inr rfl,h⟩
  choose q hq r hr he using spec
  refine SC3.no_estimate (Nat.le_ceil ε) (Computable.fst.comp (Computable.snd.comp hg'))
    ((hf.comp ht).of_eq_tot hq) he fun c => ?_
  obtain ⟨_,hfe,_,hd,hy,hn⟩ := hs c
  have up h := (W c).upper (Nat.cast_nonneg _) (hy h)
  have lo h := (W c).lower hfe ((hn h).weaken (by positivity))
  rcases hr c with h | h <;> rw [h]
  · exact ⟨fun h => (up h).1,fun h => (lo h).1⟩
  · exact ⟨fun h => (up h).2,fun h => (lo h).2⟩

/-- Even if the target is restricted to the strictly positive rationals `1/m`,
`m > 1`, no partial algorithm works on all promised tables and targets. -/
theorem sourceCoding3_positive_distortion_partrec :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : (DistSource3.RationalTable × ℕ) →. ICRat, Partrec f ∧
      ∀ (W : DistSource3) t (m : ℕ), W.Binary → W.Feasible → W.PresentsRational t → 1 < m →
        ∃ q ∈ f (t,m), |q.toReal - W.minSumRate (m : ℝ)⁻¹| ≤ ε := by
  intro ε _
  rintro ⟨f,hf,ha⟩
  obtain ⟨W,t,B,d,ht,hB,hd,hs⟩ := SC3.halting_block_gap (2 * ⌈ε⌉₊ + 1) (Nat.succ_pos _)
  let D (c : Code) := ((d c + 1 : ℕ) : ℝ)⁻¹
  let x (c : Code) := (DistSource3.rationalize (t c),d c + 1)
  have hx : Computable x :=
    (DistSource3.pr_rationalize.to_comp.comp ht).pair (Primrec.succ.to_comp.comp hd)
  have spec (c : Code) : ∃ q ∈ f (x c), |q.toReal - (W c).minSumRate (D c)| ≤ ε := by
    obtain ⟨hb,hfe,hp,hpos,_,_⟩ := hs c
    exact ha (W c) _ _ hb hfe hp.rational (Nat.succ_lt_succ hpos)
  choose q hq he using spec
  refine SC3.no_estimate (Nat.le_ceil ε) hB ((hf.comp hx).of_eq_tot hq)
    (r := fun c => (W c).minSumRate (D c)) he fun c => ?_
  obtain ⟨_,hfe,_,hpos,hy,hn⟩ := hs c
  have hD : 0 ≤ D c := by unfold D; positivity
  have hlt : D c < (d c : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  constructor
  · intro h
    have hp := (W c).perfect_upper (Nat.cast_nonneg _) (hy h)
    exact (W c).minSumRate_le (hp.1.mono_distortion hD)
  · intro h
    exact ((W c).lower_at hfe hD hlt (fun n I J K _ _ _ C hl he => (hn h n I J K C hl he).le)).1

#print axioms DistSource3.mass_total
#print axioms DistSource3.ofJoint_mass
#print axioms DistSource3.iid_mass
#print axioms DistSource3.Code.distortion_eq_iid
#print axioms DistSource3.Code.distortion_eq_zero_iff
#print axioms DistSource3.Code.streams_serialize_distortion
#print axioms DistSource3.Code.shorten
#print axioms DistSource3.AchievableAt.eventually
#print axioms DistSource3.achievable_iff_all_lengths
#print axioms DistSource3.minSumRate_isLeast_all_lengths
#print axioms DistSource3.zeroSumRate_isLeast_all_lengths
#print axioms DistSource3.has_presentation
#print axioms DistSource3.pr_rationalize
#print axioms DistSource3.Presents.rational
#print axioms DistSource3.PresentsRational.transfer
#print axioms DistSource3.PresentsRational.rates
#print axioms DistSource3.PresentsRational.canonical
#print axioms DistSource3.pr_encode_canonical
#print axioms DistSource3.NoRationalPartrec.no_program
#print axioms DistSource3.NoRationalPartrec.uncomputable
#print axioms DistSource3.sharedBit_exact
#print axioms DistSource3.sharedBit_achievable
#print axioms DistSource3.sharedBit_table
#print axioms DistSource3.sharedBit_rational
#print axioms DistSource3.sharedBit_canonical
#print axioms DistSource3.sharedBit_rates
#print axioms DistSource3.sharedBit_table_rates
#print axioms DistSource3.sharedBit_group_rates
#print axioms DistSource3.minSumRate_group_zero
#print axioms DistSource3.zeroSumRate_group
#print axioms SC3.four_reads
#print axioms SC3.Experiment.cyclic_decode
#print axioms SC3.Experiment.xor_budget
#print axioms SC3.Experiment.signed_excess_cancellation
#print axioms SC3.Round.rounded
#print axioms SC3.Gadget.H_correction_bound
#print axioms SC3.Gadget.H_correction
#print axioms SC3.Gadget.group_flatDyadic
#print axioms SC3.FA.pr_card_ticket
#print axioms SC3.FA.pr_repairBits
#print axioms SC3.FA.pr_table₂
#print axioms SC3.uniform_halting_block_gap
#print axioms SC3.halting_block_program
#print axioms SC3.halting_block_gap
#print axioms SC3.halting_gap
#print axioms sourceCoding3_min_sum_rate_no_program
#print axioms sourceCoding3_min_sum_rate_uncomputable
#print axioms sourceCoding3_zero_sum_rate_no_program
#print axioms sourceCoding3_zero_sum_rate_uncomputable
#print axioms sourceCoding3_rational_partrec
#print axioms sourceCoding3_canonical_no_partrec
#print axioms sourceCoding3_canonical_no_program
#print axioms sourceCoding3_canonical_uncomputable
#print axioms sourceCoding3_all_lengths_partrec
#print axioms sourceCoding3_dyadic_table_partrec
#print axioms sourceCoding3_positive_distortion_partrec

end ExtraChannels
end
