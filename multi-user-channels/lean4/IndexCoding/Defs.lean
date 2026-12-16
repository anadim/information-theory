module

public import Mathlib

/-!
# Single-unicast index coding

Storage uses arbitrary sets of tuples. In contrast, the inputs to a broadcast
code are independent uniform bit strings. Both operational rates are defined
without assuming storage duality or equality of the two error conventions.
For a promised integer lower bound, `eq_threshold_iff_forall_code_witness`
characterizes equality by finite codes at every precision, using only
their widths and joint success counts.
The closed agreement sets of the graph give the same finite storage problem
on an alphabet of size `2 ^ t`. The reduction to a closure-system growth
oracle is effective; the existence of such an oracle is not assumed.

The effective questions use finite tables. We also give primitive-recursive
validity checks and prove that the same questions can be asked directly on
graphs and matroids of arbitrary size. Given storage duality, promised equality
has a finite storage witness at every precision. Numerical approximation instead
requires a uniform procedure certifying lower bounds, even if it need only
succeed when the rate clears the bound by one dyadic grid step. A computable
lower bound on every positive threshold excess would connect the two
hardness questions; its existence is a separate hypothesis.
-/

@[expose] public section

namespace IndexCoding

variable {v t b m : ℕ}

/-- Receiver `i` demands `i` and knows exactly the coordinates in `side i`. -/
structure IndexInstance (v : ℕ) where
  side : Fin v → Finset (Fin v)
  no_self : ∀ i, i ∉ side i

/-- Pointwise addition on bit strings is XOR. -/
abbrev Bits (t : ℕ) := Fin t → Fin 2
abbrev Tuples (v t : ℕ) := Fin v → Bits t

@[simp] theorem card_bits (t : ℕ) : Fintype.card (Bits t) = 2 ^ t := by
  simp [Bits]

@[simp] theorem card_tuples (v t : ℕ) : Fintype.card (Tuples v t) = 2 ^ (t * v) := by
  simp [Tuples, Bits, pow_mul]

/-- On `S`, agreement on a receiver's side information forces agreement on its demand. -/
def StorageSet (I : IndexInstance v) (S : Finset (Tuples v t)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, (∀ j ∈ I.side i, x j = y j) → x i = y i

instance (I : IndexInstance v) (S : Finset (Tuples v t)) : Decidable (StorageSet I S) := by
  unfold StorageSet
  infer_instance

/-- The largest number of tuples admitting exact local recovery at blocklength `t`. -/
def storageMax (I : IndexInstance v) (t : ℕ) : ℕ :=
  (Finset.univ.filter (StorageSet I (t := t))).sup Finset.card

theorem StorageSet.card_le {I : IndexInstance v} {S : Finset (Tuples v t)}
    (h : StorageSet I S) : S.card ≤ storageMax I t :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem exists_storageMax (I : IndexInstance v) (t : ℕ) :
    ∃ S : Finset (Tuples v t), StorageSet I S ∧ S.card = storageMax I t := by
  let F := Finset.univ.filter (StorageSet I (t := t))
  have hF : F.Nonempty := ⟨∅, by simp [F, StorageSet]⟩
  obtain ⟨S, hS, h⟩ := F.exists_mem_eq_sup hF Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, h.symm⟩

theorem storageMax_pos (I : IndexInstance v) (t : ℕ) : 0 < storageMax I t := by
  have h : StorageSet I ({0} : Finset (Tuples v t)) := by simp [StorageSet]
  exact lt_of_lt_of_le (by simp) h.card_le

theorem storageMax_le (I : IndexInstance v) (t : ℕ) : storageMax I t ≤ 2 ^ (t * v) := by
  obtain ⟨S, _, h⟩ := exists_storageMax I t
  rw [← h, ← card_tuples]
  exact S.card_le_univ

/-- Storage rate `γ`, in bits per message bit. -/
noncomputable def AsymptoticStorageRate (I : IndexInstance v) : ℝ :=
  sSup {r : ℝ | ∃ t : ℕ, 0 < t ∧ r = Real.logb 2 (storageMax I t) / t}

theorem storageRate_le_card (I : IndexInstance v) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (storageMax I n) / n ≤ (v : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  have h : (storageMax I n : ℝ) ≤ 2 ^ (n * v) := by exact_mod_cast storageMax_le I n
  refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (storageMax_pos I n)) h).trans ?_
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul, mul_comm]

theorem storageRate_le (I : IndexInstance v) {t : ℕ} (ht : 0 < t) :
    Real.logb 2 (storageMax I t) / t ≤ AsymptoticStorageRate I := by
  refine le_csSup ⟨(v : ℝ), ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨n, hn, rfl⟩
  exact storageRate_le_card I hn

theorem asymptoticStorageRate_le (I : IndexInstance v) {r : ℝ}
    (h : ∀ t : ℕ, 0 < t → Real.logb 2 (storageMax I t) / t ≤ r) :
    AsymptoticStorageRate I ≤ r := by
  refine csSup_le ⟨_, 1, Nat.one_pos, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

theorem asymptoticStorageRate_le_card (I : IndexInstance v) :
    AsymptoticStorageRate I ≤ (v : ℝ) :=
  asymptoticStorageRate_le I fun _ hn => storageRate_le_card I hn

/-! ## Storage as a closure-system problem -/

/-- A closed set contains every demand whose side information it contains. -/
def IndexInstance.closedSets (I : IndexInstance v) : Finset (Finset (Fin v)) :=
  Finset.univ.filter fun A => ∀ i, I.side i ⊆ A → i ∈ A

@[simp] theorem IndexInstance.mem_closedSets (I : IndexInstance v) {A : Finset (Fin v)} :
    A ∈ I.closedSets ↔ ∀ i, I.side i ⊆ A → i ∈ A := by simp [closedSets]

@[simp] theorem IndexInstance.univ_mem_closedSets (I : IndexInstance v) :
    Finset.univ ∈ I.closedSets := by simp

theorem IndexInstance.inter_mem_closedSets (I : IndexInstance v) {A B : Finset (Fin v)}
    (hA : A ∈ I.closedSets) (hB : B ∈ I.closedSets) : A ∩ B ∈ I.closedSets := by
  refine I.mem_closedSets.mpr fun i hi => Finset.mem_inter.mpr ⟨?_, ?_⟩
  · exact I.mem_closedSets.mp hA i (hi.trans Finset.inter_subset_left)
  · exact I.mem_closedSets.mp hB i (hi.trans Finset.inter_subset_right)

/-- Equality is tested on the entire symbol at a vertex, not on individual bits. -/
def agreementSet {α : Type} [DecidableEq α] (x y : Fin v → α) : Finset (Fin v) :=
  Finset.univ.filter fun i => x i = y i

theorem storageSet_iff_closed_agreements (I : IndexInstance v) (S : Finset (Tuples v t)) :
    StorageSet I S ↔ ∀ x ∈ S, ∀ y ∈ S, agreementSet x y ∈ I.closedSets := by
  simp only [StorageSet, IndexInstance.mem_closedSets, Finset.subset_iff, agreementSet,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Maximum size of a `q`-ary family whose pairwise agreement sets belong to `F`. -/
def agreementMax (F : Finset (Finset (Fin v))) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin v → Fin q) =>
    ∀ x ∈ S, ∀ y ∈ S, agreementSet x y ∈ F).sup Finset.card

theorem storageMax_eq_agreementMax (I : IndexInstance v) (t : ℕ) :
    storageMax I t = agreementMax I.closedSets (2 ^ t) := by
  let e : Tuples v t ≃ (Fin v → Fin (2 ^ t)) := (Equiv.refl _).arrowCongr finFunctionFinEquiv
  have he (x y : Tuples v t) : agreementSet (e x) (e y) = agreementSet x y := by
    ext i
    simp [agreementSet, e, Equiv.arrowCongr]
  apply eq_of_forall_ge_iff
  intro n
  simp only [storageMax, agreementMax, Finset.sup_le_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  apply e.finsetCongr.forall_congr
  intro S
  simp only [Equiv.finsetCongr_apply, Finset.forall_mem_map, Equiv.coe_toEmbedding, he,
    Finset.card_map, storageSet_iff_closed_agreements]

open Filter Topology in
/-- Restrict an arbitrary-alphabet growth limit to bit blocks. Uniqueness of limits
then identifies it with `γ` once the storage-rate limit is proved. -/
theorem tendsto_storageRate_of_agreementMax (I : IndexInstance v) {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax I.closedSets q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    Tendsto (fun t : ℕ => Real.logb 2 (storageMax I t) / t) atTop (𝓝 L) := by
  simpa only [Function.comp_def, ← storageMax_eq_agreementMax, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using
    h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-! ## Operational broadcast rates -/

/-- An unrestricted encoder and one decoder per receiver, with no access to unknown inputs. -/
structure IndexCode (I : IndexInstance v) (t b : ℕ) where
  enc : Tuples v t → Bits b
  dec : (i : Fin v) → Bits b → (↥(I.side i) → Bits t) → Bits t
  deriving Fintype

namespace IndexCode

variable {I : IndexInstance v} (C : IndexCode I t b)

def Success (x : Tuples v t) : Prop :=
  ∀ i, C.dec i (C.enc x) (fun j => x j.val) = x i

instance (x : Tuples v t) : Decidable (C.Success x) := by
  unfold Success
  infer_instance

def successSet : Finset (Tuples v t) := Finset.univ.filter C.Success

@[simp] theorem mem_successSet {x : Tuples v t} : x ∈ C.successSet ↔ C.Success x := by
  simp [successSet]

/-- Probability that at least one receiver errs, for uniform independent messages. -/
noncomputable def avgError : ℝ :=
  1 - (C.successSet.card : ℝ) / (2 : ℝ) ^ (t * v)

theorem avgError_nonneg : 0 ≤ C.avgError := by
  apply sub_nonneg.mpr
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ (t * v))).mpr
  have h := C.successSet.card_le_univ
  rw [card_tuples] at h
  exact_mod_cast h

theorem avgError_le_one : C.avgError ≤ 1 := sub_le_self _ (by positivity)

theorem avgError_eq_zero (h : ∀ x, C.Success x) : C.avgError = 0 := by
  have hs : C.successSet = Finset.univ := by ext x; simp [h x]
  rw [avgError, hs, Finset.card_univ, card_tuples, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity), sub_self]

theorem avgError_eq_zero_iff : C.avgError = 0 ↔ ∀ x, C.Success x := by
  refine ⟨fun h => ?_, C.avgError_eq_zero⟩
  have hc : C.successSet.card = Fintype.card (Tuples v t) := by
    rw [card_tuples]
    have hd := (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ (t * v) ≠ 0)).mp
      (sub_eq_zero.mp h).symm
    exact_mod_cast hd
  intro x
  exact C.mem_successSet.mp (by rw [C.successSet.eq_univ_of_card hc]; exact Finset.mem_univ _)

/-- Test a block at target `k` with slack `1 / (p + 1)` in rate and, unless
zero error is required, in joint error probability. -/
def ThresholdWitness (z : Bool) (k p : ℕ) : Prop :=
  0 < t ∧ b * (p + 1) ≤ (k * (p + 1) + 1) * t ∧
    if z then (∀ x, C.Success x) else p * 2 ^ (t * v) ≤ C.successSet.card * (p + 1)

instance (z : Bool) (k p : ℕ) : Decidable (C.ThresholdWitness z k p) := by
  unfold ThresholdWitness
  infer_instance

theorem thresholdWitness_iff (z : Bool) (k p : ℕ) :
    C.ThresholdWitness z k p ↔ 0 < t ∧ (b : ℝ) / t ≤ k + 1 / ((p : ℝ) + 1) ∧
      if z then (∀ x, C.Success x) else C.avgError ≤ 1 / ((p : ℝ) + 1) := by
  refine and_congr_right fun ht => and_congr ?_ ?_
  · rw [add_div' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, avgError, sub_le_comm]
    rw [sub_div' (by positivity), one_mul, add_sub_cancel_right,
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  · rfl

end IndexCode

/-- Arbitrarily long positive blocks, simultaneously meeting the rate and error tolerances. -/
def BroadcastAchievable (I : IndexInstance v) (zeroError : Bool) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ t b : ℕ, 0 < t ∧ T ≤ t ∧ (b : ℝ) / t ≤ R + ε ∧
    ∃ C : IndexCode I t b, if zeroError then (∀ x, C.Success x) else C.avgError ≤ ε

/-- Asymptotic broadcast rate `β` for vanishing joint average error. -/
noncomputable def BroadcastRate (I : IndexInstance v) : ℝ :=
  sInf {R | BroadcastAchievable I false R}

/-- Asymptotic broadcast rate `β` with exact recovery of every tuple. -/
noncomputable def ZeroErrorBroadcastRate (I : IndexInstance v) : ℝ :=
  sInf {R | BroadcastAchievable I true R}

theorem BroadcastAchievable.nonneg {I : IndexInstance v} {z : Bool} {R : ℝ}
    (h : BroadcastAchievable I z R) : 0 ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, b, _, _, hb, _⟩ := h ε hε 0
  exact (div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg t)).trans hb

theorem BroadcastAchievable.uncoded (I : IndexInstance v) (z : Bool) :
    BroadcastAchievable I z v := by
  intro ε hε T
  let t := T + 1
  let blocks : Bits (v * t) ≃ Tuples v t :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl (Fin 2))).trans
      (Equiv.curry (Fin v) (Fin t) (Fin 2))
  let C : IndexCode I t (v * t) := ⟨blocks.symm, fun i w _ => blocks w i⟩
  have hs : ∀ x, C.Success x := fun x i => congrFun (blocks.apply_symm_apply x) i
  refine ⟨t, v * t, Nat.succ_pos _, Nat.le_succ _, ?_, C, ?_⟩
  · have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ ht.ne']
    exact le_add_of_nonneg_right hε.le
  · cases z
    · exact (C.avgError_eq_zero hs).trans_le hε.le
    · exact hs

/-- The rate slack includes the infimum itself, independently of storage duality. -/
theorem broadcastAchievable_iff_rate_le (I : IndexInstance v) (z : Bool) (R : ℝ) :
    BroadcastAchievable I z R ↔ (if z then ZeroErrorBroadcastRate I else BroadcastRate I) ≤ R := by
  have rate : (if z then ZeroErrorBroadcastRate I else BroadcastRate I) =
      sInf {r | BroadcastAchievable I z r} := by cases z <;> rfl
  rw [rate]
  refine ⟨fun h => csInf_le ⟨0, fun _ hr => BroadcastAchievable.nonneg hr⟩ h, ?_⟩
  intro h ε hε T
  obtain ⟨r, hr, hrR⟩ := exists_lt_of_csInf_lt (s := {r | BroadcastAchievable I z r})
    ⟨_, BroadcastAchievable.uncoded I z⟩ (h.trans_lt (lt_add_of_pos_right _ (half_pos hε)))
  obtain ⟨t, b, ht, hT, hb, C, he⟩ := hr _ (half_pos hε) T
  refine ⟨t, b, ht, hT, by linarith only [hb, hrR], C, ?_⟩
  cases z
  · exact (show C.avgError ≤ ε / 2 from he).trans (half_lt_self hε).le
  · exact he

open Filter in
/-- The precision also bounds the blocklength from below. A single finite
code attaining the limiting rate is not required. -/
theorem broadcastAchievable_nat_iff (I : IndexInstance v) (z : Bool) (k : ℕ) :
    BroadcastAchievable I z k ↔ ∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode I t b),
      p ≤ t ∧ C.ThresholdWitness z k p := by
  constructor
  · intro h p
    obtain ⟨t, b, ht, hp, hb, C, he⟩ := h (1 / ((p : ℝ) + 1)) (by positivity) p
    exact ⟨t, b, C, hp, (C.thresholdWitness_iff z k p).mpr ⟨ht, hb, he⟩⟩
  · intro h ε hε T
    obtain ⟨p, hpT, hp⟩ := ((eventually_ge_atTop T).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)).exists
    obtain ⟨t, b, C, hpt, hC⟩ := h p
    obtain ⟨ht, hb, he⟩ := (C.thresholdWitness_iff z k p).mp hC
    refine ⟨t, b, ht, hpT.trans hpt, hb.trans (add_le_add le_rfl hp.le), C, ?_⟩
    cases z
    · exact (show C.avgError ≤ 1 / ((p : ℝ) + 1) from he).trans hp.le
    · exact he

/-- Under the lower-bound promise, equality asks for a finite code at each
precision, not one code attaining the threshold exactly. -/
theorem eq_threshold_iff_forall_code_witness (I : IndexInstance v) (k : ℕ) (z : Bool)
    (hk : (k : ℝ) ≤ (if z then ZeroErrorBroadcastRate I else BroadcastRate I)) :
    (if z then ZeroErrorBroadcastRate I else BroadcastRate I) = (k : ℝ) ↔
      ∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode I t b), p ≤ t ∧ C.ThresholdWitness z k p := by
  rw [← broadcastAchievable_nat_iff, broadcastAchievable_iff_rate_le]
  exact ⟨Eq.le, fun h => le_antisymm h hk⟩

/-! ## Matroids on a labelled finite ground set -/

/-- The rank axioms; nonnegativity is in the codomain and the empty-set rank is forced. -/
structure FiniteMatroid (m : ℕ) where
  rank : Finset (Fin m) → ℕ
  rank_le_card : ∀ S, rank S ≤ S.card
  rank_mono : ∀ {S T}, S ⊆ T → rank S ≤ rank T
  rank_submod : ∀ S T, rank (S ∪ T) + rank (S ∩ T) ≤ rank S + rank T

namespace FiniteMatroid

variable (M : FiniteMatroid m)

def Indep (I : Finset (Fin m)) : Prop := M.rank I = I.card

def IsCircuit (C : Finset (Fin m)) : Prop :=
  ¬ M.Indep C ∧ ∀ S, S ⊂ C → M.Indep S

def IsBasis (B : Finset (Fin m)) : Prop :=
  M.Indep B ∧ B.card = M.rank Finset.univ

instance (I : Finset (Fin m)) : Decidable (M.Indep I) := by unfold Indep; infer_instance
instance (C : Finset (Fin m)) : Decidable (M.IsCircuit C) := by unfold IsCircuit; infer_instance
instance (B : Finset (Fin m)) : Decidable (M.IsBasis B) := by unfold IsBasis; infer_instance

def circuits : Finset (Finset (Fin m)) := Finset.univ.filter M.IsCircuit
def bases : Finset (Finset (Fin m)) := Finset.univ.filter M.IsBasis

@[simp] theorem mem_circuits {C} : C ∈ M.circuits ↔ M.IsCircuit C := by simp [circuits]
@[simp] theorem mem_bases {B} : B ∈ M.bases ↔ M.IsBasis B := by simp [bases]

/-- Nonempty, with neither coloops nor loops. -/
structure Reduced : Prop where
  pos : 0 < m
  incident : ∀ e, ∃ C ∈ M.circuits, e ∈ C
  size : ∀ C ∈ M.circuits, 2 ≤ C.card

@[simp] theorem rank_empty : M.rank ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa only [Finset.card_empty] using M.rank_le_card ∅)

theorem Indep.subset {M : FiniteMatroid m} {I J : Finset (Fin m)} (hi : M.Indep I)
    (h : J ⊆ I) : M.Indep J := by
  have hsub := M.rank_submod J (I \ J)
  rw [Finset.union_sdiff_of_subset h, hi] at hsub
  have := M.rank_le_card (I \ J)
  have := Finset.card_sdiff_add_card_eq_card h
  have := M.rank_le_card J
  unfold Indep
  omega

theorem IsCircuit.erase_indep {M : FiniteMatroid m} {C : Finset (Fin m)} {e : Fin m}
    (hc : M.IsCircuit C) (he : e ∈ C) : M.Indep (C.erase e) :=
  hc.2 _ (Finset.erase_ssubset he)

theorem IsCircuit.rank_erase {M : FiniteMatroid m} {C : Finset (Fin m)} {e : Fin m}
    (hc : M.IsCircuit C) (he : e ∈ C) : M.rank (C.erase e) = M.rank C := by
  have h := hc.erase_indep he
  have hne := hc.1
  have := M.rank_le_card C
  have := M.rank_mono (Finset.erase_subset e C)
  have := Finset.card_erase_of_mem he
  unfold Indep at h hne
  omega

theorem exists_circuit_insert {I : Finset (Fin m)} {e : Fin m} (hi : M.Indep I)
    (h : ¬ M.Indep (insert e I)) : ∃ C ∈ M.circuits, e ∈ C ∧ C ⊆ insert e I := by
  let F := (insert e I).powerset.filter (fun S => ¬ M.Indep S)
  have mem (S) : S ∈ F ↔ S ⊆ insert e I ∧ ¬ M.Indep S := by simp [F]
  obtain ⟨C, hC, hmin⟩ := F.exists_min_image Finset.card
    ⟨insert e I, (mem _).mpr ⟨Finset.Subset.refl _, h⟩⟩
  obtain ⟨hsub, hdep⟩ := (mem _).mp hC
  refine ⟨C, (M.mem_circuits).mpr ⟨hdep, ?_⟩, ?_, hsub⟩
  · intro S hs
    by_contra hd
    exact (Finset.card_lt_card hs).not_ge (hmin S ((mem S).mpr ⟨hs.1.trans hsub, hd⟩))
  · by_contra he
    apply hdep
    apply hi.subset
    intro a ha
    exact (Finset.mem_insert.mp (hsub ha)).resolve_left (fun h => he (h ▸ ha))

/-- Extend an independent set to a basis of the restriction to `S`. -/
theorem exists_basis_between {I S : Finset (Fin m)} (hi : M.Indep I)
    (his : I ⊆ S) : ∃ B, I ⊆ B ∧ B ⊆ S ∧ M.Indep B ∧ B.card = M.rank S := by
  let F := S.powerset.filter (fun B => I ⊆ B ∧ M.Indep B)
  have mem (B) : B ∈ F ↔ B ⊆ S ∧ I ⊆ B ∧ M.Indep B := by simp [F]
  obtain ⟨B, hB, hmax⟩ := F.exists_max_image Finset.card
    ⟨I, (mem _).mpr ⟨his, Finset.Subset.refl _, hi⟩⟩
  obtain ⟨hbs, hib, hind⟩ := (mem _).mp hB
  refine ⟨B, hib, hbs, hind, ?_⟩
  have hstep (e : Fin m) (he : e ∈ S) : M.rank (insert e B) ≤ M.rank B := by
    by_cases hb : e ∈ B
    · rw [Finset.insert_eq_of_mem hb]
    have hne : ¬ M.Indep (insert e B) := by
      intro h
      have hle := hmax _ ((mem _).mpr ⟨Finset.insert_subset he hbs,
        hib.trans (Finset.subset_insert _ _), h⟩)
      simp [Finset.card_insert_of_notMem hb] at hle
    have := M.rank_le_card (insert e B)
    have := Finset.card_insert_of_notMem hb
    unfold Indep at hind hne
    omega
  -- Submodularity propagates the one-element bound to every subset of `S`.
  have hflat (U : Finset (Fin m)) (hu : U ⊆ S) : M.rank (B ∪ U) ≤ M.rank B := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U _ ih =>
      obtain ⟨he, hu⟩ := Finset.insert_subset_iff.mp hu
      have hsub := M.rank_submod (B ∪ U) (insert e B)
      have hcap : B ⊆ (B ∪ U) ∩ insert e B :=
        Finset.subset_inter Finset.subset_union_left (Finset.subset_insert _ _)
      have heq : (B ∪ U) ∪ insert e B = B ∪ insert e U := by ext; simp; tauto
      rw [heq] at hsub
      have := M.rank_mono hcap
      have := hstep e he
      specialize ih hu
      omega
  have h := hflat S (Finset.Subset.refl _)
  rw [Finset.union_eq_right.mpr hbs] at h
  exact hind.symm.trans (le_antisymm (M.rank_mono hbs) h)

theorem exists_basis_extension {I : Finset (Fin m)} (hi : M.Indep I) :
    ∃ B, M.IsBasis B ∧ I ⊆ B := by
  obtain ⟨B, hib, _, hind, hr⟩ := M.exists_basis_between hi (Finset.subset_univ I)
  exact ⟨B, ⟨hind, hr⟩, hib⟩

theorem exists_basis_subset (S : Finset (Fin m)) :
    ∃ I, I ⊆ S ∧ M.Indep I ∧ I.card = M.rank S := by
  obtain ⟨I, _, h⟩ := M.exists_basis_between (I := ∅) (by simp [Indep]) (Finset.empty_subset S)
  exact ⟨I, h⟩

theorem isBasis_iff_maximal (B : Finset (Fin m)) :
    M.IsBasis B ↔ M.Indep B ∧ ∀ T, B ⊆ T → M.Indep T → T = B := by
  constructor
  · intro hb
    refine ⟨hb.1, fun T hbt ht => ?_⟩
    apply (Finset.eq_of_subset_of_card_le hbt _).symm
    rw [← ht, hb.2]
    exact M.rank_mono (Finset.subset_univ _)
  · rintro ⟨hi, hmax⟩
    obtain ⟨T, ht, hbt⟩ := M.exists_basis_extension hi
    exact hmax T hbt ht.1 ▸ ht

/-- Adding a single element outside a basis creates exactly one circuit. -/
theorem IsBasis.existsUnique_fundamentalCircuit {M : FiniteMatroid m} {B : Finset (Fin m)}
    (hb : M.IsBasis B) {e : Fin m} (he : e ∉ B) :
    ∃! C, C ∈ M.circuits ∧ C ⊆ insert e B := by
  have hdep : ¬ M.Indep (insert e B) := by
    intro h
    have hr := M.rank_mono (Finset.subset_univ (insert e B))
    rw [h, Finset.card_insert_of_notMem he, hb.2] at hr
    exact Nat.not_succ_le_self _ hr
  obtain ⟨C, hC, heC, hCB⟩ := M.exists_circuit_insert hb.1 hdep
  refine ⟨C, ⟨hC, hCB⟩, ?_⟩
  rintro D ⟨hD, hDB⟩
  have hc := M.mem_circuits.mp hC
  have hd := M.mem_circuits.mp hD
  by_contra hne
  -- The intersection is independent, as is the union after deleting `e`.
  have hint : M.Indep (D ∩ C) := by
    refine hd.2 _ ⟨Finset.inter_subset_left, fun hsub => ?_⟩
    have hDC := hsub.trans Finset.inter_subset_right
    exact hd.1 (hc.2 _ ⟨hDC, fun hCD => hne (Finset.Subset.antisymm hDC hCD)⟩)
  have hu := hb.1.subset (Finset.subset_insert_iff.mp (Finset.union_subset hDB hCB))
  have := M.rank_mono (Finset.erase_subset e (D ∪ C))
  have := Finset.card_erase_of_mem (Finset.mem_union_right D heC)
  have := Finset.card_union_add_card_inter D C
  have := M.rank_submod D C
  have := (M.rank_le_card C).lt_of_ne hc.1
  have := (M.rank_le_card D).lt_of_ne hd.1
  unfold Indep at hint hu
  omega

end FiniteMatroid

/-! ## Finite joint entropy vectors and their closure -/

open scoped Classical

/-- The finite Pi metric on profiles is the sup metric over all subsets. -/
abbrev Profile (m : ℕ) := Finset (Fin m) → ℝ

/-- Expected surprisal of the observed atom of `X` restricted to `S`, in bits.
Only the sample space must be finite: all coordinate ranges are then finite. -/
noncomputable def entropyProfile {Ω A : Type} [Fintype Ω] (p : Ω → ℝ)
    (X : Ω → Fin m → A) (S : Finset (Fin m)) : ℝ :=
  -∑ ω, p ω * Real.logb 2 (∑ η ∈ Finset.univ.filter (fun η => ∀ i ∈ S, X η i = X ω i), p η)

noncomputable def uniformProfile {Ω A : Type} [Fintype Ω] (X : Ω → Fin m → A) : Profile m :=
  entropyProfile (fun _ => (Fintype.card Ω : ℝ)⁻¹) X

def entropicProfiles (m : ℕ) : Set (Profile m) :=
  {h | ∃ (Ω A : Type) (_ : Fintype Ω) (p : Ω → ℝ) (X : Ω → Fin m → A),
    (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ h = entropyProfile p X}

def entropyCone (m : ℕ) : Set (Profile m) := closure (entropicProfiles m)

theorem zero_mem_entropicProfiles (m : ℕ) : (0 : Profile m) ∈ entropicProfiles m := by
  refine ⟨Unit, Unit, inferInstance, fun _ => 1, fun _ _ => (), fun _ => zero_le_one, by simp, ?_⟩
  funext S
  simp [entropyProfile]

theorem entropicProfiles_nonempty (m : ℕ) : (entropicProfiles m).Nonempty :=
  ⟨_, zero_mem_entropicProfiles m⟩

noncomputable def FiniteMatroid.rankProfile (M : FiniteMatroid m) : Profile m :=
  fun S => (M.rank S : ℝ)

noncomputable def FiniteMatroid.entropyDistance (M : FiniteMatroid m) : ℝ :=
  Metric.infDist M.rankProfile (entropyCone m)

theorem FiniteMatroid.entropyDistance_nonneg (M : FiniteMatroid m) : 0 ≤ M.entropyDistance :=
  Metric.infDist_nonneg

/-- The distance is unchanged if one approximates by actual finite laws. -/
theorem FiniteMatroid.exists_entropicProfile (M : FiniteMatroid m) {ξ : ℝ}
    (h : M.entropyDistance < ξ) :
    ∃ f ∈ entropicProfiles m, ∀ S, |M.rankProfile S - f S| < ξ := by
  rw [entropyDistance, entropyCone, Metric.infDist_closure] at h
  obtain ⟨f, hf, hd⟩ := (Metric.infDist_lt_iff (entropicProfiles_nonempty m)).mp h
  exact ⟨f, hf, fun S => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ S).trans_lt hd⟩

/-- Strict sup-distance bounds can be witnessed by a finite joint law itself. -/
theorem FiniteMatroid.entropyDistance_lt_iff (M : FiniteMatroid m) {ξ : ℝ} :
    M.entropyDistance < ξ ↔ ∃ f ∈ entropicProfiles m, ∀ S, |M.rankProfile S - f S| < ξ := by
  refine ⟨M.exists_entropicProfile, ?_⟩
  rintro ⟨f, hf, h⟩
  refine (Metric.infDist_le_dist_of_mem (subset_closure hf)).trans_lt ?_
  simpa only [dist_pi_lt_iff ((abs_nonneg _).trans_lt (h ∅)), Real.dist_eq] using h

/-- At the endpoint the witness is in the closure, not necessarily a finite law. -/
theorem FiniteMatroid.entropyDistance_le_iff (M : FiniteMatroid m) {δ : ℝ} :
    M.entropyDistance ≤ δ ↔ ∃ f ∈ entropyCone m, ∀ S, |M.rankProfile S - f S| ≤ δ := by
  constructor
  · intro hd
    obtain ⟨f, hf, heq⟩ := isClosed_closure.exists_infDist_eq_dist
      (entropicProfiles_nonempty m).closure M.rankProfile
    refine ⟨f, hf, fun S => ?_⟩
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ S).trans (heq.ge.trans hd)
  · rintro ⟨f, hf, h⟩
    refine (Metric.infDist_le_dist_of_mem hf).trans ?_
    simpa only [dist_pi_le_iff ((abs_nonneg _).trans (h ∅)), Real.dist_eq] using h

/-- Almost entropic means zero sup-distance from the closed entropy region. -/
def AlmostEntropic (M : FiniteMatroid m) : Prop := M.entropyDistance = 0

theorem almostEntropic_iff (M : FiniteMatroid m) :
    AlmostEntropic M ↔ M.rankProfile ∈ entropyCone m := by
  rw [AlmostEntropic, FiniteMatroid.entropyDistance, entropyCone, Metric.infDist_closure]
  exact (Metric.mem_closure_iff_infDist_zero (entropicProfiles_nonempty m)).symm

theorem almostEntropic_iff_forall_pos (M : FiniteMatroid m) :
    AlmostEntropic M ↔ ∀ ε : ℝ, 0 < ε → ∃ f ∈ entropicProfiles m,
      ∀ S, |M.rankProfile S - f S| < ε := by
  rw [almostEntropic_iff, entropyCone, Metric.mem_closure_iff]
  exact forall_congr' fun ε => forall_congr' fun hε => by
    simp only [dist_pi_lt_iff hε, Real.dist_eq]

/-! Normalizing a finite entropy vector need not give another finite entropy
vector. We justify normalization in the closure by flagging independent copies. -/

section Normalization

open Filter Topology

variable {Ω A : Type} [Fintype Ω]

private noncomputable def atomMass (p : Ω → ℝ) (X : Ω → Fin m → A)
    (S : Finset (Fin m)) (ω : Ω) : ℝ :=
  ∑ η ∈ Finset.univ.filter (fun η => ∀ i ∈ S, X η i = X ω i), p η

private theorem entropyProfile_eq (p : Ω → ℝ) (X : Ω → Fin m → A) (S : Finset (Fin m)) :
    entropyProfile p X S = -∑ ω, p ω * Real.logb 2 (atomMass p X S ω) := rfl

private theorem atomMass_pos {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {x : Ω} (hx : p x ≠ 0)
    (X : Ω → Fin m → A) (S : Finset (Fin m)) : 0 < atomMass p X S x :=
  lt_of_lt_of_le ((hp x).lt_of_ne hx.symm)
    (Finset.single_le_sum (f := p) (fun i _ => hp i) (by simp))

/-- Independent product of two finite joint laws. -/
theorem add_mem_entropicProfiles {f g : Profile m} (hf : f ∈ entropicProfiles m)
    (hg : g ∈ entropicProfiles m) : f + g ∈ entropicProfiles m := by
  obtain ⟨U, B, _, p, X, hp, hp1, rfl⟩ := hf
  obtain ⟨V, D, _, q, Y, hq, hq1, rfl⟩ := hg
  let P (z : U × V) := p z.1 * q z.2
  let Z (z : U × V) (i : Fin m) := (X z.1 i, Y z.2 i)
  refine ⟨U × V, B × D, inferInstance, P, Z, fun z => mul_nonneg (hp _) (hq _), ?_, ?_⟩
  · simp only [P, Fintype.sum_prod_type, ← Finset.mul_sum, hq1, mul_one, hp1]
  funext S
  have mass (x : U) (y : V) :
      atomMass P Z S (x, y) = atomMass p X S x * atomMass q Y S y := by
    simp only [atomMass, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, Z, Prod.mk.injEq, forall_and, ite_and]
    rw [ite_mul, zero_mul, mul_ite_zero]
  have term (x : U) (y : V) :
      P (x, y) * Real.logb 2 (atomMass P Z S (x, y)) =
        p x * Real.logb 2 (atomMass p X S x) * q y +
        p x * (q y * Real.logb 2 (atomMass q Y S y)) := by
    by_cases hx : p x = 0
    · simp [P, hx]
    by_cases hy : q y = 0
    · simp [P, hy]
    rw [mass, Real.logb_mul (atomMass_pos hp hx X S).ne' (atomMass_pos hq hy Y S).ne']
    dsimp [P]
    ring
  simp only [Pi.add_apply, entropyProfile_eq, Fintype.sum_prod_type, term,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, hq1, one_mul, mul_one]
  ring

theorem nsmul_mem_entropicProfiles {f : Profile m} (hf : f ∈ entropicProfiles m) (n : ℕ) :
    n • f ∈ entropicProfiles m := by
  induction n with
  | zero => rw [zero_smul]; exact zero_mem_entropicProfiles m
  | succ n ih => rw [succ_nsmul]; exact add_mem_entropicProfiles ih hf

/-- With probability `q`, reveal the original tuple, otherwise a shared blank symbol.
Precisely the nonempty projections reveal the flag. -/
private theorem flagged_mem {f : Profile m} (hf : f ∈ entropicProfiles m)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (fun S => q * f S + if S = ∅ then 0 else Real.binEntropy q / Real.log 2) ∈
      entropicProfiles m := by
  obtain ⟨U, B, _, p, X, hp, hp1, rfl⟩ := hf
  let P : Option U → ℝ := fun x => x.elim (1 - q) (fun y => q * p y)
  let Z (x : Option U) (i : Fin m) := x.map (fun y => X y i)
  have hP : ∑ x, P x = 1 := by
    rw [Fintype.sum_option]
    change 1 - q + ∑ x, q * p x = 1
    rw [← Finset.mul_sum, hp1, mul_one, sub_add_cancel]
  refine ⟨Option U, Option B, inferInstance, P, Z, ?_, hP, ?_⟩
  · rintro (_ | x)
    · exact sub_nonneg.mpr hq1
    · exact mul_nonneg hq.le (hp x)
  funext S
  by_cases hS : S = ∅
  · subst S
    simp [entropyProfile, hp1, hP]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  have hne (x : U) : ¬ ∀ j ∈ S, Z (some x) j = Z none j := fun h => by
    have he := h i hi
    simp [Z] at he
  have hnone : atomMass P Z S none = 1 - q := by
    rw [atomMass, Finset.sum_filter, Fintype.sum_option]
    simp [hne, P]
  have hsome (x : U) : atomMass P Z S (some x) = q * atomMass p X S x := by
    have h : ¬ ∀ j ∈ S, Z none j = Z (some x) j := fun e => hne x (fun j hj => (e j hj).symm)
    rw [atomMass, Finset.sum_filter, Fintype.sum_option, ite_eq_right h, zero_add,
      atomMass, Finset.sum_filter, Finset.mul_sum]
    simp [P, Z, mul_ite]
  have term (x : U) :
      P (some x) * Real.logb 2 (atomMass P Z S (some x)) =
        p x * (q * Real.logb 2 q) + q * (p x * Real.logb 2 (atomMass p X S x)) := by
    by_cases hx : p x = 0
    · simp [P, hx]
    rw [hsome, Real.logb_mul hq.ne' (atomMass_pos hp hx X S).ne']
    dsimp [P]
    ring
  have hbin : Real.binEntropy q / Real.log 2 =
      -(q * Real.logb 2 q) - (1 - q) * Real.logb 2 (1 - q) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]
    simp only [Real.logb]
    ring
  simp only [ite_eq_right hS, entropyProfile_eq, Fintype.sum_option, hnone, term,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp1, one_mul]
  rw [hbin]
  dsimp only [P, Option.elim_none]
  ring

/-- A positive multiple of a finite entropy vector belongs to the closure. -/
theorem smul_mem_entropyCone {f : Profile m} (hf : f ∈ entropicProfiles m)
    {c : ℝ} (hc : 0 < c) : c • f ∈ entropyCone m := by
  let q (n : ℕ) := c / n
  let g (n : ℕ) : Profile m := fun S =>
    c * f S + if S = ∅ then 0 else Real.binEntropy (q n) / Real.log 2
  have hq : Tendsto q atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have hg : Tendsto g atTop (𝓝 (c • f)) := by
    refine tendsto_pi_nhds.mpr fun S => ?_
    by_cases hS : S = ∅
    · simp [g, hS]
    have hb := ((Real.binEntropy_continuous.tendsto 0).comp hq).div_const (Real.log 2)
    simpa [g, hS, Function.comp_def] using hb.const_add (c * f S)
  refine mem_closure_of_tendsto hg ?_
  filter_upwards [eventually_gt_atTop 0, hq.eventually_lt_const zero_lt_one] with n hn hnq
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := flagged_mem (nsmul_mem_entropicProfiles hf n) (div_pos hc hn') hnq.le
  simpa only [g, q, Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ c hn'.ne'] using h

theorem uniformProfile_mem (X : Ω → Fin m → A) [Nonempty Ω] :
    uniformProfile X ∈ entropicProfiles m := by
  refine ⟨Ω, A, inferInstance, fun _ => (Fintype.card Ω : ℝ)⁻¹, X,
    fun _ => by positivity, ?_, rfl⟩
  simp [Fintype.card_ne_zero]

theorem normalized_uniform_mem [Nonempty Ω] (X : Ω → Fin m → A) {t : ℕ} (ht : 0 < t) :
    (fun S => uniformProfile X S / (t : ℝ)) ∈ entropyCone m := by
  have h := smul_mem_entropyCone (uniformProfile_mem X) (inv_pos.mpr (Nat.cast_pos.mpr ht))
  simpa only [Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

end Normalization

/-! ## Cone operations and one-sided rank errors -/

theorem entropyCone_empty {f : Profile m} (hf : f ∈ entropyCone m) : f ∅ = 0 := by
  refine closure_minimal (t := {g : Profile m | g ∅ = 0}) ?_
    (isClosed_eq (continuous_apply _) continuous_const) hf
  rintro _ ⟨Ω, A, _, p, X, _, hp, rfl⟩
  simp [entropyProfile, hp]

theorem add_mem_entropyCone {f g : Profile m} (hf : f ∈ entropyCone m)
    (hg : g ∈ entropyCone m) : f + g ∈ entropyCone m := by
  have h : Set.MapsTo (fun p : Profile m × Profile m => p.1 + p.2)
      (entropicProfiles m ×ˢ entropicProfiles m) (entropicProfiles m) :=
    fun _ hp => add_mem_entropicProfiles hp.1 hp.2
  exact h.closure (continuous_fst.add continuous_snd)
    (show (f, g) ∈ closure (entropicProfiles m ×ˢ entropicProfiles m) by
      rw [closure_prod_eq]; exact ⟨hf, hg⟩)

theorem smul_mem_entropyCone_of_nonneg {f : Profile m} (hf : f ∈ entropyCone m)
    {c : ℝ} (hc : 0 ≤ c) : c • f ∈ entropyCone m := by
  rcases hc.eq_or_lt with he | hp
  · rw [← he, zero_smul]
    exact subset_closure (zero_mem_entropicProfiles m)
  have hcont : Continuous (fun g : Profile m => c • g) := continuous_const_smul c
  have hclosed : IsClosed (entropyCone m) := isClosed_closure
  exact closure_minimal (fun _ hg => smul_mem_entropyCone hg hp) (hclosed.preimage hcont) hf

/-- A fair bit seen by every coordinate, scaled by `c`. -/
theorem sharedBit_mem_entropyCone (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (fun S => if S = ∅ then 0 else c) ∈ entropyCone m := by
  have hbit := flagged_mem (zero_mem_entropicProfiles m) (q := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num)
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h := smul_mem_entropyCone_of_nonneg (subset_closure hbit) hc
  simpa [Pi.smul_def, mul_ite, hlog] using h

/-- A shared bit of weight `δ / 2` centers a one-sided error on every nonempty projection. -/
theorem FiniteMatroid.two_mul_entropyDistance_le_of_one_sided (M : FiniteMatroid m)
    {f : Profile m} (hf : f ∈ entropyCone m) {δ : ℝ}
    (h : ∀ S, M.rankProfile S - δ ≤ f S ∧ f S ≤ M.rankProfile S) :
    2 * M.entropyDistance ≤ δ := by
  have hδ : 0 ≤ δ := by linarith [(h ∅).1, (h ∅).2]
  have hd : 0 ≤ δ / 2 := by positivity
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2), M.entropyDistance_le_iff]
  refine ⟨_, add_mem_entropyCone hf (sharedBit_mem_entropyCone m hd), ?_⟩
  intro S
  by_cases hs : S = ∅
  · subst S
    simpa [rankProfile, entropyCone_empty hf] using hd
  · simp only [Pi.add_apply, ite_eq_right hs, abs_le]
    obtain ⟨hl, hu⟩ := h S
    constructor <;> linarith

/-! ## Effective questions on explicit finite tables -/

abbrev RawIndex := ℕ × List Bool
abbrev RawMatroid := ℕ × List ℕ

/-- Number of receivers and the row-major adjacency matrix. -/
def IndexInstance.toRaw (I : IndexInstance v) : RawIndex :=
  (v, List.ofFn fun a : Fin (v * v) =>
    let ij := (finProdFinEquiv (m := v) (n := v)).symm a
    decide (ij.2 ∈ I.side ij.1))

/-- Ground-set size and the ranks of all subsets in binary-mask order. -/
def FiniteMatroid.toRaw (M : FiniteMatroid m) : RawMatroid :=
  (m, List.ofFn fun a : Fin (2 ^ m) => M.rank (Finset.univ.filter fun i => a.val.testBit i.val))

theorem IndexInstance.toRaw_injective : Function.Injective (@IndexInstance.toRaw v) := by
  rintro ⟨S, _⟩ ⟨T, _⟩ h
  have hrows := congrArg Prod.snd h
  simp only [IndexInstance.toRaw, List.ofFn_inj] at hrows
  have hst : S = T := by
    funext i
    ext j
    simpa only [Equiv.symm_apply_apply, decide_eq_decide] using
      congrFun hrows (finProdFinEquiv (i, j))
  subst T
  rfl

/-- Binary-mask enumeration, with the inverse given by the indicator's base-two digits. -/
def MatroidTable.subsets (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) :=
  Equiv.ofRightInverseOfCardLE (by simp)
    (fun a => Finset.univ.filter fun i : Fin m => a.val.testBit i.val)
    (fun S => finFunctionFinEquiv fun i => if i ∈ S then (1 : Fin 2) else 0) fun S => by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      let f : Fin m → Fin 2 := fun j => if j ∈ S then 1 else 0
      change (finFunctionFinEquiv.symm (finFunctionFinEquiv f) i).val = 1 ↔ i ∈ S
      rw [Equiv.symm_apply_apply]
      by_cases hi : i ∈ S <;> simp [f, hi]

theorem FiniteMatroid.toRaw_injective : Function.Injective (@FiniteMatroid.toRaw m) := by
  rintro ⟨r, _, _, _⟩ ⟨s, _, _, _⟩ h
  have htab := congrArg Prod.snd h
  simp only [FiniteMatroid.toRaw, List.ofFn_inj] at htab
  have hrs : r = s := by
    funext S
    obtain ⟨a, rfl⟩ := (MatroidTable.subsets m).surjective S
    exact congrFun htab a
  subst s
  rfl

/-- No uniform total recognizer of almost-entropic matroids from their rank tables. -/
def AlmostEntropicUndecidable : Prop :=
  ¬ ∃ d : RawMatroid → Bool, Computable d ∧
    ∀ {m : ℕ} (M : FiniteMatroid m), d M.toRaw = true ↔ AlmostEntropic M

/-- No uniform total test for equality with a promised positive integer lower bound.
No correctness is required on malformed tables or outside the promise. -/
def IndexThresholdUndecidableFor (β : ∀ {v : ℕ}, IndexInstance v → ℝ) : Prop :=
  ¬ ∃ d : RawIndex → ℕ → Bool, Computable₂ d ∧
    ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) ≤ β I →
      (d I.toRaw k = true ↔ β I = (k : ℝ))

/-- Stronger promise formulation: the machine may diverge off the promise. -/
def IndexPromiseThresholdUndecidableFor (β : ∀ {v : ℕ}, IndexInstance v → ℝ) : Prop :=
  ¬ ∃ d : RawIndex → ℕ →. Bool, Partrec₂ d ∧
    ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) ≤ β I →
      ∃ y ∈ d I.toRaw k, y = true ↔ β I = (k : ℝ)

theorem IndexPromiseThresholdUndecidableFor.total {β : ∀ {v : ℕ}, IndexInstance v → ℝ}
    (h : IndexPromiseThresholdUndecidableFor β) : IndexThresholdUndecidableFor β := by
  rintro ⟨d, hd, hspec⟩
  exact h ⟨_, hd.partrec₂, fun I k hk hp => ⟨_, Part.mem_some _, hspec I k hk hp⟩⟩

/-- No single algorithm returns a dyadic approximation at every requested precision.
Undecidability of equality at a threshold alone does not imply this assertion. -/
def IndexNumericalUncomputableFor (β : ∀ {v : ℕ}, IndexInstance v → ℝ) : Prop :=
  ¬ ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
    ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
      |(f I.toRaw n : ℝ) / 2 ^ n - β I| ≤ 1 / 2 ^ n

def IndexThresholdUndecidable : Prop := IndexThresholdUndecidableFor BroadcastRate
def ZeroErrorIndexThresholdUndecidable : Prop := IndexThresholdUndecidableFor ZeroErrorBroadcastRate

def IndexPromiseThresholdUndecidable : Prop := IndexPromiseThresholdUndecidableFor BroadcastRate
def ZeroErrorIndexPromiseThresholdUndecidable : Prop :=
  IndexPromiseThresholdUndecidableFor ZeroErrorBroadcastRate

def IndexNumericalUncomputable : Prop := IndexNumericalUncomputableFor BroadcastRate
def ZeroErrorIndexNumericalUncomputable : Prop := IndexNumericalUncomputableFor ZeroErrorBroadcastRate

/-! ## Validation and decoding of finite inputs -/

private theorem primrec_nat_pow : Primrec₂ (fun x y : ℕ => x ^ y) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

open Primrec in
private theorem primrec_all_lt {α : Type} [Primcodable α] {n : α → ℕ} {p : ℕ → α → Prop}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun x => ∀ i < n x, p i x :=
  (hp.forall_mem_list.comp (list_range.comp hn) Primrec.id).of_eq fun _ => by simp

/-- Square adjacency table with a false diagonal, including the empty graph. -/
def IsValidRawIndex (r : RawIndex) : Prop :=
  r.2.length = r.1 * r.1 ∧ ∀ i < r.1, r.2[i + r.1 * i]? = some false

instance : DecidablePred IsValidRawIndex := fun _ => by unfold IsValidRawIndex; infer_instance

open Primrec in
theorem primrecPred_isValidRawIndex : PrimrecPred IsValidRawIndex := by
  refine (Primrec.eq.comp (list_length.comp snd) (nat_mul.comp fst fst)).and
    (primrec_all_lt fst ?_)
  exact Primrec.eq.comp (list_getElem?.comp (snd.comp snd)
    (nat_add.comp fst (nat_mul.comp (fst.comp snd) fst))) (const (some false))

theorem IndexInstance.toRaw_entry (I : IndexInstance v) (i j : Fin v) :
    I.toRaw.2[j.val + v * i.val]? = some (decide (j ∈ I.side i)) := by
  change I.toRaw.2[(finProdFinEquiv (i, j)).val]? = _
  simp only [toRaw, List.getElem?_ofFn, dite_eq_left (finProdFinEquiv (i, j)).isLt,
    Fin.eta, Equiv.symm_apply_apply]

private theorem IndexInstance.mem_side_iff_toRaw (I : IndexInstance v) (i j : Fin v) :
    j ∈ I.side i ↔ I.toRaw.2[j.val + v * i.val]? = some true := by
  simp [I.toRaw_entry]

theorem IndexInstance.isValid_toRaw (I : IndexInstance v) : IsValidRawIndex I.toRaw := by
  refine ⟨List.length_ofFn, fun i hi => ?_⟩
  exact (I.toRaw_entry ⟨i, hi⟩ ⟨i, hi⟩).trans (congrArg some (decide_eq_false (I.no_self _)))

def IndexInstance.ofValidRaw (s : {r : RawIndex // IsValidRawIndex r}) : IndexInstance s.val.1 where
  side i := Finset.univ.filter fun j => s.val.2[j.val + s.val.1 * i.val]? = some true
  no_self i := by simp [s.property.2 i.val i.isLt]

theorem IndexInstance.toRaw_ofValidRaw (s : {r : RawIndex // IsValidRawIndex r}) :
    (ofValidRaw s).toRaw = s.val := by
  refine Prod.ext rfl (List.ext_getElem (List.length_ofFn.trans s.property.1.symm) ?_)
  intro i h₁ h₂
  rw [Bool.eq_iff_iff]
  simp only [toRaw, List.getElem_ofFn, decide_eq_true_eq, ofValidRaw,
    Finset.mem_filter, Finset.mem_univ, true_and]
  let k : Fin (s.val.1 * s.val.1) := ⟨i, h₂.trans_eq s.property.1⟩
  let p : Fin s.val.1 × Fin s.val.1 := finProdFinEquiv.symm k
  change s.val.2[(finProdFinEquiv p).val]? = some true ↔ _
  rw [show finProdFinEquiv p = k from finProdFinEquiv.apply_symm_apply k]
  simp only [k, List.getElem?_eq_getElem h₂, Option.some.injEq]

theorem isValidRawIndex_iff (r : RawIndex) :
    IsValidRawIndex r ↔ ∃ I : IndexInstance r.1, I.toRaw = r := by
  refine ⟨fun h => ⟨_, IndexInstance.toRaw_ofValidRaw ⟨r, h⟩⟩, ?_⟩
  rintro ⟨I, he⟩
  exact he ▸ I.isValid_toRaw

namespace MatroidTable

theorem mem_subsets (a : Fin (2 ^ m)) (i : Fin m) :
    i ∈ subsets m a ↔ a.val.testBit i.val = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem card_subsets (a : Fin (2 ^ m)) :
    (subsets m a).card = ((List.range m).filter a.val.testBit).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ => Fin.ext) ?_
  · intro i hi
    simpa only [List.mem_toFinset, List.mem_filter, List.mem_range] using
      And.intro i.isLt ((mem_subsets a i).mp hi)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, (mem_subsets a _).mpr hi.2, rfl⟩

theorem subsets_and (a b : Fin (2 ^ m)) :
    subsets m ⟨a.val &&& b.val, Nat.and_lt_two_pow _ b.isLt⟩ = subsets m a ∩ subsets m b := by
  ext; simp [mem_subsets]

theorem subsets_or (a b : Fin (2 ^ m)) :
    subsets m ⟨a.val ||| b.val, Nat.or_lt_two_pow a.isLt b.isLt⟩ = subsets m a ∪ subsets m b := by
  ext; simp [mem_subsets]

open Primrec

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  primrec_nat_pow.comp (const 2) Primrec.id

private theorem primrec_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (primrec_two_pow.comp snd)) (const 2))
    (const 1)).decide.to₂.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

private theorem primrec_card : Primrec₂ fun m a : ℕ => ((List.range m).filter a.testBit).length := by
  have h : PrimrecRel fun i a : ℕ => a.testBit i = true :=
    Primrec.eq.comp (primrec_testBit.comp snd fst) (const true)
  exact (list_length.comp (h.listFilter.comp (list_range.comp fst) snd)).to₂.of_eq
    fun _ _ => by simp

-- Equality with a bitwise result can be checked below a bound on all three bit lengths.
private theorem primrec_bitOp {op : Bool → Bool → Bool} {f : ℕ → ℕ → ℕ} (hop : Primrec₂ op)
    (bits : ∀ a b i, (f a b).testBit i = op (a.testBit i) (b.testBit i))
    (bound : ∀ {a b n}, a < 2 ^ n → b < 2 ^ n → f a b < 2 ^ n) :
    Primrec₂ f := by
  have small {a i : ℕ} (h : a ≤ i) : a < 2 ^ i := h.trans_lt Nat.lt_two_pow_self
  refine Primrec.of_graph ⟨_, primrec_two_pow.comp nat_add, fun p =>
    (bound (small (Nat.le_add_right p.1 p.2)) (small (Nat.le_add_left p.2 p.1))).le⟩ ?_
  have check : PrimrecPred fun p : (ℕ × ℕ) × ℕ => ∀ i < p.1.1 + p.1.2 + p.2,
      op (p.1.1.testBit i) (p.1.2.testBit i) = p.2.testBit i :=
    primrec_all_lt (nat_add.comp (nat_add.comp (fst.comp fst) (snd.comp fst)) snd)
      (Primrec.eq.comp (hop.comp (primrec_testBit.comp (fst.comp (fst.comp snd)) fst)
        (primrec_testBit.comp (snd.comp (fst.comp snd)) fst))
        (primrec_testBit.comp (snd.comp snd) fst))
  refine check.of_eq ?_
  rintro ⟨⟨a, b⟩, z⟩
  change (∀ i < a + b + z, op (a.testBit i) (b.testBit i) = z.testBit i) ↔ f a b = z
  simp only [← bits]
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h _ _ => by rw [h]⟩
  by_cases hi : i < a + b + z
  · exact h i hi
  rw [Nat.testBit_lt_two_pow (bound (small (show a ≤ i by omega)) (small (show b ≤ i by omega))),
    Nat.testBit_lt_two_pow (small (show z ≤ i by omega))]

end MatroidTable

open MatroidTable

/-- Rank axioms on the complete table. Monotonicity is checked as `r(A ∩ B) ≤ r(B)`. -/
def IsValidRawMatroid (r : RawMatroid) : Prop :=
  let ρ := fun a => r.2.getD a 0
  r.2.length = 2 ^ r.1 ∧ ∀ a < 2 ^ r.1,
    ρ a ≤ ((List.range r.1).filter a.testBit).length ∧ ∀ b < 2 ^ r.1,
      ρ (a &&& b) ≤ ρ b ∧ ρ (a ||| b) + ρ (a &&& b) ≤ ρ a + ρ b

instance : DecidablePred IsValidRawMatroid := fun _ => by unfold IsValidRawMatroid; infer_instance

open Primrec in
theorem primrecPred_isValidRawMatroid : PrimrecPred IsValidRawMatroid := by
  have hAnd := primrec_bitOp Primrec.and Nat.testBit_and (fun _ hb => Nat.and_lt_two_pow _ hb)
  have hOr := primrec_bitOp Primrec.or Nat.testBit_or Nat.or_lt_two_pow
  have n : Primrec fun r : RawMatroid => 2 ^ r.1 := primrec_two_pow.comp fst
  refine (Primrec.eq.comp (list_length.comp snd) n).and <| primrec_all_lt n <|
    (nat_le.comp ((list_getD 0).comp (snd.comp snd) fst)
      (primrec_card.comp (fst.comp snd) fst)).and <| primrec_all_lt (n.comp snd) ?_
  have table : Primrec fun p : ℕ × ℕ × RawMatroid => p.2.2.2 := snd.comp (snd.comp snd)
  have hr₁ := (list_getD 0).comp table (fst.comp snd)
  have hr₂ := (list_getD 0).comp table fst
  have hmeet := (list_getD 0).comp table (hAnd.comp (fst.comp snd) fst)
  have hjoin := (list_getD 0).comp table (hOr.comp (fst.comp snd) fst)
  exact (nat_le.comp hmeet hr₂).and (nat_le.comp (nat_add.comp hjoin hmeet) (nat_add.comp hr₁ hr₂))

theorem FiniteMatroid.toRaw_rank (M : FiniteMatroid m) {a : ℕ} (ha : a < 2 ^ m) :
    M.toRaw.2.getD a 0 = M.rank (subsets m ⟨a, ha⟩) := by
  rw [List.getD_eq_getElem?_getD, toRaw, List.getElem?_ofFn, dite_eq_left ha]
  rfl

theorem FiniteMatroid.isValid_toRaw (M : FiniteMatroid m) : IsValidRawMatroid M.toRaw := by
  simp only [IsValidRawMatroid, show M.toRaw.1 = m from rfl]
  refine ⟨List.length_ofFn, fun a ha => ?_⟩
  rw [M.toRaw_rank ha, ← card_subsets (m := m) ⟨a, ha⟩]
  refine ⟨M.rank_le_card _, fun b hb => ?_⟩
  rw [M.toRaw_rank hb, M.toRaw_rank (Nat.and_lt_two_pow a hb),
    M.toRaw_rank (Nat.or_lt_two_pow ha hb), subsets_and ⟨a, ha⟩ ⟨b, hb⟩, subsets_or ⟨a, ha⟩ ⟨b, hb⟩]
  exact ⟨M.rank_mono Finset.inter_subset_right, M.rank_submod _ _⟩

def MatroidTable.rank (s : {r : RawMatroid // IsValidRawMatroid r}) (S : Finset (Fin s.val.1)) :=
  s.val.2[((subsets s.val.1).symm S).val]'(by rw [s.property.1]; exact Fin.isLt _)

theorem MatroidTable.rank_subsets (s : {r : RawMatroid // IsValidRawMatroid r})
    (a : Fin (2 ^ s.val.1)) : rank s (subsets s.val.1 a) = s.val.2.getD a.val 0 := by
  simp only [rank, Equiv.symm_apply_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (a.isLt.trans_eq s.property.1.symm), Option.getD_some]

def FiniteMatroid.ofValidRaw (s : {r : RawMatroid // IsValidRawMatroid r}) :
    FiniteMatroid s.val.1 where
  rank := MatroidTable.rank s
  rank_le_card := by
    intro S
    obtain ⟨a, rfl⟩ := (subsets _).surjective S
    rw [rank_subsets, card_subsets]
    exact (s.property.2 _ a.isLt).1
  rank_mono := by
    intro S T h
    obtain ⟨a, rfl⟩ := (subsets _).surjective S
    obtain ⟨b, rfl⟩ := (subsets _).surjective T
    rw [← Finset.inter_eq_left.mpr h, ← subsets_and, rank_subsets, rank_subsets]
    exact ((s.property.2 _ a.isLt).2 _ b.isLt).1
  rank_submod := by
    intro S T
    obtain ⟨a, rfl⟩ := (subsets _).surjective S
    obtain ⟨b, rfl⟩ := (subsets _).surjective T
    rw [← subsets_or, ← subsets_and, rank_subsets, rank_subsets, rank_subsets, rank_subsets]
    exact ((s.property.2 _ a.isLt).2 _ b.isLt).2

theorem FiniteMatroid.toRaw_ofValidRaw (s : {r : RawMatroid // IsValidRawMatroid r}) :
    (ofValidRaw s).toRaw = s.val := by
  refine Prod.ext rfl (List.ext_getElem (List.length_ofFn.trans s.property.1.symm) ?_)
  intro i h₁ h₂
  simp only [toRaw, List.getElem_ofFn]
  change MatroidTable.rank s (subsets _ ⟨i, h₂.trans_eq s.property.1⟩) = _
  simp only [rank_subsets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

theorem isValidRawMatroid_iff (r : RawMatroid) :
    IsValidRawMatroid r ↔ ∃ M : FiniteMatroid r.1, M.toRaw = r := by
  refine ⟨fun h => ⟨_, FiniteMatroid.toRaw_ofValidRaw ⟨r, h⟩⟩, ?_⟩
  rintro ⟨M, he⟩
  exact he ▸ M.isValid_toRaw

/-! ## Inputs of arbitrary size with their canonical encodings -/

abbrev AnyIndexInstance := Σ v, IndexInstance v
abbrev AnyFiniteMatroid := Σ m, FiniteMatroid m

def AnyIndexInstance.toRaw (I : AnyIndexInstance) := I.2.toRaw
def AnyFiniteMatroid.toRaw (M : AnyFiniteMatroid) := M.2.toRaw

def AnyIndexInstance.equivValidRaw : AnyIndexInstance ≃ {r : RawIndex // IsValidRawIndex r} where
  toFun I := ⟨I.toRaw, I.2.isValid_toRaw⟩
  invFun s := ⟨_, IndexInstance.ofValidRaw s⟩
  left_inv I := congrArg (Sigma.mk I.1) (IndexInstance.toRaw_injective
    (IndexInstance.toRaw_ofValidRaw ⟨I.toRaw, I.2.isValid_toRaw⟩))
  right_inv s := Subtype.ext (IndexInstance.toRaw_ofValidRaw s)

def AnyFiniteMatroid.equivValidRaw : AnyFiniteMatroid ≃ {r : RawMatroid // IsValidRawMatroid r} where
  toFun M := ⟨M.toRaw, M.2.isValid_toRaw⟩
  invFun s := ⟨_, FiniteMatroid.ofValidRaw s⟩
  left_inv M := congrArg (Sigma.mk M.1) (FiniteMatroid.toRaw_injective
    (FiniteMatroid.toRaw_ofValidRaw ⟨M.toRaw, M.2.isValid_toRaw⟩))
  right_inv s := Subtype.ext (FiniteMatroid.toRaw_ofValidRaw s)

instance : Primcodable {r : RawIndex // IsValidRawIndex r} :=
  Primcodable.subtype primrecPred_isValidRawIndex

instance : Primcodable {r : RawMatroid // IsValidRawMatroid r} :=
  Primcodable.subtype primrecPred_isValidRawMatroid

instance : Primcodable AnyIndexInstance := Primcodable.ofEquiv _ AnyIndexInstance.equivValidRaw
instance : Primcodable AnyFiniteMatroid := Primcodable.ofEquiv _ AnyFiniteMatroid.equivValidRaw

theorem AnyIndexInstance.primrec_toRaw : Primrec AnyIndexInstance.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

theorem AnyFiniteMatroid.primrec_toRaw : Primrec AnyFiniteMatroid.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

theorem AnyIndexInstance.computable_iff {α : Type*} [Primcodable α] (f : α → AnyIndexInstance) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff, ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

theorem AnyFiniteMatroid.computable_iff {α : Type*} [Primcodable α] (f : α → AnyFiniteMatroid) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff, ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

/-! ## Valid inputs versus total algorithms on raw tables -/

-- Decoding a malformed table may fail. Only in that case do we use the arbitrary outside value.
private theorem extend_computable {α ρ σ : Type} [Primcodable α] [Primcodable ρ] [Primcodable σ]
    (encode : α → ρ) (he : ∀ a, Encodable.encode (encode a) = Encodable.encode a)
    {f : α → σ} (hf : Computable f) (outside : σ) :
    ∃ g : ρ → σ, Computable g ∧ ∀ a, g (encode a) = f a := by
  have hd : Computable fun r : ρ => Encodable.decode (α := α) (Encodable.encode r) :=
    Computable.decode.comp Computable.encode
  refine ⟨_, (hd.option_map (hf.comp Computable.snd).to₂).option_getD (Computable.const outside),
    fun a => ?_⟩
  rw [he, Encodable.encodek]
  rfl

theorem almostEntropicUndecidable_iff :
    AlmostEntropicUndecidable ↔ ¬ ComputablePred (fun M : AnyFiniteMatroid => AlmostEntropic M.2) := by
  rw [AlmostEntropicUndecidable, ComputablePred.computable_iff]
  apply not_congr
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨_, hd.comp AnyFiniteMatroid.primrec_toRaw.to_comp,
      funext fun M => propext (h M.2).symm⟩
  · rintro ⟨d, hd, h⟩
    obtain ⟨g, hg, he⟩ := extend_computable AnyFiniteMatroid.toRaw (fun _ => rfl) hd false
    refine ⟨g, hg, fun {m} M => ?_⟩
    change g (AnyFiniteMatroid.toRaw ⟨m, M⟩) = true ↔ _
    rw [he]
    exact (congrFun h ⟨m, M⟩).symm.to_iff

theorem AlmostEntropicUndecidable.not_partrec (h : AlmostEntropicUndecidable) :
    ¬ ∃ d : RawMatroid →. Bool, Partrec d ∧ ∀ {m : ℕ} (M : FiniteMatroid m),
      ∃ b ∈ d M.toRaw, b = true ↔ AlmostEntropic M := by
  rintro ⟨d, hd, hs⟩
  choose f hf using fun M : AnyFiniteMatroid => hs M.2
  apply almostEntropicUndecidable_iff.mp h
  exact ComputablePred.computable_iff.mpr ⟨f,
    (hd.comp AnyFiniteMatroid.primrec_toRaw.to_comp).of_eq_tot (fun M => (hf M).1),
    funext fun M => propext (hf M).2.symm⟩

private theorem indexAlgorithm_iff {α : Type} [Primcodable α] (outside : α)
    (P : ∀ {v : ℕ}, IndexInstance v → ℕ → α → Prop) :
    (∃ f : RawIndex → ℕ → α, Computable₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v) n, P I n (f I.toRaw n)) ↔
    ∃ f : AnyIndexInstance → ℕ → α, Computable₂ f ∧ ∀ I n, P I.2 n (f I n) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    exact ⟨_, (hf.comp (AnyIndexInstance.primrec_toRaw.to_comp.comp Computable.fst)
      Computable.snd).to₂, fun I => hs I.2⟩
  · rintro ⟨f, hf, hs⟩
    obtain ⟨g, hg, he⟩ := extend_computable (fun p : AnyIndexInstance × ℕ => (p.1.toRaw, p.2))
      (fun _ => rfl) (f := fun p => f p.1 p.2) hf outside
    refine ⟨_, hg.to₂, fun {v} I n => ?_⟩
    exact (he (⟨v, I⟩, n)).symm ▸ hs ⟨v, I⟩ n

theorem indexThresholdUndecidableFor_iff (β : ∀ {v : ℕ}, IndexInstance v → ℝ) :
    IndexThresholdUndecidableFor β ↔
      ¬ ∃ d : AnyIndexInstance → ℕ → Bool, Computable₂ d ∧
        ∀ I (k : ℕ), 0 < k → (k : ℝ) ≤ β I.2 → (d I k = true ↔ β I.2 = (k : ℝ)) :=
  not_congr (indexAlgorithm_iff false fun I k b =>
    0 < k → (k : ℝ) ≤ β I → (b = true ↔ β I = (k : ℝ)))

theorem indexNumericalUncomputableFor_iff (β : ∀ {v : ℕ}, IndexInstance v → ℝ) :
    IndexNumericalUncomputableFor β ↔
      ¬ ∃ f : AnyIndexInstance → ℕ → ℕ, Computable₂ f ∧
        ∀ I n, |(f I n : ℝ) / 2 ^ n - β I.2| ≤ 1 / 2 ^ n :=
  not_congr (indexAlgorithm_iff (0 : ℕ) fun I n x => |(x : ℝ) / 2 ^ n - β I| ≤ 1 / 2 ^ n)

theorem IndexNumericalUncomputableFor.not_partrec {β : ∀ {v : ℕ}, IndexInstance v → ℝ}
    (h : IndexNumericalUncomputableFor β) :
    ¬ ∃ f : RawIndex → ℕ →. ℕ, Partrec₂ f ∧ ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
      ∃ x ∈ f I.toRaw n, |(x : ℝ) / 2 ^ n - β I| ≤ 1 / 2 ^ n := by
  rintro ⟨f, hf, hs⟩
  choose g hg using fun p : AnyIndexInstance × ℕ => hs p.1.2 p.2
  have hc : Computable g :=
    (hf.comp (AnyIndexInstance.primrec_toRaw.to_comp.comp Computable.fst)
      Computable.snd).of_eq_tot fun p => (hg p).1
  exact (indexNumericalUncomputableFor_iff β).mp h ⟨_, hc.to₂, fun I n => (hg (I, n)).2⟩

/-! ## Effective finite storage and strict rate comparisons -/

-- In base `q = 2^t`, a tuple is one number and a storage set is a mask of such numbers.
private def storageCheck (r : RawIndex) (q a : ℕ) : Prop :=
  ∀ x < q ^ r.1, a.testBit x = true → ∀ y < q ^ r.1, a.testBit y = true →
    ∀ i < r.1, (∀ j < r.1, r.2[j + r.1 * i]? = some true →
      x / q ^ j % q = y / q ^ j % q) → x / q ^ i % q = y / q ^ i % q

private theorem le_storageMax_iff (I : IndexInstance v) (t n : ℕ) :
    n ≤ storageMax I t ↔ ∃ a < 2 ^ ((2 ^ t) ^ v),
      n ≤ ((List.range ((2 ^ t) ^ v)).filter a.testBit).length ∧ storageCheck I.toRaw (2 ^ t) a := by
  let e : Fin ((2 ^ t) ^ v) ≃ Tuples v t := finFunctionFinEquiv.symm.trans
    ((Equiv.refl (Fin v)).arrowCongr finFunctionFinEquiv.symm)
  let sets := (subsets _).trans e.finsetCongr
  have card (a) : (sets a).card = ((List.range ((2 ^ t) ^ v)).filter a.val.testBit).length := by
    simp only [sets, Equiv.trans_apply, Equiv.finsetCongr_apply, Finset.card_map, card_subsets]
  have digit (x y : Fin ((2 ^ t) ^ v)) (i : Fin v) :
      e x i = e y i ↔ x.val / (2 ^ t) ^ i.val % 2 ^ t = y.val / (2 ^ t) ^ i.val % 2 ^ t := by
    change finFunctionFinEquiv.symm (finFunctionFinEquiv.symm x i) =
      finFunctionFinEquiv.symm (finFunctionFinEquiv.symm y i) ↔ _
    rw [Equiv.eq_symm_apply, Equiv.apply_symm_apply, Fin.ext_iff]
    rfl
  have check (a) : StorageSet I (sets a) ↔ storageCheck I.toRaw (2 ^ t) a.val := by
    simp only [StorageSet, sets, Equiv.trans_apply, Equiv.finsetCongr_apply, Finset.forall_mem_map,
      Equiv.coe_toEmbedding, mem_subsets, digit, I.mem_side_iff_toRaw, Fin.forall_iff]
    rfl
  constructor
  · intro h
    obtain ⟨S, hS, he⟩ := exists_storageMax I t
    obtain ⟨a, rfl⟩ := sets.surjective S
    exact ⟨a.val, a.isLt, (h.trans_eq he.symm).trans_eq (card a), (check a).mp hS⟩
  · rintro ⟨a, ha, hn, h⟩
    rw [← card ⟨a, ha⟩] at hn
    exact hn.trans ((check ⟨a, ha⟩).mpr h).card_le

section
open Primrec

variable {α : Type} [Primcodable α]

private theorem primrec_imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

private theorem primrec_digit_eq {q x y i : α → ℕ}
    (hq : Primrec q) (hx : Primrec x) (hy : Primrec y) (hi : Primrec i) :
    PrimrecPred fun z => x z / q z ^ i z % q z = y z / q z ^ i z % q z :=
  let d := primrec_nat_pow.comp hq hi
  Primrec.eq.comp (nat_mod.comp (nat_div.comp hx d) hq) (nat_mod.comp (nat_div.comp hy d) hq)

private theorem primrec_storageCheck {r : α → RawIndex} {q a : α → ℕ}
    (hr : Primrec r) (hq : Primrec q) (ha : Primrec a) :
    PrimrecPred fun z => storageCheck (r z) (q z) (a z) := by
  have hv := fst.comp hr
  have hn := primrec_nat_pow.comp hq hv
  unfold storageCheck
  refine primrec_all_lt hn <| primrec_imp
    (Primrec.eq.comp (primrec_testBit.comp (ha.comp snd) fst) (const true)) ?_
  refine primrec_all_lt (hn.comp snd) <| primrec_imp
    (Primrec.eq.comp (primrec_testBit.comp (ha.comp (snd.comp snd)) fst) (const true)) ?_
  refine primrec_all_lt (hv.comp (snd.comp snd)) ?_
  have rest : Primrec fun p : ℕ × ℕ × ℕ × α => p.2.2.2 := snd.comp (snd.comp snd)
  have hx : Primrec fun p : ℕ × ℕ × ℕ × α => p.2.2.1 := fst.comp (snd.comp snd)
  refine primrec_imp ?_ (primrec_digit_eq (hq.comp rest) hx (fst.comp snd) fst)
  refine primrec_all_lt (hv.comp rest) <| primrec_imp ?_
    (primrec_digit_eq (hq.comp (rest.comp snd)) (hx.comp snd) (fst.comp (snd.comp snd)) fst)
  exact Primrec.eq.comp (list_getElem?.comp (snd.comp (hr.comp (rest.comp snd)))
    (nat_add.comp fst (nat_mul.comp (hv.comp (rest.comp snd)) (fst.comp snd)))) (const (some true))

private theorem primrec_exists_lt {n : α → ℕ} {p : ℕ → α → Prop}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun x => ∃ i < n x, p i x :=
  (hp.exists_mem_list.comp (list_range.comp hn) Primrec.id).of_eq fun _ => by simp

/-- Uniform finite-block search, with both the graph and blocklength as inputs. -/
theorem primrec_storageMax : Primrec₂ (fun (I : AnyIndexInstance) t => storageMax I.2 t) := by
  have hr : Primrec fun p : AnyIndexInstance × ℕ => p.1.toRaw :=
    AnyIndexInstance.primrec_toRaw.comp fst
  have hq : Primrec fun p : AnyIndexInstance × ℕ => 2 ^ p.2 := primrec_two_pow.comp snd
  have hn := primrec_nat_pow.comp hq (fst.comp hr)
  have hm : PrimrecRel fun (p : AnyIndexInstance × ℕ) n => n ≤ storageMax p.1.2 p.2 := by
    simp_rw [le_storageMax_iff]
    refine primrec_exists_lt (primrec_two_pow.comp (hn.comp fst)) ?_
    exact (nat_le.comp (snd.comp snd) (primrec_card.comp (hn.comp (fst.comp snd)) fst)).and
      (primrec_storageCheck (hr.comp (fst.comp snd)) (hq.comp (fst.comp snd)) fst)
  refine (nat_findGreatest hn hm).to₂.of_eq fun I t => ?_
  exact Nat.findGreatest_eq_iff.mpr ⟨(storageMax_le I.2 t).trans_eq (pow_mul _ _ _),
    fun _ => le_rfl, fun _ h _ => h.not_ge⟩

end

/-- A strict rational upper bound on `v - γ` has a finite, integer-only witness. -/
theorem sub_asymptoticStorageRate_lt_iff (I : IndexInstance v) (k d : ℕ) (hd : 0 < d) :
    (v : ℝ) - AsymptoticStorageRate I < (k : ℝ) / d ↔
      ∃ t : ℕ, 0 < t ∧ 2 ^ (t * v * d) < storageMax I t ^ d * 2 ^ (t * k) := by
  have hsup (x : ℝ) : x < AsymptoticStorageRate I ↔
      ∃ t : ℕ, 0 < t ∧ x < Real.logb 2 (storageMax I t) / t := by
    refine ⟨?_, fun ⟨t, ht, h⟩ => h.trans_le (storageRate_le I ht)⟩
    contrapose!
    exact asymptoticStorageRate_le I
  rw [sub_lt_comm, hsup]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ha : (0 : ℝ) < storageMax I t := Nat.cast_pos.mpr (storageMax_pos I t)
  conv_rhs =>
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_mul, mul_one]
  field_simp
  constructor <;> intro h <;> linarith

private theorem re_exists_nat {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : ComputablePred p) : REPred fun a => ∃ n, p (a, n) := by
  let test : α → ℕ →. Bool := fun a n => Part.some (decide (p (a, n)))
  have h : Partrec₂ test := hp.decide.partrec
  refine (Partrec.rfind h).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, by simpa [test] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [test] using hn, fun _ => trivial⟩

-- The two searches may overlap, so either answer is permitted in the overlap.
private theorem race_true {α : Type} [Primcodable α] {f : α →. Bool} {p : α → Prop}
    (hf : Partrec f) (hp : REPred p) (cover : ∀ a, (f a).Dom ∨ p a) :
    ∃ g : α → Bool, Computable g ∧ ∀ a, g a ∈ f a ∨ p a ∧ g a = true := by
  obtain ⟨g, hg, hs⟩ := Partrec.merge' hf (hp.map (Computable.const true).to₂)
  have dom (a) : (g a).Dom := (hs a).2.mpr ((cover a).imp_right fun h => ⟨h, trivial⟩)
  refine ⟨fun a => (g a).get (dom a), hg.of_eq_tot (fun a => Part.get_mem _), fun a => ?_⟩
  refine ((hs a).1 _ (Part.get_mem (dom a))).imp_right fun h => ?_
  obtain ⟨_, hu, he⟩ := (Part.mem_map_iff _).mp h
  exact ⟨hu.1.1, he.symm⟩

section
open Computable

variable {α : Type} [Primcodable α] {x : α → ℝ}

private theorem re_dyadic_lt_of_approx {f : α → ℕ → ℕ} (hf : Computable₂ f)
    (hs : ∀ a n, |(f a n : ℝ) / 2 ^ n - x a| ≤ 1 / 2 ^ n) :
    REPred fun p : α × ℕ × ℕ => (p.2.1 : ℝ) / 2 ^ p.2.2 < x p.1 := by
  have step : ComputablePred fun p : (α × ℕ × ℕ) × ℕ =>
      p.1.2.1 * 2 ^ p.2 + 2 ^ p.1.2.2 < f p.1.1 p.2 * 2 ^ p.1.2.2 := by
    have hd : Computable fun p : (α × ℕ × ℕ) × ℕ => 2 ^ p.1.2.2 :=
      primrec_two_pow.to_comp.comp (snd.comp (snd.comp fst))
    exact ⟨inferInstance, Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
        (fst.comp (snd.comp fst)) (primrec_two_pow.to_comp.comp snd)) hd)
      (Primrec.nat_mul.to_comp.comp (hf.comp (fst.comp fst) snd) hd)⟩
  refine (re_exists_nat step).of_eq ?_
  rintro ⟨a, k, n⟩
  have test (m : ℕ) : k * 2 ^ m + 2 ^ n < f a m * 2 ^ n ↔
      (k : ℝ) / 2 ^ n + 1 / 2 ^ m < (f a m : ℝ) / 2 ^ m := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    field_simp
  constructor
  · rintro ⟨m, hm⟩
    change (k : ℝ) / 2 ^ n < x a
    linarith only [(test m).mp hm, (abs_le.mp (hs a m)).2]
  · intro h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / (x a - (k : ℝ) / 2 ^ n))
      (by norm_num : (1 : ℝ) < 2)
    have hsmall : 1 / (2 : ℝ) ^ m + 1 / 2 ^ m < x a - (k : ℝ) / 2 ^ n := by
      rw [← add_div, one_add_one_eq_two, div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr h)).mp hm
    exact ⟨m, (test m).mpr (by linarith only [hsmall, (abs_le.mp (hs a m)).1])⟩

/-- A single procedure certifies `k / 2^n < x a`. It must halt at and above
`(k+1) / 2^n`, must not halt at or below `k / 2^n`, and may do either in between. -/
def DyadicGapSemidecidable (x : α → ℝ) : Prop :=
  ∃ P : α × ℕ × ℕ → Prop, REPred P ∧ ∀ a (k n : ℕ),
    (P (a, k, n) → (k : ℝ) / 2 ^ n < x a) ∧
    ((k.succ : ℝ) / 2 ^ n ≤ x a → P (a, k, n))

theorem DyadicGapSemidecidable.of_re
    (h : REPred fun p : α × ℕ × ℕ => (p.2.1 : ℝ) / 2 ^ p.2.2 < x p.1) :
    DyadicGapSemidecidable x := by
  refine ⟨_, h, fun a k n => ⟨fun h => h, fun hx => lt_of_lt_of_le ?_ hx⟩⟩
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))

-- Race the lower certificate against the strict upper cut one grid step higher.
private theorem approx_of_re_dyadic (hx : ∀ a, 0 ≤ x a) (hl : DyadicGapSemidecidable x)
    (hu : REPred fun p : α × ℕ × ℕ => x p.1 < (p.2.1 : ℝ) / 2 ^ p.2.2) :
    ∃ f : α → ℕ → ℕ, Computable₂ f ∧ ∀ a n, |(f a n : ℝ) / 2 ^ n - x a| ≤ 1 / 2 ^ n := by
  obtain ⟨P, hp, hgap⟩ := hl
  have lo : REPred fun p : (α × ℕ) × ℕ => P (p.1.1, p.2, p.1.2) :=
    hp.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2, p.1.2))
      ((fst.comp fst).pair (snd.pair (snd.comp fst)))
  have hi : REPred fun p : (α × ℕ) × ℕ => x p.1.1 < (p.2.succ : ℝ) / 2 ^ p.1.2 :=
    hu.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2.succ, p.1.2))
      ((fst.comp fst).pair ((succ.comp snd).pair (snd.comp fst)))
  obtain ⟨g, hg, hs⟩ := race_true (lo.map (Computable.const false).to₂) hi (by
    intro p
    rcases le_or_gt ((p.2.succ : ℝ) / 2 ^ p.1.2) (x p.1.1) with h | h
    · exact Or.inl ⟨(hgap _ _ _).2 h, trivial⟩
    · exact Or.inr h)
  have spec (p : (α × ℕ) × ℕ) :
      ((p.2 : ℝ) / 2 ^ p.1.2 < x p.1.1 ∧ g p = false) ∨
      (x p.1.1 < (p.2.succ : ℝ) / 2 ^ p.1.2 ∧ g p = true) := by
    refine (hs p).imp_left fun h => ?_
    obtain ⟨_, h₁, h₂⟩ := (Part.mem_map_iff _).mp h
    exact ⟨(hgap _ _ _).1 h₁.1.1, h₂.symm⟩
  have hex (p : α × ℕ) : ∃ j, g (p, j) = true := by
    obtain ⟨j, hj⟩ := exists_nat_gt (x p.1 * 2 ^ p.2)
    exact ⟨j, ((spec (p, j)).resolve_left fun h =>
      hj.not_ge ((div_lt_iff₀ (by positivity)).mp h.1).le).2⟩
  have hc : Computable fun p => Nat.find (hex p) :=
    Computable.find (P := fun p j => g (p, j) = true)
      (ComputablePred.computable_iff.mpr ⟨g, hg, rfl⟩) hex
  refine ⟨_, hc.to₂, fun a n => ?_⟩
  let j := Nat.find (hex (a, n))
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  have hy : g ((a, n), j) = true := Nat.find_spec (hex _)
  have upper : x a < (j.succ : ℝ) / 2 ^ n :=
    ((spec ((a, n), j)).resolve_left fun h => Bool.false_ne_true (h.2.symm.trans hy)).1
  rw [lt_div_iff₀ hn, Nat.cast_succ] at upper
  change |(j : ℝ) / 2 ^ n - x a| ≤ 1 / 2 ^ n
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn, abs_le]
  refine ⟨by linarith, ?_⟩
  by_cases hj : j = 0
  · rw [hj, Nat.cast_zero]
    linarith [mul_nonneg hn.le (hx a)]
  have hno : g ((a, n), j.pred) ≠ true := Nat.find_min (hex (a, n)) (Nat.pred_lt hj)
  have lower : (j.pred : ℝ) / 2 ^ n < x a :=
    ((spec ((a, n), j.pred)).resolve_right fun h => hno h.2).1
  rw [div_lt_iff₀ hn, Nat.pred_eq_sub_one, Nat.cast_pred (Nat.pos_of_ne_zero hj)] at lower
  linarith

end

section

variable {β : ∀ {v : ℕ}, IndexInstance v → ℝ}
    (hβ : ∀ {v : ℕ} (I : IndexInstance v), β I = (v : ℝ) - AsymptoticStorageRate I)
include hβ

open Filter Topology in
/-- Under the lower-bound promise, equality requires an integer witness at each
precision, not a single finite block attaining the limiting rate. -/
theorem eq_threshold_iff_forall_storage_witness (I : IndexInstance v) (k : ℕ)
    (hk : (k : ℝ) ≤ β I) :
    β I = (k : ℝ) ↔ ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
      2 ^ (t * v * 2 ^ n) < storageMax I t ^ (2 ^ n) * 2 ^ (t * (k * 2 ^ n + 1)) := by
  have heq : β I = (k : ℝ) ↔ ∀ n : ℕ, β I < (k : ℝ) + 1 / 2 ^ n := by
    refine ⟨fun h n => h.trans_lt (lt_add_of_pos_right _ (by positivity)), fun h => ?_⟩
    have hs : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact le_antisymm (by simpa using ge_of_tendsto' (hs.const_add (k : ℝ)) fun n => (h n).le) hk
  rw [heq]
  refine forall_congr' fun n => ?_
  rw [hβ]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    add_div, mul_div_cancel_right₀ _ (show (2 : ℝ) ^ n ≠ 0 by positivity)] using
    sub_asymptoticStorageRate_lt_iff I (k * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n)

open Primrec in
/-- The strict upper cut is enumerable under either storage-duality identity. -/
theorem re_lt_dyadic_of_storage_duality :
    REPred fun p : AnyIndexInstance × ℕ × ℕ => β p.1.2 < (p.2.1 : ℝ) / 2 ^ p.2.2 := by
  have hstep : PrimrecPred fun p : (AnyIndexInstance × ℕ × ℕ) × ℕ =>
      0 < p.2 ∧ 2 ^ (p.2 * p.1.1.1 * 2 ^ p.1.2.2) <
        storageMax p.1.1.2 p.2 ^ (2 ^ p.1.2.2) * 2 ^ (p.2 * p.1.2.1) := by
    have hv : Primrec fun p : (AnyIndexInstance × ℕ × ℕ) × ℕ => p.1.1.1 :=
      fst.comp (AnyIndexInstance.primrec_toRaw.comp (fst.comp fst))
    have hd : Primrec fun p : (AnyIndexInstance × ℕ × ℕ) × ℕ => 2 ^ p.1.2.2 :=
      primrec_two_pow.comp (snd.comp (snd.comp fst))
    exact (nat_lt.comp (const 0) snd).and <| nat_lt.comp
      (primrec_two_pow.comp (nat_mul.comp (nat_mul.comp snd hv) hd))
      (nat_mul.comp (primrec_nat_pow.comp (primrec_storageMax.comp (fst.comp fst) snd) hd)
        (primrec_two_pow.comp (nat_mul.comp snd (fst.comp (snd.comp fst)))))
  refine (re_exists_nat hstep.computablePred).of_eq fun p => ?_
  rw [hβ]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (sub_asymptoticStorageRate_lt_iff p.1.2 p.2.1 (2 ^ p.2.2) (by positivity)).symm

/-- Dovetail a partial decision procedure with the search for a violated promise.
This does not require a decision procedure for the promise itself. -/
theorem indexThresholdUndecidableFor_iff_promise :
    IndexThresholdUndecidableFor β ↔ IndexPromiseThresholdUndecidableFor β := by
  refine ⟨fun h => ?_, IndexPromiseThresholdUndecidableFor.total⟩
  rintro ⟨d, hd, hs⟩
  -- Ask about 1 at threshold 0, where no answer is prescribed.
  have hk : Computable fun p : AnyIndexInstance × ℕ => p.2.pred.succ :=
    Computable.succ.comp (Computable.pred.comp Computable.snd)
  have hno : REPred fun p : AnyIndexInstance × ℕ => β p.1.2 < (p.2.pred.succ : ℝ) := by
    have he : REPred fun p : AnyIndexInstance × ℕ => β p.1.2 < (p.2.pred.succ : ℝ) / 2 ^ 0 :=
      (re_lt_dyadic_of_storage_duality hβ).comp (Computable.fst.pair (hk.pair (Computable.const 0)))
    exact he.of_eq fun _ => by rw [pow_zero, div_one]
  obtain ⟨g, hg, hgs⟩ := race_true
    (hd.comp (AnyIndexInstance.primrec_toRaw.to_comp.comp Computable.fst) hk) hno (by
      intro p
      rcases lt_or_ge (β p.1.2) (p.2.pred.succ : ℝ) with hlt | hle
      · exact Or.inr hlt
      obtain ⟨_, hb, _⟩ := hs p.1.2 _ (Nat.succ_pos _) hle
      exact Or.inl hb.1)
  apply (indexThresholdUndecidableFor_iff β).mp h
  refine ⟨_, hg.to₂, fun I k hk hp => ?_⟩
  have hx := hgs (I, k)
  simp only [Nat.succ_pred_eq_of_pos hk, hp.not_gt, false_and, or_false] at hx
  obtain ⟨b, hb, he⟩ := hs I.2 k hk hp
  exact (Part.mem_unique hx hb) ▸ he

/-- One-sided gap certificates at all requested precisions suffice for numerical
approximation. No lower bound on the distance from a threshold is assumed. -/
theorem indexNumericalUncomputableFor_iff_no_re_gap_separator :
    IndexNumericalUncomputableFor β ↔
      ¬ DyadicGapSemidecidable (fun I : AnyIndexInstance => β I.2) := by
  rw [indexNumericalUncomputableFor_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf, hs⟩
    exact .of_re (re_dyadic_lt_of_approx (x := fun I : AnyIndexInstance => β I.2) hf hs)
  · intro hl
    refine approx_of_re_dyadic (x := fun I : AnyIndexInstance => β I.2) ?_ hl
      (re_lt_dyadic_of_storage_duality hβ)
    intro I
    rw [hβ]
    exact sub_nonneg.mpr (asymptoticStorageRate_le_card I.2)

/-- Numerical uncomputability is precisely failure to enumerate the opposite strict cut.
This is a criterion, not a consequence of threshold undecidability. -/
theorem indexNumericalUncomputableFor_iff_not_re :
    IndexNumericalUncomputableFor β ↔
      ¬ REPred (fun p : AnyIndexInstance × ℕ × ℕ => (p.2.1 : ℝ) / 2 ^ p.2.2 < β p.1.2) := by
  refine ⟨fun h hl => (indexNumericalUncomputableFor_iff_no_re_gap_separator hβ).mp h
    (.of_re hl), fun h => ?_⟩
  rw [indexNumericalUncomputableFor_iff]
  rintro ⟨f, hf, hs⟩
  exact h (re_dyadic_lt_of_approx (x := fun I : AnyIndexInstance => β I.2) hf hs)

/-! ## Threshold equality versus numerical approximation -/

open Computable

/-- A computable gap on a family of instances turns `β ≤ k` into the enumerable
strict comparison `β < k + 2⁻ⁿ`. On a family promised `k ≤ β`, this recognizes equality. -/
theorem re_le_of_computable_threshold_gap {α : Type} [Primcodable α]
    {I : α → AnyIndexInstance} {k n : α → ℕ} (hI : Computable I) (hk : Computable k)
    (hn : Computable n) (hgap : ∀ a, (k a : ℝ) < β (I a).2 →
      (k a : ℝ) + 1 / 2 ^ n a ≤ β (I a).2) :
    REPred fun a => β (I a).2 ≤ (k a : ℝ) := by
  have hnum := succ.comp (Primrec.nat_mul.to_comp.comp hk (primrec_two_pow.to_comp.comp hn))
  have h : REPred fun a => β (I a).2 < ((k a * 2 ^ n a + 1 : ℕ) : ℝ) / 2 ^ n a :=
    (re_lt_dyadic_of_storage_duality hβ).comp (hI.pair (hnum.pair hn))
  refine h.of_eq fun a => ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, add_div,
    mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨fun hl => le_of_not_gt fun hgt => hl.not_ge (hgap a hgt),
    fun hl => hl.trans_lt (lt_add_of_pos_right _ (by positivity))⟩

omit hβ in
/-- If `β ≤ k` is enumerable for positive integers, a numerical oracle would
enumerate the complementary strict inequality and hence decide the promise problem. -/
theorem IndexThresholdUndecidableFor.numerical_of_re_le (ht : IndexThresholdUndecidableFor β)
    (hle : REPred fun p : AnyIndexInstance × ℕ => β p.1.2 ≤ (p.2.succ : ℝ)) :
    IndexNumericalUncomputableFor β := by
  rw [indexNumericalUncomputableFor_iff]
  rintro ⟨f, hf, hs⟩
  have hl := re_dyadic_lt_of_approx (x := fun I : AnyIndexInstance => β I.2) hf hs
  have hlt : REPred fun p : AnyIndexInstance × ℕ => (p.2.succ : ℝ) / 2 ^ 0 < β p.1.2 :=
    hl.comp (fst.pair ((succ.comp snd).pair (const 0)))
  have hc := ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨hle, hlt.of_eq fun _ => by rw [pow_zero, div_one, not_le]⟩
  apply (indexThresholdUndecidableFor_iff β).mp ht
  refine ⟨_, (hc.decide.comp (fst.pair (pred.comp snd))).to₂, fun I k hk hp => ?_⟩
  simp only [decide_eq_true_eq, Nat.succ_pred_eq_of_pos hk]
  exact ⟨fun h => le_antisymm h hp, Eq.le⟩

/-- The gap exponent must be computed from the input, not chosen after testing `k < β`. -/
theorem IndexThresholdUndecidableFor.numerical_of_gap (ht : IndexThresholdUndecidableFor β)
    {g : RawIndex → ℕ → ℕ} (hg : Computable₂ g)
    (hgap : ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) < β I →
      (k : ℝ) + 1 / 2 ^ g I.toRaw k ≤ β I) : IndexNumericalUncomputableFor β := by
  apply ht.numerical_of_re_le
  exact re_le_of_computable_threshold_gap hβ fst (succ.comp snd)
    (hg.comp (AnyIndexInstance.primrec_toRaw.to_comp.comp fst) (succ.comp snd))
    (fun p => hgap p.1.2 _ (Nat.succ_pos _))

end

/-! ## Effective reduction to closure-system growth -/

/-- Ground-set size and the characteristic function of the family in binary-mask order. -/
def closureTable (F : Finset (Finset (Fin v))) : ℕ × List Bool :=
  (v, List.ofFn fun a => decide (subsets v a ∈ F))

open Primrec in
theorem primrec_closedSets : Primrec fun I : AnyIndexInstance => closureTable I.2.closedSets := by
  have hv : Primrec fun I : AnyIndexInstance => I.1 := fst.comp AnyIndexInstance.primrec_toRaw
  have h : PrimrecRel fun (I : AnyIndexInstance) (a : ℕ) =>
      ∀ i < I.1, (∀ j < I.1, I.toRaw.2[j + I.1 * i]? = some true → a.testBit j = true) →
        a.testBit i = true := by
    have ht : Primrec fun p : ℕ × AnyIndexInstance × ℕ => p.2.1.toRaw :=
      AnyIndexInstance.primrec_toRaw.comp (fst.comp snd)
    refine primrec_all_lt (hv.comp fst) <| primrec_imp ?_ (Primrec.eq.comp
      (primrec_testBit.comp (snd.comp snd) fst) (const true))
    refine primrec_all_lt (fst.comp ht) <| primrec_imp ?_ (Primrec.eq.comp
      (primrec_testBit.comp (snd.comp (snd.comp snd)) fst) (const true))
    exact Primrec.eq.comp (list_getElem?.comp (snd.comp (ht.comp snd))
      (nat_add.comp fst (nat_mul.comp (fst.comp (ht.comp snd)) (fst.comp snd)))) (const (some true))
  refine (hv.pair (list_map (list_range.comp (primrec_two_pow.comp hv)) h.decide)).of_eq ?_
  rintro ⟨v, I⟩
  refine Prod.ext rfl (List.ext_getElem (by simp [closureTable]) ?_)
  intro i h₁ h₂
  simp only [closureTable, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    decide_eq_decide, IndexInstance.mem_closedSets, Finset.subset_iff, mem_subsets,
    I.mem_side_iff_toRaw, Fin.forall_iff]
  rfl

open Filter Topology

/-- Uniform approximation of the growth exponent for all finite closure systems.
The procedure may diverge on invalid tables. -/
def ComputableClosureGrowth : Prop :=
  ∃ f : (ℕ × List Bool) → ℕ →. ℕ, Partrec₂ f ∧
    ∀ {v : ℕ} (F : Finset (Finset (Fin v))), Finset.univ ∈ F →
      (∀ {A B}, A ∈ F → B ∈ F → A ∩ B ∈ F) →
      ∃ L : ℝ, Tendsto (fun q : ℕ => Real.logb 2 (agreementMax F q) / Real.logb 2 q)
        atTop (𝓝 L) ∧
        ∀ n : ℕ, ∃ k ∈ f (closureTable F) n, |(k : ℝ) / 2 ^ n - L| ≤ 1 / 2 ^ n

/-- Given the storage limit and duality, transfer a growth approximation to either
broadcast rate without any loss of precision. -/
theorem ComputableClosureGrowth.indexOracle (h : ComputableClosureGrowth)
    (hγ : ∀ {v : ℕ} (I : IndexInstance v), Tendsto (fun t : ℕ =>
      Real.logb 2 (storageMax I t) / t) atTop (𝓝 (AsymptoticStorageRate I)))
    {β : ∀ {v : ℕ}, IndexInstance v → ℝ}
    (hβ : ∀ {v : ℕ} (I : IndexInstance v), β I = (v : ℝ) - AsymptoticStorageRate I) :
    ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧ ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
      |(f I.toRaw n : ℝ) / 2 ^ n - β I| ≤ 1 / 2 ^ n := by
  obtain ⟨g, hg, hspec⟩ := h
  have hs (I : AnyIndexInstance) (n : ℕ) : ∃ k ∈ g (closureTable I.2.closedSets) n,
      |(k : ℝ) / 2 ^ n - AsymptoticStorageRate I.2| ≤ 1 / 2 ^ n := by
    obtain ⟨L, hl, he⟩ := hspec I.2.closedSets I.2.univ_mem_closedSets I.2.inter_mem_closedSets
    rw [← tendsto_nhds_unique (tendsto_storageRate_of_agreementMax I.2 hl) (hγ I.2)]
    exact he n
  choose a ha using fun p : AnyIndexInstance × ℕ => hs p.1 p.2
  have hc : Computable a :=
    (hg.comp (primrec_closedSets.to_comp.comp Computable.fst) Computable.snd).of_eq_tot
      fun p => (ha p).1
  have hv : Primrec fun p : AnyIndexInstance × ℕ => p.1.1 * 2 ^ p.2 :=
    Primrec.nat_mul.comp (Primrec.fst.comp (AnyIndexInstance.primrec_toRaw.comp Primrec.fst))
      (primrec_two_pow.comp Primrec.snd)
  refine (indexAlgorithm_iff (0 : ℕ) (fun I n k => |(k : ℝ) / 2 ^ n - β I| ≤ 1 / 2 ^ n)).mpr
    ⟨_, (Primrec.nat_sub.to_comp.comp hv.to_comp hc).to₂, ?_⟩
  intro I n
  have herr := (ha (I, n)).2
  change |((I.1 * 2 ^ n - a (I, n) : ℕ) : ℝ) / 2 ^ n - β I.2| ≤ 1 / 2 ^ n
  rw [hβ]
  -- If the estimate overshoots `v`, truncation at zero can only reduce the error.
  rcases le_total (a (I, n)) (I.1 * 2 ^ n) with hk | hk
  · rw [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      mul_div_cancel_right₀ _ (by positivity), sub_sub_sub_cancel_left, abs_sub_comm]
    exact herr
  · rw [Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (asymptoticStorageRate_le_card I.2))]
    have hle : (I.1 : ℝ) ≤ (a (I, n) : ℝ) / 2 ^ n :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hk)
    exact (sub_le_sub hle le_rfl).trans ((le_abs_self _).trans herr)

end IndexCoding
