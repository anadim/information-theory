module

public import IndexCoding.Defs

@[expose] public section

/-!
# Storage duality for index coding

A code succeeds on a prescribed set exactly when storage sets indexed by
broadcast words cover it. The fiber bound is tight precisely when that many
pairwise disjoint maximum storage sets exist.
Counting missed inputs under independent uniform shifts gives both a finite
average-error bound and a zero-error covering guarantee.
For powers of any nonempty storage set `S` of positive blocklength `t`,
the rounded translate-index width per message bit tends to `v - log₂ |S| / t`.
Applying it to powers of a successful fiber gives a finite zero-error conversion.
Cartesian concatenation gives a storage-rate limit along all blocklengths.
The shortest broadcast length divided by the blocklength tends to `v - γ`
for zero error and for any error tolerances converging to a value below one.
The finite success bounds also determine the exact exponent below threshold.
When a projection distinguishes the stored words, shifting only the other
coordinates attains the fiber bound up to the width of those coordinates.
-/

namespace IndexCoding

open Filter Topology
open scoped NNReal

noncomputable section

variable {v t b : ℕ} {I : IndexInstance v} {S : Finset (Tuples v t)}

/-! ## Successful fibers -/

namespace IndexCode

variable (C : IndexCode I t b)

theorem storage_fiber (u : Bits b) :
    StorageSet I (C.successSet.filter fun x => C.enc x = u) := by
  intro x hx y hy i h
  obtain ⟨hx, hxu⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hyu⟩ := Finset.mem_filter.mp hy
  have hside : (fun j : ↥(I.side i) => x j.val) = (fun j => y j.val) :=
    funext fun j => h j.val j.property
  rw [← (C.mem_successSet.mp hx) i, ← (C.mem_successSet.mp hy) i, hxu, hyu, hside]

theorem successSet_card_eq_sum :
    C.successSet.card = ∑ u : Bits b, (C.successSet.filter fun x => C.enc x = u).card :=
  Finset.card_eq_sum_card_fiberwise (f := C.enc) (fun _ _ => Finset.mem_univ _)

theorem exists_large_fiber :
    ∃ u : Bits b, C.successSet.card ≤ 2 ^ b * (C.successSet.filter fun x => C.enc x = u).card := by
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image
    (fun u : Bits b => (C.successSet.filter fun x => C.enc x = u).card) Finset.univ_nonempty
  refine ⟨u, ?_⟩
  calc
    _ = ∑ w : Bits b, (C.successSet.filter fun x => C.enc x = w).card :=
      C.successSet_card_eq_sum
    _ ≤ ∑ _w : Bits b, (C.successSet.filter fun x => C.enc x = u).card :=
      Finset.sum_le_sum hu
    _ = _ := by simp

theorem successSet_card_le :
    C.successSet.card ≤ 2 ^ b * storageMax I t := by
  obtain ⟨u, hu⟩ := C.exists_large_fiber
  exact hu.trans (Nat.mul_le_mul_left _ (C.storage_fiber u).card_le)

/-- Joint success probability times the input count is at most `2^b A_t`. -/
theorem fiber_converse :
    (1 - C.avgError) * (2 : ℝ) ^ (t * v) ≤ (2 : ℝ) ^ b * storageMax I t := by
  rw [avgError, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast C.successSet_card_le

/-- Equality forces every broadcast word to carry a maximum successful fiber. -/
theorem fiber_converse_eq_iff :
    (1 - C.avgError) * (2 : ℝ) ^ (t * v) = (2 : ℝ) ^ b * storageMax I t ↔
      ∀ u : Bits b, (C.successSet.filter fun x => C.enc x = u).card = storageMax I t := by
  rw [avgError, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]
  norm_cast
  rw [C.successSet_card_eq_sum]
  simpa using Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun (u : Bits b) _ => (C.storage_fiber u).card_le)

/-- Extract a nonempty storage set from the code itself, without optimizing over storage sets. -/
theorem exists_fiber_of_success {q : ℝ} (hq : 0 < q)
    (hs : q ≤ 1 - C.avgError) :
    ∃ u : Bits b, let S := C.successSet.filter fun x => C.enc x = u
      S.Nonempty ∧ (t : ℝ) * v - Real.logb 2 S.card ≤ (b : ℝ) - Real.logb 2 q := by
  obtain ⟨u, hu⟩ := C.exists_large_fiber
  let S := C.successSet.filter fun x => C.enc x = u
  have hN : q * (2 : ℝ) ^ (t * v) ≤ (2 : ℝ) ^ b * S.card := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [avgError, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hu
  have ha : 0 < (S.card : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hN) (by positivity)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN
  rw [Real.logb_mul hq.ne' (by positivity), Real.logb_mul (by positivity) ha.ne',
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), Nat.cast_mul] at hlog
  refine ⟨u, Finset.card_pos.mp (Nat.cast_pos.mp ha), ?_⟩
  linarith

theorem bits_converse_of_success {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    (t : ℝ) * v - Real.logb 2 (storageMax I t) ≤ (b : ℝ) - Real.logb 2 q := by
  obtain ⟨u, hne, hu⟩ := C.exists_fiber_of_success hq hs
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) (Nat.cast_le.mpr (C.storage_fiber u).card_le)
  exact (sub_le_sub_left hlog _).trans hu

/-- Keep the exact logarithmic penalty for any positive lower bound on success. -/
theorem rate_converse_of_success (ht : 0 < t) {q : ℝ} (hq : 0 < q)
    (hs : q ≤ 1 - C.avgError) :
    (v : ℝ) - AsymptoticStorageRate I ≤ (b : ℝ) / t - Real.logb 2 q / t := by
  refine (sub_le_sub_left (storageRate_le I ht) (v : ℝ)).trans ?_
  rw [sub_le_iff_le_add, ← sub_div, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr ht), mul_comm]
  exact sub_le_iff_le_add.mp (C.bits_converse_of_success hq hs)

/-- Success probability at least one half costs at most one bit in the converse. -/
theorem rate_converse (ht : 0 < t) (he : C.avgError ≤ 1 / 2) :
    (v : ℝ) - AsymptoticStorageRate I ≤ (b : ℝ) / t + 1 / t := by
  have h := C.rate_converse_of_success ht (q := 1 / 2) (by norm_num) (by linarith)
  rwa [one_div (2 : ℝ), Real.logb_inv, Real.logb_self_eq_one (by norm_num),
    neg_div, sub_neg_eq_add] at h

end IndexCode

/-! ## Covering by XOR translates -/

/-- Inputs missed by every shift in an ordered list. -/
def xorUncovered (S : Finset (Tuples v t)) {k : ℕ} (d : Fin k → Tuples v t) :
    Finset (Tuples v t) :=
  Finset.univ.filter fun x => ∀ j, x - d j ∉ S

/-- For each fixed input `x`, subtraction from `x` identifies the lists missing
it with the `k`-fold Cartesian power of the complement of `S`. -/
theorem sum_card_xorUncovered (S : Finset (Tuples v t)) (k : ℕ) :
    ∑ d : Fin k → Tuples v t, (xorUncovered S d).card =
      2 ^ (t * v) * (2 ^ (t * v) - S.card) ^ k := by
  calc
    _ = ∑ x : Tuples v t,
        (Finset.univ.filter fun d : Fin k → Tuples v t => ∀ j, x - d j ∉ S).card := by
      simp_rw [xorUncovered, Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _x : Tuples v t, (Fintype.piFinset fun _ : Fin k => Sᶜ).card := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply Finset.card_equiv (Equiv.subLeft (fun _ : Fin k => x))
      intro d
      simp
    _ = _ := by simp [Finset.card_compl, pow_mul]

/-- Ordered shift lists that leave at least one input uncovered. Repetitions are allowed. -/
def failedXorShifts (S : Finset (Tuples v t)) (k : ℕ) : Finset (Fin k → Tuples v t) :=
  Finset.univ.filter fun d => ∃ x, ∀ j, x - d j ∉ S

/-- The finite union bound: each failing list contributes at least one missed input. -/
theorem failedXorShifts_card_le (S : Finset (Tuples v t)) (k : ℕ) :
    (failedXorShifts S k).card ≤ 2 ^ (t * v) * (2 ^ (t * v) - S.card) ^ k := by
  rw [← sum_card_xorUncovered S k, failedXorShifts, Finset.card_filter]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  · exact Nat.zero_le _

private theorem miss_fraction_le {N A k : ℕ} (hA : 0 < A) (hAN : A ≤ N)
    (hk : (N : ℝ) / A * (1 + Real.log N) ≤ k) :
    ((N * (N - A) ^ k : ℕ) : ℝ) / (N ^ k : ℕ) ≤ Real.exp (-1) := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA
  have han : (A : ℝ) ≤ N := by exact_mod_cast hAN
  have hn := ha.trans_le han
  have hmul : 1 + Real.log N ≤ (k : ℝ) * (A / (N : ℝ)) := by
    calc
      _ = (N : ℝ) / A * (1 + Real.log N) * (A / (N : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  have hfrac : ((N : ℝ) - A) / N ≤ Real.exp (-(A / (N : ℝ))) := by
    rw [sub_div, div_self hn.ne']
    exact Real.one_sub_le_exp_neg _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hAN, Nat.cast_pow, mul_div_assoc, ← div_pow]
  calc
    _ ≤ (N : ℝ) * Real.exp (-(A / (N : ℝ))) ^ k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr han) hn.le) hfrac k) hn.le
    _ = Real.exp (Real.log N + (k : ℝ) * -(A / (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hn, Real.exp_nat_mul]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [mul_neg]; linarith)

/-- Addition in `Tuples v t` is bitwise XOR, separately on every coordinate. -/
theorem StorageSet.xor_translate (hS : StorageSet I S) (d : Tuples v t) :
    StorageSet I (S.image (· + d)) := by
  intro x hx y hy i h
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  simp only [Pi.add_apply] at h ⊢
  exact congrArg (· + d i) (hS u hu w hw i fun j hj => add_right_cancel (h j hj))

/-- The real-valued shift budget before rounding up. -/
def xorCoverBound (v t a : ℕ) : ℝ :=
  (2 : ℝ) ^ (t * v) / a * (1 + (t : ℝ) * v * Real.log 2)

/-- With independent uniform shifts the probability of missing any input is at most `1/e`. -/
theorem xor_cover_failure_le (S : Finset (Tuples v t)) (hne : S.Nonempty)
    {k : ℕ} (hk : xorCoverBound v t S.card ≤ k) :
    ((failedXorShifts S k).card : ℝ) / Fintype.card (Fin k → Tuples v t) ≤ Real.exp (-1) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_tuples]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (failedXorShifts_card_le S k))
    (by positivity)).trans ?_
  refine miss_fraction_le (Finset.card_pos.mpr hne) (by rw [← card_tuples]; exact S.card_le_univ) ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  exact hk

private theorem exists_xor_shifts (S : Finset (Tuples v t)) (hne : S.Nonempty) :
    ∃ d : Fin ⌈xorCoverBound v t S.card⌉₊ → Tuples v t, ∀ x, ∃ j, x - d j ∈ S := by
  have h := (xor_cover_failure_le S hne (Nat.le_ceil _)).trans_lt
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [div_lt_one (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_lt, ← Finset.card_univ] at h
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [failedXorShifts, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_forall, not_not] at hd
  exact ⟨d, hd⟩

theorem StorageSet.xor_cover (hS : StorageSet I S) (hne : S.Nonempty) :
    ∃ d : Fin ⌈xorCoverBound v t S.card⌉₊ → Tuples v t,
      (∀ j, StorageSet I (S.image (· + d j))) ∧
      ∀ x, ∃ j, x ∈ S.image (· + d j) := by
  obtain ⟨d, hd⟩ := exists_xor_shifts S hne
  refine ⟨d, fun j => hS.xor_translate (d j), fun x => ?_⟩
  obtain ⟨j, hj⟩ := hd x
  exact ⟨j, Finset.mem_image.mpr ⟨_, hj, sub_add_cancel _ _⟩⟩

/-- A single maximum storage set suffices: subtracting one of the indicated
shifts brings any input into that set. -/
theorem exists_xor_cover (I : IndexInstance v) (t : ℕ) :
    ∃ S : Finset (Tuples v t), StorageSet I S ∧ S.card = storageMax I t ∧
      ∃ d : Fin ⌈xorCoverBound v t (storageMax I t)⌉₊ → Tuples v t,
        ∀ x, ∃ j, x - d j ∈ S := by
  obtain ⟨S, hS, hcard⟩ := exists_storageMax I t
  have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ storageMax_pos I t)
  refine ⟨S, hS, hcard, ?_⟩
  rw [← hcard]
  exact exists_xor_shifts S hne

/-- Extend a recovery function arbitrarily on side information not seen in `S`. -/
theorem StorageSet.exists_decoder (hS : StorageSet I S) (i : Fin v) :
    ∃ f : (↥(I.side i) → Bits t) → Bits t, ∀ x ∈ S, f (fun j => x j.val) = x i := by
  have h (z : ↥(I.side i) → Bits t) :
      ∃ a : Bits t, ∀ x ∈ S, (fun j : ↥(I.side i) => x j.val) = z → a = x i := by
    by_cases hz : ∃ x ∈ S, (fun j : ↥(I.side i) => x j.val) = z
    · obtain ⟨x, hx, he⟩ := hz
      refine ⟨x i, fun y hy hyz => hS x hx y hy i ?_⟩
      exact fun j hj => congrFun (he.trans hyz.symm) ⟨j, hj⟩
    · exact ⟨0, fun x hx he => (hz ⟨x, hx, he⟩).elim⟩
  choose f hf using h
  exact ⟨f, fun x hx => hf _ x hx rfl⟩

/-- A cover need not be disjoint: the encoder selects one covering label per input.
Taking `S = univ` gives the zero-error criterion. -/
theorem exists_code_iff_storage_cover (I : IndexInstance v) (S : Finset (Tuples v t)) (b : ℕ) :
    (∃ C : IndexCode I t b, S ⊆ C.successSet) ↔
      ∃ F : Bits b → Finset (Tuples v t), (∀ u, StorageSet I (F u)) ∧
        S ⊆ Finset.univ.biUnion F := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨_, C.storage_fiber, fun x hx => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨C.enc x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hC hx, rfl⟩⟩
  · rintro ⟨F, hF, h⟩
    have cover : ∀ x ∈ S, ∃ u, x ∈ F u := fun x hx => by simpa using h hx
    choose! enc henc using cover
    choose dec hdec using fun i u => (hF u).exists_decoder i
    let C : IndexCode I t b := ⟨enc, dec⟩
    exact ⟨C, fun x hx => C.mem_successSet.mpr fun i => hdec i _ x (henc x hx)⟩

/-- On each covered input send a translate index. Each receiver removes the
known shifts, uses its decoder for `S`, and restores the demanded shift. -/
theorem StorageSet.exists_code_of_shifts (hS : StorageSet I S) {k : ℕ}
    (d : Fin k → Tuples v t) (hb : k ≤ 2 ^ b) :
    ∃ C : IndexCode I t b, ∀ x, (∃ j, x - d j ∈ S) → C.Success x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := Bits b) (by simpa using hb)
  choose recover hrec using hS.exists_decoder
  let enc (x : Tuples v t) := if h : ∃ j, x - d j ∈ S then e h.choose else 0
  let shift : Bits b → Tuples v t := Function.extend e d (fun _ => 0)
  let dec (i : Fin v) (u : Bits b) (z : ↥(I.side i) → Bits t) :=
    recover i (fun j => z j - shift u j.val) + shift u i
  refine ⟨⟨enc, dec⟩, ?_⟩
  intro x hx i
  change dec i (enc x) (fun j => x j.val) = x i
  unfold enc dec shift
  rw [dite_eq_left hx, e.injective.extend_apply]
  change recover i (fun j => (x - d hx.choose) j.val) + d hx.choose i = x i
  rw [hrec i _ hx.choose_spec, Pi.sub_apply, sub_add_cancel]

/-- Some list of `2^b` shifts misses at most the mean fraction of inputs. -/
theorem StorageSet.exists_avgError_bound (hS : StorageSet I S) (b : ℕ) :
    ∃ C : IndexCode I t b,
      C.avgError ≤ (1 - (S.card : ℝ) / (2 : ℝ) ^ (t * v)) ^ (2 ^ b : ℕ) := by
  let k : ℕ := 2 ^ b
  obtain ⟨d, _, hmin⟩ := Finset.univ.exists_min_image
    (fun d : Fin k → Tuples v t => (xorUncovered S d).card) Finset.univ_nonempty
  obtain ⟨C, hC⟩ := hS.exists_code_of_shifts (b := b) d le_rfl
  have hmiss : C.successSetᶜ ⊆ xorUncovered S d := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
    exact Finset.mem_compl.mp hx (C.mem_successSet.mpr (hC x ⟨j, hj⟩))
  have hcnt : (C.successSetᶜ).card * (2 ^ (t * v)) ^ k ≤
      (2 ^ (t * v) - S.card) ^ k * 2 ^ (t * v) := by
    calc
      _ = ∑ _d : Fin k → Tuples v t, (C.successSetᶜ).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun (α := Fin k),
          Fintype.card_fin, card_tuples, smul_eq_mul, mul_comm]
      _ ≤ ∑ d' : Fin k → Tuples v t, (xorUncovered S d').card :=
        Finset.sum_le_sum fun d' hd' => (Finset.card_le_card hmiss).trans (hmin d' hd')
      _ = _ := (sum_card_xorUncovered S k).trans (mul_comm _ _)
  rw [Finset.card_compl, card_tuples] at hcnt
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcnt
  push_cast [S.card_le_univ.trans_eq (card_tuples v t),
    C.successSet.card_le_univ.trans_eq (card_tuples v t)] at hreal
  refine ⟨C, ?_⟩
  rw [IndexCode.avgError, ← div_self (show (2 : ℝ) ^ (t * v) ≠ 0 by positivity),
    ← sub_div, ← sub_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact hreal

theorem exists_avgError_bound (I : IndexInstance v) (t b : ℕ) :
    ∃ C : IndexCode I t b,
      C.avgError ≤ (1 - (storageMax I t : ℝ) / (2 : ℝ) ^ (t * v)) ^ (2 ^ b : ℕ) := by
  obtain ⟨S, hS, hc⟩ := exists_storageMax I t
  rw [← hc]
  exact hS.exists_avgError_bound b

theorem StorageSet.exists_zeroError_of_shifts (hS : StorageSet I S) {k : ℕ}
    (d : Fin k → Tuples v t) (hc : ∀ x, ∃ j, x - d j ∈ S) (hb : k ≤ 2 ^ b) :
    ∃ C : IndexCode I t b, ∀ x, C.Success x := by
  obtain ⟨C, hC⟩ := hS.exists_code_of_shifts d hb
  exact ⟨C, fun x => hC x (hc x)⟩

theorem exists_zeroError_of_cover_bound (I : IndexInstance v) (t b : ℕ)
    (hb : ⌈xorCoverBound v t (storageMax I t)⌉₊ ≤ 2 ^ b) :
    ∃ C : IndexCode I t b, ∀ x, C.Success x := by
  obtain ⟨S, hS, _, d, hc⟩ := exists_xor_cover I t
  exact hS.exists_zeroError_of_shifts d hc hb

/-- Rounding the logarithm of the real budget up already gives enough bits
to index the rounded number of shifts. Both bounds concern this particular width. -/
theorem StorageSet.xor_cover_bits (hS : StorageSet I S) (hne : S.Nonempty) :
    let b := ⌈Real.logb 2 (xorCoverBound v t S.card)⌉₊
    (⌈xorCoverBound v t S.card⌉₊ ≤ 2 ^ b ∧ ∃ C : IndexCode I t b, ∀ x, C.Success x) ∧
      (t : ℝ) * v - Real.logb 2 S.card ≤ b ∧
      (b : ℝ) ≤ (t : ℝ) * v - Real.logb 2 S.card +
        Real.logb 2 (1 + (t : ℝ) * v * Real.log 2) + 1 := by
  let B := xorCoverBound v t S.card
  have ha : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le
    · rw [one_le_div ha]
      exact_mod_cast S.card_le_univ.trans_eq (card_tuples v t)
    · exact le_add_of_nonneg_right (by positivity)
  let b := ⌈Real.logb 2 B⌉₊
  have hb : ⌈B⌉₊ ≤ 2 ^ b := by
    rw [Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le hB)]
    exact Nat.le_ceil _
  obtain ⟨d, hc⟩ := exists_xor_shifts S hne
  have he : Real.logb 2 B = (t : ℝ) * v - Real.logb 2 S.card +
      Real.logb 2 (1 + (t : ℝ) * v * Real.log 2) := by
    unfold B xorCoverBound
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_div (by positivity) ha.ne',
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
  refine ⟨⟨hb, hS.exists_zeroError_of_shifts d hc hb⟩, ?_, ?_⟩
  · refine le_trans ?_ (Nat.le_ceil (Real.logb 2 B))
    rw [he]
    exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num)
      (le_add_of_nonneg_right (by positivity)))
  · exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hB)).le.trans_eq
      (congrArg (· + 1) he)

/-- A finite-block zero-error code with explicit rounding and covering overhead. -/
theorem StorageSet.exists_zeroError_bound (hS : StorageSet I S) (hne : S.Nonempty) :
    ∃ (b : ℕ) (C : IndexCode I t b), (∀ x, C.Success x) ∧
      (b : ℝ) ≤ (t : ℝ) * v - Real.logb 2 S.card +
        Real.logb 2 (1 + (t : ℝ) * v * Real.log 2) + 1 := by
  obtain ⟨⟨_, C, hC⟩, _, hb⟩ := hS.xor_cover_bits hne
  exact ⟨_, C, hC, hb⟩

theorem exists_zeroError_bound (I : IndexInstance v) (t : ℕ) :
    ∃ (b : ℕ) (C : IndexCode I t b), (∀ x, C.Success x) ∧
      (b : ℝ) ≤ (t : ℝ) * v - Real.logb 2 (storageMax I t) +
        Real.logb 2 (1 + (t : ℝ) * v * Real.log 2) + 1 := by
  obtain ⟨S, hS, hc⟩ := exists_storageMax I t
  rw [← hc]
  exact hS.exists_zeroError_bound (Finset.card_pos.mp (hc.symm ▸ storageMax_pos I t))

/-! ## Cartesian amplification -/

/-- Concatenate two stored words separately at each vertex. -/
theorem StorageSet.cartesian_product {u : ℕ} {T : Finset (Tuples v u)}
    (hS : StorageSet I S) (hT : StorageSet I T) :
    ∃ P : Finset (Tuples v (t + u)), StorageSet I P ∧ P.card = S.card * T.card := by
  let join : Bits t × Bits u ≃ Bits (t + u) := Fin.appendEquiv t u
  let pack : Tuples v t × Tuples v u ≃ Tuples v (t + u) :=
    (Equiv.arrowProdEquivProdArrow (Fin v) (fun _ => Bits t) (fun _ => Bits u)).symm.trans
      ((Equiv.refl _).arrowCongr join)
  refine ⟨(S ×ˢ T).image pack, ?_, ?_⟩
  · intro x hx y hy i h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_product] at hp hq
    have hknown (j : Fin v) (hj : j ∈ I.side i) :
        (p.1 j, p.2 j) = (q.1 j, q.2 j) := join.injective (h j hj)
    exact congrArg join (Prod.ext
      (hS _ hp.1 _ hq.1 i fun j hj => congrArg Prod.fst (hknown j hj))
      (hT _ hp.2 _ hq.2 i fun j hj => congrArg Prod.snd (hknown j hj)))
  · rw [Finset.card_image_of_injective _ pack.injective, Finset.card_product]

theorem StorageSet.cartesian_power (hS : StorageSet I S) (n : ℕ) :
    ∃ P : Finset (Tuples v (n * t)), StorageSet I P ∧ P.card = S.card ^ n := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact ⟨{0}, by simp [StorageSet], Finset.card_singleton _⟩
  | succ n ih =>
    obtain ⟨P, hP, hc⟩ := ih
    rw [Nat.succ_mul, pow_succ, ← hc]
    exact hP.cartesian_product hS

/-- Cover the entire power at once, paying the logarithmic overhead only once. -/
theorem StorageSet.exists_zeroError_power (hS : StorageSet I S) (hne : S.Nonempty) (n : ℕ) :
    ∃ (b : ℕ) (C : IndexCode I (n * t) b), (∀ x, C.Success x) ∧
      (b : ℝ) ≤ n * ((t : ℝ) * v - Real.logb 2 S.card) +
        Real.logb 2 (1 + (n : ℝ) * t * v * Real.log 2) + 1 := by
  obtain ⟨P, hP, hc⟩ := hS.cartesian_power n
  have hne' : P.Nonempty := Finset.card_pos.mp (hc.symm ▸ pow_pos (Finset.card_pos.mpr hne) n)
  obtain ⟨b, C, hC, hb⟩ := hP.exists_zeroError_bound hne'
  refine ⟨b, C, hC, ?_⟩
  rw [mul_sub, ← mul_assoc]
  rwa [hc, Nat.cast_pow, Real.logb_pow, Nat.cast_mul] at hb

/-- Convert any code with joint success at least `q > 0` to zero error on `n` blocks,
using only a successful fiber of the original encoder. -/
theorem IndexCode.exists_zeroError_power_of_success (C : IndexCode I t b) {q : ℝ}
    (hq : 0 < q) (hs : q ≤ 1 - C.avgError) (n : ℕ) :
    ∃ (c : ℕ) (D : IndexCode I (n * t) c), (∀ x, D.Success x) ∧
      (c : ℝ) ≤ n * ((b : ℝ) - Real.logb 2 q) +
        Real.logb 2 (1 + (n : ℝ) * t * v * Real.log 2) + 1 := by
  obtain ⟨u, hne, hu⟩ := C.exists_fiber_of_success hq hs
  obtain ⟨c, D, hD, hc⟩ := (C.storage_fiber u).exists_zeroError_power hne n
  exact ⟨c, D, hD, hc.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) le_rfl)⟩

theorem storageMax_mul_le (I : IndexInstance v) (t u : ℕ) :
    storageMax I t * storageMax I u ≤ storageMax I (t + u) := by
  obtain ⟨S, hS, hs⟩ := exists_storageMax I t
  obtain ⟨T, hT, ht⟩ := exists_storageMax I u
  obtain ⟨P, hP, hc⟩ := hS.cartesian_product hT
  rw [← hs, ← ht, ← hc]
  exact hP.card_le

theorem storageMax_pow_le (I : IndexInstance v) (t n : ℕ) :
    storageMax I t ^ n ≤ storageMax I (n * t) := by
  obtain ⟨S, hS, hcard⟩ := exists_storageMax I t
  obtain ⟨P, hP, hpow⟩ := hS.cartesian_power n
  rw [← hcard, ← hpow]
  exact hP.card_le

/-- The supremum defining `γ` is a limit along all lengths, by subadditivity of `-log₂ A_t`. -/
theorem tendsto_storageRate (I : IndexInstance v) :
    Tendsto (fun t : ℕ => Real.logb 2 (storageMax I t) / t) atTop (𝓝 (AsymptoticStorageRate I)) := by
  have hs : Subadditive (fun n => -Real.logb 2 (storageMax I n)) := by
    intro m n
    have hm : 0 < (storageMax I m : ℝ) := Nat.cast_pos.mpr (storageMax_pos I m)
    have hn : 0 < (storageMax I n : ℝ) := Nat.cast_pos.mpr (storageMax_pos I n)
    rw [← neg_add, neg_le_neg_iff, ← Real.logb_mul hm.ne' hn.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (mul_pos hm hn)
      (by exact_mod_cast storageMax_mul_le I m n)
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨n, hn, h⟩ : ∃ n : ℕ, 0 < n ∧ l < Real.logb 2 (storageMax I n) / n := by
      by_contra! h
      exact hl.not_ge (asymptoticStorageRate_le I h)
    have he := hs.eventually_div_lt_of_div_lt (L := -l) hn.ne'
      (by simpa only [neg_div, neg_lt_neg_iff] using h)
    simpa only [neg_div, neg_lt_neg_iff] using he
  · exact (eventually_gt_atTop 0).mono fun n hn => (storageRate_le I hn).trans_lt hu

/-! ## Minimum broadcast length -/

/-- Fewest broadcast bits at blocklength `t` with joint error at most `p`. -/
def minBroadcastBits (I : IndexInstance v) (t : ℕ) (p : ℝ≥0) : ℕ :=
  sInf {b : ℕ | ∃ C : IndexCode I t b, C.avgError ≤ p}

theorem minBroadcastBits_spec (I : IndexInstance v) (t : ℕ) (p : ℝ≥0) :
    IsLeast {b : ℕ | ∃ C : IndexCode I t b, C.avgError ≤ p} (minBroadcastBits I t p) := by
  obtain ⟨b, C, hC, _⟩ := exists_zeroError_bound I t
  exact ⟨Nat.sInf_mem ⟨b, C, (C.avgError_eq_zero hC).trans_le p.coe_nonneg⟩,
    fun _ h => Nat.sInf_le h⟩

/-- The two deviations from `tv - log₂ A_t` are the success penalty and the
covering overhead, including rounding to an integral number of bits. -/
theorem minBroadcastBits_bounds (I : IndexInstance v) (t : ℕ) {p : ℝ≥0} (hp : (p : ℝ) < 1) :
    (t : ℝ) * v - Real.logb 2 (storageMax I t) + Real.logb 2 (1 - (p : ℝ)) ≤ minBroadcastBits I t p ∧
    (minBroadcastBits I t p : ℝ) ≤ (t : ℝ) * v - Real.logb 2 (storageMax I t) +
      (Real.logb 2 (1 + (t : ℝ) * v * Real.log 2) + 1) := by
  obtain ⟨hmin, hleast⟩ := minBroadcastBits_spec I t p
  constructor
  · obtain ⟨C, hC⟩ := hmin
    exact le_sub_iff_add_le.mp (C.bits_converse_of_success (sub_pos.mpr hp) (sub_le_sub_left hC 1))
  · obtain ⟨b, C, hC, hb⟩ := exists_zeroError_bound I t
    have h : minBroadcastBits I t p ≤ b :=
      hleast ⟨C, (C.avgError_eq_zero hC).trans_le p.coe_nonneg⟩
    rw [← add_assoc]
    exact (Nat.cast_le.mpr h).trans hb

private theorem tendsto_log_overhead {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (Real.logb 2 (1 + (n : ℝ) * a) + 1) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => (Real.logb 2 (1 + a) + 1) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := hlog.add hconst
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine Eventually.of_forall fun n => div_nonneg (add_nonneg ?_ zero_le_one) (by positivity)
    exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hcmp := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < 1 + (n : ℝ) * a by positivity)
    (show 1 + (n : ℝ) * a ≤ (n : ℝ) * (1 + a) by linarith)
  rw [Real.logb_mul hn0.ne' (by positivity)] at hcmp
  rw [← add_div, ← add_assoc]
  exact div_le_div_of_nonneg_right (add_le_add hcmp le_rfl) hn0.le

/-- Positive success requirements may even decrease to zero, provided their
negative logarithm is sublinear in the blocklength. -/
theorem tendsto_minBroadcastBits_of_log (I : IndexInstance v) {p : ℕ → ℝ≥0}
    (hp : ∀ᶠ t in atTop, (p t : ℝ) < 1)
    (hlog : Tendsto (fun t => Real.logb 2 (1 - (p t : ℝ)) / t) atTop (𝓝 0)) :
    Tendsto (fun t => (minBroadcastBits I t (p t) : ℝ) / t)
      atTop (𝓝 ((v : ℝ) - AsymptoticStorageRate I)) := by
  have hrate := (tendsto_storageRate I).const_sub (v : ℝ)
  have hlo := hrate.add hlog
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi := hrate.add (tendsto_log_overhead (show 0 ≤ (v : ℝ) * Real.log 2 by positivity))
  rw [add_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hp] with t ht hpt
    have h := div_le_div_of_nonneg_right (minBroadcastBits_bounds I t hpt).1
      (Nat.cast_nonneg (α := ℝ) t)
    rwa [add_div, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht.ne')] at h
  · filter_upwards [eventually_gt_atTop 0, hp] with t ht hpt
    have h := div_le_div_of_nonneg_right (minBroadcastBits_bounds I t hpt).2
      (Nat.cast_nonneg (α := ℝ) t)
    rwa [add_div, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht.ne'),
      mul_assoc (t : ℝ) (v : ℝ)] at h

/-- This includes zero error, vanishing error and every fixed error below one. -/
theorem tendsto_minBroadcastBits (I : IndexInstance v) {p : ℕ → ℝ≥0} {δ : ℝ≥0}
    (hp : Tendsto p atTop (𝓝 δ)) (hδ : δ < 1) :
    Tendsto (fun t => (minBroadcastBits I t (p t) : ℝ) / t)
      atTop (𝓝 ((v : ℝ) - AsymptoticStorageRate I)) := by
  have h := NNReal.tendsto_coe.mpr hp
  have hd : (δ : ℝ) < 1 := by exact_mod_cast hδ
  exact tendsto_minBroadcastBits_of_log I (h.eventually_lt_const hd)
    (((h.const_sub 1).logb (sub_pos.mpr hd).ne').div_atTop tendsto_natCast_atTop_atTop)

/-! ## Operational rates -/

/-- Cover each Cartesian power of the same `S` with one shift list. The
constructed widths have the claimed limit even when `S` is not maximal. -/
theorem StorageSet.xor_cover_amplification (hS : StorageSet I S) (hne : S.Nonempty) (ht : 0 < t) :
    let b (n : ℕ) := ⌈Real.logb 2 (xorCoverBound v (n * t) (S.card ^ n))⌉₊
    (∀ n, ⌈xorCoverBound v (n * t) (S.card ^ n)⌉₊ ≤ 2 ^ b n ∧
      ∃ C : IndexCode I (n * t) (b n), ∀ x, C.Success x) ∧
    Tendsto (fun n => (b n : ℝ) / (n * t : ℕ)) atTop
      (𝓝 ((v : ℝ) - Real.logb 2 S.card / t)) := by
  choose P hP hcard using hS.cartesian_power
  have h (n : ℕ) := (hP n).xor_cover_bits (Finset.card_pos.mp
    ((hcard n).symm ▸ pow_pos (Finset.card_pos.mpr hne) n))
  refine ⟨fun n => ?_, ?_⟩
  · have hc := (h n).1
    rwa [hcard n] at hc
  have hb n := (h n).2
  simp_rw [hcard] at hb
  have hlo : Tendsto (fun n : ℕ =>
      (((n * t : ℕ) : ℝ) * v - Real.logb 2 (S.card ^ n : ℕ)) / (n * t : ℕ))
      atTop (𝓝 ((v : ℝ) - Real.logb 2 S.card / t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity), Nat.cast_pow, Real.logb_pow, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have htend : Tendsto (fun n : ℕ => n * t) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n ht) tendsto_id
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi := hlo.add
    ((tendsto_log_overhead (show 0 ≤ (v : ℝ) * Real.log 2 by positivity)).comp htend)
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => div_le_div_of_nonneg_right (hb n).1 (by positivity)) ?_
  intro n
  simp only [Function.comp_apply, ← add_div, ← mul_assoc, ← add_assoc]
  exact div_le_div_of_nonneg_right (hb n).2 (by positivity)

/-- No divisibility restriction on the blocklength is needed for zero-error achievability. -/
theorem eventually_exists_zeroError (I : IndexInstance v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (b : ℕ) (C : IndexCode I t b), (∀ x, C.Success x) ∧
      (b : ℝ) / t ≤ (v : ℝ) - AsymptoticStorageRate I + ε := by
  have h := tendsto_minBroadcastBits I (p := fun _ => 0) tendsto_const_nhds zero_lt_one
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right _ hε)] with t ht
  obtain ⟨C, hC⟩ := (minBroadcastBits_spec I t 0).1
  exact ⟨_, C, C.avgError_eq_zero_iff.mp (le_antisymm hC C.avgError_nonneg), ht.le⟩

theorem BroadcastAchievable.converse {z : Bool} {R : ℝ} (h : BroadcastAchievable I z R) :
    (v : ℝ) - AsymptoticStorageRate I ≤ R := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
  have hp : 0 < min (ε / 2) (1 / 2) := by positivity
  obtain ⟨t, b, ht, htT, hb, C, hC⟩ := h _ hp T
  have he : C.avgError ≤ 1 / 2 := by
    cases z
    · exact le_trans hC (min_le_right _ _)
    · rw [C.avgError_eq_zero hC]
      norm_num
  have hslack : 1 / (t : ℝ) ≤ ε / 2 := by
    have hh := hT.le.trans (Nat.cast_le.mpr htT)
    rw [div_le_iff₀ hε] at hh
    rw [div_le_iff₀ (Nat.cast_pos.mpr ht)]
    linarith
  linarith [C.rate_converse ht he, min_le_left (ε / 2) (1 / 2)]

/-- The achievable set is the same closed ray for both error conventions. -/
theorem broadcastAchievable_iff (I : IndexInstance v) (z : Bool) (R : ℝ) :
    BroadcastAchievable I z R ↔ (v : ℝ) - AsymptoticStorageRate I ≤ R := by
  refine ⟨BroadcastAchievable.converse, ?_⟩
  intro hR ε hε T
  obtain ⟨t, ht, htT, b, C, hC, hb⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop T).and
      (eventually_exists_zeroError I hε))).exists
  refine ⟨t, b, ht, htT, hb.trans (add_le_add hR le_rfl), C, ?_⟩
  cases z
  · exact (C.avgError_eq_zero hC).trans_le hε.le
  · exact hC

theorem broadcastAchievable_of_block (I : IndexInstance v) (z : Bool) (ht : 0 < t) :
    BroadcastAchievable I z ((v : ℝ) - Real.logb 2 (storageMax I t) / t) :=
  (broadcastAchievable_iff I z _).2 (sub_le_sub_left (storageRate_le I ht) _)

theorem broadcastRate_eq_sub_storageRate (I : IndexInstance v) :
    BroadcastRate I = (v : ℝ) - AsymptoticStorageRate I := by
  simp_rw [BroadcastRate, broadcastAchievable_iff]
  exact csInf_Ici

/-- At a rate `δ` below the operational threshold, joint success is exponentially small. -/
theorem IndexCode.success_le_of_gap (C : IndexCode I t b) (ht : 0 < t)
    {δ : ℝ} (hgap : (b : ℝ) / t + δ ≤ BroadcastRate I) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-δ * t) := by
  rcases le_or_gt (1 - C.avgError) 0 with h | h
  · exact h.trans (by positivity)
  rw [← Real.logb_le_iff_le_rpow (by norm_num) h, ← div_le_iff₀ (Nat.cast_pos.mpr ht)]
  rw [broadcastRate_eq_sub_storageRate] at hgap
  linarith [C.rate_converse_of_success ht h le_rfl]

theorem zeroErrorBroadcastRate_eq_sub_storageRate (I : IndexInstance v) :
    ZeroErrorBroadcastRate I = (v : ℝ) - AsymptoticStorageRate I := by
  simp_rw [ZeroErrorBroadcastRate, broadcastAchievable_iff]
  exact csInf_Ici

theorem zeroErrorBroadcastRate_eq_broadcastRate (I : IndexInstance v) :
    ZeroErrorBroadcastRate I = BroadcastRate I := by
  rw [zeroErrorBroadcastRate_eq_sub_storageRate, broadcastRate_eq_sub_storageRate]

alias broadcastRate_eq := broadcastRate_eq_sub_storageRate
alias zeroErrorBroadcastRate_eq := zeroErrorBroadcastRate_eq_sub_storageRate

theorem storage_duality (I : IndexInstance v) :
    ZeroErrorBroadcastRate I = BroadcastRate I ∧
      BroadcastRate I = (v : ℝ) - AsymptoticStorageRate I :=
  ⟨zeroErrorBroadcastRate_eq_broadcastRate I, broadcastRate_eq_sub_storageRate I⟩

/-! ## Optimal joint success at a fixed broadcast budget -/

def optimalSuccess (I : IndexInstance v) (t b : ℕ) : ℝ :=
  ⨆ C : IndexCode I t b, 1 - C.avgError

theorem optimalSuccess_spec (I : IndexInstance v) (t b : ℕ) :
    IsGreatest (Set.range fun C : IndexCode I t b => 1 - C.avgError) (optimalSuccess I t b) := by
  have : Nonempty (IndexCode I t b) := ⟨⟨fun _ => 0, fun _ _ _ => 0⟩⟩
  have : Finite (IndexCode I t b) := Finite.of_injective
    (fun C : IndexCode I t b => (C.enc, C.dec)) (by rintro ⟨_, _⟩ ⟨_, _⟩; simp)
  exact Finite.isGreatest_ciSup _

theorem optimalSuccess_eq_one_iff (I : IndexInstance v) (t b : ℕ) :
    optimalSuccess I t b = 1 ↔ ∃ C : IndexCode I t b, ∀ x, C.Success x := by
  obtain ⟨⟨C, hC⟩, hmax⟩ := optimalSuccess_spec I t b
  constructor
  · intro h
    exact ⟨C, C.avgError_eq_zero_iff.mp (by linarith)⟩
  · rintro ⟨D, hD⟩
    have h := hmax (Set.mem_range_self D)
    linarith [D.avgError_eq_zero hD, C.avgError_nonneg]

private theorem half_min_le_hit {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    min 1 ((n : ℝ) * x) / 2 ≤ 1 - (1 - x) ^ n := by
  have hp := pow_nonneg (sub_nonneg.mpr hx') n
  have hu : (1 - x) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx') (sub_le_self _ hx)
  have h : (1 + (n : ℝ) * x) * (1 - x) ^ n ≤ 1 := by
    calc
      _ ≤ (1 + x) ^ n * (1 - x) ^ n :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) n) hp
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) (by nlinarith)
  -- Split the minimum into its contributions on a miss and on a hit.
  linarith only [h, mul_le_mul_of_nonneg_right (min_le_right 1 ((n : ℝ) * x)) hp,
    mul_le_mul_of_nonneg_right (min_le_left 1 ((n : ℝ) * x)) (sub_nonneg.mpr hu)]

/-- Random XOR shifts achieve at least half of the capped fiber bound at every width. -/
theorem optimalSuccess_bounds (I : IndexInstance v) (t b : ℕ) :
    let U := min 1 ((2 : ℝ) ^ b * storageMax I t / 2 ^ (t * v))
    U / 2 ≤ optimalSuccess I t b ∧ optimalSuccess I t b ≤ U := by
  have hs := optimalSuccess_spec I t b
  constructor
  · obtain ⟨C, hC⟩ := exists_avgError_bound I t b
    have ha : (storageMax I t : ℝ) / 2 ^ (t * v) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast storageMax_le I t)
    have h := half_min_le_hit (by positivity) ha (2 ^ b)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc] at h
    exact h.trans ((sub_le_sub_left hC 1).trans (hs.2 (Set.mem_range_self C)))
  · obtain ⟨C, hC⟩ := hs.1
    rw [← hC]
    exact le_min (sub_le_self _ C.avgError_nonneg)
      ((le_div_iff₀ (by positivity)).mpr C.fiber_converse)

private theorem optimalSuccess_eq_of_card_le (C : IndexCode I t b)
    (h : 2 ^ b * storageMax I t ≤ C.successSet.card) :
    optimalSuccess I t b = (2 : ℝ) ^ b * storageMax I t / 2 ^ (t * v) := by
  refine le_antisymm ((optimalSuccess_bounds I t b).2.trans (min_le_right _ _)) ?_
  refine le_trans ?_ ((optimalSuccess_spec I t b).2 (Set.mem_range_self C))
  rw [IndexCode.avgError, sub_sub_cancel]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- The uncapped fiber bound is attained exactly by packing `2^b` maximum
storage sets. At `2^b A_t = 2^(tv)` this packing is a partition of all inputs. -/
theorem optimalSuccess_eq_fiber_bound_iff (I : IndexInstance v) (t b : ℕ) :
    optimalSuccess I t b = (2 : ℝ) ^ b * storageMax I t / 2 ^ (t * v) ↔
      ∃ F : Bits b → Finset (Tuples v t), (∀ u, StorageSet I (F u)) ∧
        (∀ u, (F u).card = storageMax I t) ∧ Pairwise (fun u w => Disjoint (F u) (F w)) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (optimalSuccess_spec I t b).1
    rw [← hC, eq_div_iff (by positivity)] at h
    refine ⟨_, C.storage_fiber, C.fiber_converse_eq_iff.mp h, fun u w huw => ?_⟩
    exact Finset.disjoint_left.mpr fun _ hxu hxw =>
      huw ((Finset.mem_filter.mp hxu).2.symm.trans (Finset.mem_filter.mp hxw).2)
  · rintro ⟨F, hF, hc, hd⟩
    obtain ⟨C, hC⟩ := (exists_code_iff_storage_cover I (Finset.univ.biUnion F) b).mpr
      ⟨F, hF, Finset.Subset.refl _⟩
    apply optimalSuccess_eq_of_card_le C
    have hcard := Finset.card_le_card hC
    rw [Finset.card_biUnion (fun u _ w _ h => hd h)] at hcard
    simpa [hc] using hcard

namespace StorageSet

variable (hS : StorageSet I S) (A : Finset (Fin v))
  (hA : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ A, x i = y i) → x = y)
include hS hA

/-- Shifts supported outside `A` give disjoint translates: the unchanged
coordinates identify the stored word, after which cancellation identifies the shift. -/
theorem exists_code_of_projection (hb : b + t * A.card ≤ t * v) :
    ∃ C : IndexCode I t b, 2 ^ b * S.card ≤ C.successSet.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (2 ^ b)) (β := ↥(Aᶜ) → Bits t) (by
      rw [Fintype.card_fin, Fintype.card_fun, card_bits, Fintype.card_coe,
        Finset.card_compl, Fintype.card_fin, ← pow_mul, Nat.mul_sub]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le hb))
  let d (j : Fin (2 ^ b)) (i : Fin v) : Bits t :=
    if hi : i ∈ Aᶜ then e j ⟨i, hi⟩ else 0
  obtain ⟨C, hC⟩ := hS.exists_code_of_shifts (b := b) d le_rfl
  let place (p : Fin (2 ^ b) × ↥S) : ↥C.successSet :=
    ⟨p.2.val + d p.1, C.mem_successSet.mpr (hC _ ⟨p.1, by simp⟩)⟩
  have hinj : Function.Injective place := by
    rintro ⟨j, x⟩ ⟨k, y⟩ he
    have h : x.val + d j = y.val + d k := congrArg Subtype.val he
    have hxy : x.val = y.val := hA _ x.property _ y.property fun i hi => by
      simpa [d, hi] using congrFun h i
    rw [hxy] at h
    refine Prod.ext (e.injective ?_) (Subtype.ext hxy)
    funext i
    simpa only [d, dite_eq_left i.property] using congrFun (add_left_cancel h) i.val
  refine ⟨C, ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective _ hinj

/-- A determining projection of one maximum storage set makes the fiber converse sharp. -/
theorem optimalSuccess_eq_of_projection (hmax : S.card = storageMax I t)
    (hb : b + t * A.card ≤ t * v) :
    optimalSuccess I t b = (2 : ℝ) ^ b * storageMax I t / 2 ^ (t * v) := by
  obtain ⟨C, hC⟩ := hS.exists_code_of_projection A hA hb
  rw [hmax] at hC
  exact optimalSuccess_eq_of_card_le C hC

/-- At the complementary width, a perfect code exists exactly when the
maximum storage set fills the projection. This is a finite-block criterion. -/
theorem zeroError_iff_of_projection (hmax : S.card = storageMax I t)
    (hb : b + t * A.card = t * v) :
    (∃ C : IndexCode I t b, ∀ x, C.Success x) ↔ storageMax I t = 2 ^ (t * A.card) := by
  rw [← optimalSuccess_eq_one_iff, hS.optimalSuccess_eq_of_projection A hA hmax hb.le,
    div_eq_one_iff_eq (by positivity), ← hb, pow_add, mul_right_inj' (by positivity)]
  norm_cast

end StorageSet

/-- The storage deficit predicts the negative log success probability to within one bit. -/
theorem optimalSuccess_log_bounds (I : IndexInstance v) (t b : ℕ) :
    let E := max 0 ((t : ℝ) * v - Real.logb 2 (storageMax I t) - b)
    E ≤ -Real.logb 2 (optimalSuccess I t b) ∧ -Real.logb 2 (optimalSuccess I t b) ≤ E + 1 := by
  let x := (2 : ℝ) ^ b * storageMax I t / 2 ^ (t * v)
  have ha := storageMax_pos I t
  have hx : 0 < x := by unfold x; positivity
  have hp : 0 < min 1 x := lt_min zero_lt_one hx
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog : -Real.logb 2 (min 1 x) = max 0 ((t : ℝ) * v - Real.logb 2 (storageMax I t) - b) := by
    rw [(Real.strictMonoOn_logb hb).monotoneOn.map_min (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr hx), ← max_neg_neg, Real.logb_one, neg_zero]
    unfold x
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb, Nat.cast_mul]
    congr 1
    ring
  obtain ⟨hl, hu⟩ := optimalSuccess_bounds I t b
  have hpos : 0 < min 1 x / 2 := by positivity
  have hl' := Real.logb_le_logb_of_le hb hpos hl
  rw [Real.logb_div hp.ne' (by norm_num), Real.logb_self_eq_one hb] at hl'
  dsimp only
  rw [← hlog]
  exact ⟨neg_le_neg (Real.logb_le_logb_of_le hb (hpos.trans_le hl) hu), by linarith only [hl']⟩

/-- The exponent is exact for every sequence of budgets with limiting rate `R`. -/
theorem tendsto_successExponent (I : IndexInstance v) {b : ℕ → ℕ} {R : ℝ}
    (hb : Tendsto (fun t => (b t : ℝ) / t) atTop (𝓝 R)) :
    Tendsto (fun t => -Real.logb 2 (optimalSuccess I t (b t)) / t)
      atTop (𝓝 (max 0 (BroadcastRate I - R))) := by
  let E (t : ℕ) := max 0 ((t : ℝ) * v - Real.logb 2 (storageMax I t) - b t) / t
  have he : Tendsto E atTop (𝓝 (max 0 (BroadcastRate I - R))) := by
    rw [broadcastRate_eq_sub_storageRate]
    refine (tendsto_const_nhds.max
      ((tendsto_const_nhds.sub (tendsto_storageRate I)).sub hb)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    simp only [E, ← max_div_div_right ht'.le, zero_div, sub_div, mul_div_cancel_left₀ _ ht'.ne']
  have ho : Tendsto (fun t : ℕ => 1 / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := he.add ho
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hlim ?_ ?_
  · exact Eventually.of_forall fun t => div_le_div_of_nonneg_right
      (optimalSuccess_log_bounds I t (b t)).1 (by positivity)
  · refine Eventually.of_forall fun t => ?_
    simpa only [E, add_div] using div_le_div_of_nonneg_right
      (optimalSuccess_log_bounds I t (b t)).2 (show (0 : ℝ) ≤ t by positivity)

theorem tendsto_successExponent_of_le (I : IndexInstance v) (k : ℕ) (hk : (k : ℝ) ≤ BroadcastRate I) :
    Tendsto (fun t => -Real.logb 2 (optimalSuccess I t (k * t)) / t)
      atTop (𝓝 (BroadcastRate I - k)) := by
  rw [← max_eq_right (sub_nonneg.mpr hk)]
  refine tendsto_successExponent I (b := fun t => k * t) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ht.ne')]

end

end IndexCoding

#print axioms IndexCoding.IndexCode.storage_fiber
#print axioms IndexCoding.IndexCode.successSet_card_eq_sum
#print axioms IndexCoding.IndexCode.exists_large_fiber
#print axioms IndexCoding.IndexCode.fiber_converse
#print axioms IndexCoding.IndexCode.fiber_converse_eq_iff
#print axioms IndexCoding.IndexCode.exists_fiber_of_success
#print axioms IndexCoding.IndexCode.bits_converse_of_success
#print axioms IndexCoding.IndexCode.rate_converse_of_success
#print axioms IndexCoding.sum_card_xorUncovered
#print axioms IndexCoding.failedXorShifts_card_le
#print axioms IndexCoding.xor_cover_failure_le
#print axioms IndexCoding.StorageSet.xor_translate
#print axioms IndexCoding.StorageSet.xor_cover
#print axioms IndexCoding.exists_xor_cover
#print axioms IndexCoding.exists_code_iff_storage_cover
#print axioms IndexCoding.StorageSet.exists_code_of_shifts
#print axioms IndexCoding.StorageSet.exists_avgError_bound
#print axioms IndexCoding.exists_avgError_bound
#print axioms IndexCoding.StorageSet.exists_zeroError_of_shifts
#print axioms IndexCoding.exists_zeroError_of_cover_bound
#print axioms IndexCoding.StorageSet.xor_cover_bits
#print axioms IndexCoding.StorageSet.exists_zeroError_bound
#print axioms IndexCoding.exists_zeroError_bound
#print axioms IndexCoding.StorageSet.cartesian_product
#print axioms IndexCoding.StorageSet.cartesian_power
#print axioms IndexCoding.storageMax_pow_le
#print axioms IndexCoding.StorageSet.exists_zeroError_power
#print axioms IndexCoding.IndexCode.exists_zeroError_power_of_success
#print axioms IndexCoding.tendsto_storageRate
#print axioms IndexCoding.minBroadcastBits_spec
#print axioms IndexCoding.minBroadcastBits_bounds
#print axioms IndexCoding.tendsto_minBroadcastBits_of_log
#print axioms IndexCoding.tendsto_minBroadcastBits
#print axioms IndexCoding.StorageSet.xor_cover_amplification
#print axioms IndexCoding.eventually_exists_zeroError
#print axioms IndexCoding.broadcastAchievable_iff
#print axioms IndexCoding.IndexCode.success_le_of_gap
#print axioms IndexCoding.broadcastRate_eq_sub_storageRate
#print axioms IndexCoding.zeroErrorBroadcastRate_eq_sub_storageRate
#print axioms IndexCoding.zeroErrorBroadcastRate_eq_broadcastRate
#print axioms IndexCoding.storage_duality
#print axioms IndexCoding.optimalSuccess_spec
#print axioms IndexCoding.optimalSuccess_eq_one_iff
#print axioms IndexCoding.optimalSuccess_bounds
#print axioms IndexCoding.optimalSuccess_eq_fiber_bound_iff
#print axioms IndexCoding.StorageSet.exists_code_of_projection
#print axioms IndexCoding.StorageSet.optimalSuccess_eq_of_projection
#print axioms IndexCoding.StorageSet.zeroError_iff_of_projection
#print axioms IndexCoding.optimalSuccess_log_bounds
#print axioms IndexCoding.tendsto_successExponent
#print axioms IndexCoding.tendsto_successExponent_of_le
