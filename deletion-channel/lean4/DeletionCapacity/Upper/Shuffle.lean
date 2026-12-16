import BdcUpper.BulkMask

/-! Parallel lane copying by masked shifts. The schedule is itself a certificate:
the kernel checks the source lane of every output once, independently of the words. -/

namespace DeletionCapacity.Upper.Shuffle
open BdcUpper BdcUpper.Bulk

structure Move where
  stride : ℕ
  stay : ℕ
  copy : ℕ

abbrev Plan := List Move

def run (w : ℕ) : Plan → ℕ → ℕ
  | [], x => x
  | m :: ms, x =>
    let y := run w ms x
    (y &&& m.stay) ||| ((y <<< (w * m.stride)) &&& m.copy)

def source (w : ℕ) : Plan → ℕ → Option ℕ
  | [], i => some i
  | m :: ms, i =>
    let a := digit (2^w) m.stay i
    let b := digit (2^w) m.copy i
    if a = 2^w-1 ∧ b = 0 then source w ms i
    else if a = 0 ∧ b = 2^w-1 ∧ m.stride ≤ i then source w ms (i-m.stride)
    else none

private theorem digit_or (w x y i : ℕ) :
    digit (2^w) (x ||| y) i = digit (2^w) x i ||| digit (2^w) y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_testBit, Nat.testBit_or]
  cases decide (j<w) <;> simp

private theorem full (w x i : ℕ) :
    digit (2^w) x i &&& (2^w-1) = digit (2^w) x i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, digit, Nat.mod_mod]

private theorem slide (w x i s : ℕ) (h : s ≤ i) :
    digit (2^w) (x <<< (w*s)) i = digit (2^w) x (i-s) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, digit, digit, Nat.shiftLeft_eq, pow_add, pow_mul,
    Nat.mul_comm x, Nat.mul_div_mul_left _ _ (by positivity)]

theorem run_source (w : ℕ) (ms : Plan) (x i j : ℕ) (ok : source w ms i = some j) :
    digit (2^w) (run w ms x) i = digit (2^w) x j := by
  induction ms generalizing i with
  | nil =>
    simp only [source, Option.some.injEq] at ok
    rw [ok, run]
  | cons m ms ih =>
    simp only [source] at ok
    simp only [run, digit_or, digit_and]
    split at ok
    next h => simpa only [h.1, h.2, full, Nat.and_zero, Nat.or_zero] using ih _ ok
    next =>
      split at ok
      next h =>
        rw [h.1, h.2.1, Nat.and_zero, Nat.zero_or, full, slide _ _ _ _ h.2.2, ih _ ok]
      next => contradiction

def Valid (w k : ℕ) (ms : Plan) : Prop :=
  ∀ i < 2 * 2^k, source w ms i = some (i/2)

theorem valid_of_test {w k : ℕ} {ms : Plan}
    (ok : allBelow (fun i => decide (source w ms i = some (i/2))) (2 * 2^k) = true) :
    Valid w k ms := fun _ hi => of_decide_eq_true (allBelow_sound _ ok hi)

def step (w k p u : ℕ) (ms : Plan) (a : Bool) (x : ℕ) :=
  let y := if a then x >>> (w*2^k) else x
  p*x + u*(run w ms y % (2^w)^(2 * 2^k))

private theorem step_eq {w k : ℕ} {ms : Plan} (ok : Valid w k ms)
    (p u : ℕ) (a : Bool) (x : ℕ) (hx : x < (2^w)^(2 * 2^k)) :
    step w k p u ms a x = packStep (2^w) k p u a x := by
  let b := 2^w
  have hb : 0 < b := by unfold b; positivity
  let z := if a then x >>> (w*2^k) else x
  have hz : z % b^(2^k) = if a then x/b^(2^k) else x%b^(2^k) := by
    cases a
    · rfl
    · have ht : x / b^(2^k) < b^(2^k) :=
        (Nat.div_lt_iff_lt_mul (pow_pos hb _)).mpr (by rw [← pow_add, ← two_mul]; exact hx)
      simp only [z, ite_true, Nat.shiftRight_eq_div_pow, pow_mul]
      exact Nat.mod_eq_of_lt ht
  change p*x + u*(run w ms z % b^(2 * 2^k)) =
    p*x + u*dup b k (if a then x/b^(2^k) else x%b^(2^k))
  rw [← hz, ← enc_digits b (2^k), dup_enc b k hb (digit b z) (fun _ _ => Nat.mod_lt _ hb),
    ← enc_digits b (2 * 2^k)]
  have he (n : ℕ) (hn : n ≤ 2 * 2^k) :
      enc b n (digit b (run w ms z)) = enc b n (fun i => digit b z (i / 2)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [enc, enc, ih (by omega), show digit b (run w ms z) n = digit b z (n/2) from
        run_source _ _ z _ _ (ok n hn)]
  rw [he _ le_rfl]

def calcFast (w k p u : ℕ) (ms : Plan) : List Bool → ℕ → ℕ
  | [], x => x
  | a :: l, x => calcFast w k p u ms l (step w k p u ms a x)

theorem calc_eq {w k : ℕ} {ms : Plan} (ok : Valid w k ms)
    (p u M : ℕ) (hd : 0 < p + u) (l : List Bool) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * 2^k, f i ≤ M) (fit : (p+u)^l.length*M < 2^w) :
    calcFast w k p u ms l (enc (2^w) (2 * 2^k) f) =
      calculate (2^w) k p u l (enc (2^w) (2 * 2^k) f) := by
  induction l generalizing f M with
  | nil => rfl
  | cons a l ih =>
    have hm := (Nat.le_mul_of_pos_left M (pow_pos hd _)).trans_lt fit
    have h (i : ℕ) (hi : i < 2 * 2^k) := (hf i hi).trans_lt hm
    have hb : 0 < 2^w := by positivity
    rw [calcFast, calculate, step_eq ok _ _ _ _ (enc_lt _ _ hb f h), step_enc _ _ _ _ hb a f h]
    exact ih ((p+u)*M) _ (action_bound p u _ M a f hf)
      (by simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using fit)

end DeletionCapacity.Upper.Shuffle
