import DeletionCapacity.Structural.SubsequenceMoments
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Defs

/-! # Uniform-phase periods under thinning

The phase comparison follows by deleting at most one period. A minimum
principle for the one-site recursion propagates it through any common
prefix, without a loss depending on the prefix length.
-/

namespace DeletionCapacity.Structural.Periodic

open Finset
open scoped Fin.CommRing

set_option autoImplicit false
noncomputable section

variable {p : ℕ} [NeZero p] (x : Fin p → Bool)

def read (i : Fin p) (n : ℕ) : Word := List.ofFn fun j : Fin n => x (i + (j.val : Fin p))

@[simp] theorem length_read (i : Fin p) (n : ℕ) : (read x i n).length = n :=
  List.length_ofFn

theorem read_cons (i : Fin p) (n : ℕ) :
    read x i (n+1) = x i :: read x (i+1) n := by
  rw [read, List.ofFn_succ, read]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 2
  funext j
  rw [add_comm (j.val : Fin p) 1, ← add_assoc]

theorem read_snoc (i : Fin p) (n : ℕ) :
    read x i (n+1) = read x i n ++ [x (i + (n : Fin p))] := by
  rw [read, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem read_zero : read x 0 p = List.ofFn x := by
  unfold read
  congr 1
  funext i
  rw [zero_add, Fin.cast_val_eq_self]

def sees (i : Fin p) (w : Word) : ℝ := if read x i w.length = w then 1 else 0

private theorem sees_cons (i : Fin p) (w : Word) :
    sees x i (false :: w) + sees x i (true :: w) = sees x (i+1) w := by
  cases h : x i <;> simp [sees, read_cons, h]

private theorem sees_snoc (i : Fin p) (w : Word) :
    sees x i (w ++ [false]) + sees x i (w ++ [true]) = sees x i w := by
  have e (b : Bool) : read x i (w.length+1) = w ++ [b] ↔
      read x i w.length = w ∧ x (i + (w.length : Fin p)) = b := by
    rw [read_snoc]
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (length_read ..)
      exact ⟨h₁, (List.cons.inj h₂).1⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
  cases h : x (i + (w.length : Fin p)) <;> simp [sees, e, h]

def orbit : StationaryLaw where
  mass w := (∑ i, sees x i w) / (p:ℝ)
  nonneg w := div_nonneg (sum_nonneg fun _ _ => by unfold sees; split <;> norm_num)
    (Nat.cast_nonneg _)
  empty := by simp [sees, read, (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ) ≠ 0)]
  left w := by
    rw [← add_div, ← sum_add_distrib]
    simp only [sees_cons]
    exact congrArg (· / (p:ℝ)) (Equiv.sum_comp (Equiv.addRight (1 : Fin p)) (fun i => sees x i w))
  right w := by simp only [← add_div, ← sum_add_distrib, sees_snoc]

theorem orbit_pos (w : Word) : 0 < orbit x w ↔ ∃ i, read x i w.length = w := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  constructor
  · intro h
    by_contra! hn
    simp [orbit, sees, hn] at h
  · rintro ⟨i, hi⟩
    apply div_pos _ hp
    apply sum_pos' (fun _ _ => by unfold sees; split <;> norm_num)
    exact ⟨i, mem_univ _, by simp [sees, hi]⟩

theorem orbit_eq_iff (y : Fin p → Bool) :
    orbit x = orbit y ↔ ∃ i : Fin p, ∀ j, x j = y (i+j) := by
  constructor
  · intro h
    have hx : 0 < orbit x (List.ofFn x) :=
      (orbit_pos ..).mpr ⟨0, by rw [List.length_ofFn, read_zero]⟩
    rw [h, orbit_pos] at hx
    obtain ⟨i, hi⟩ := hx
    rw [List.length_ofFn, read] at hi
    refine ⟨i, fun j => ?_⟩
    have e := congrFun (List.ofFn_injective hi) j
    rwa [Fin.cast_val_eq_self, eq_comm] at e
  · rintro ⟨i, hi⟩
    have he (j) (n) : read x j n = read y (i+j) n := by simp [read, hi, add_assoc]
    ext w
    simp only [orbit, sees, he]
    exact congrArg (· / (p:ℝ)) (Equiv.sum_comp (Equiv.addLeft i) (fun j => sees y j w))

theorem survivor_eq_iff (q : DeletionRate) (y : Fin p → Bool) :
    q.survivor (orbit x) = q.survivor (orbit y) ↔
      ∃ i : Fin p, ∀ j, x j = y (i+j) :=
  q.survivor_injective.eq_iff.trans (orbit_eq_iff x y)

theorem distinguish (q : DeletionRate) (y : Fin p → Bool)
    (h : ¬ ∃ i : Fin p, ∀ j, x j = y (i+j)) :
    ∃ w : Word, q.survivor (orbit x) w ≠ q.survivor (orbit y) w := by
  by_contra! he
  exact h ((survivor_eq_iff x q y).mp (StationaryLaw.ext (funext he)))

theorem mean_orbit (n : ℕ) (f : Word → ℝ) :
    (orbit x).mean n f = (∑ i, f (read x i n)) / (p:ℝ) := by
  rw [StationaryLaw.mean_apply]
  simp only [orbit, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (read x i n) (mem_words.mpr (length_read ..))]
  · simp [sees, mul_comm]
  · intro w hw hn
    simp [sees, mem_words.mp hw, Ne.symm hn]

variable (q : DeletionRate)

/-- Prefix probability after a cut at a specified phase, with no randomization
of that phase. The sum is over the site of the last required keep. -/
def phase (i : Fin p) (w : Word) : ℝ := ∑' n, q.selector w (read x i n)

theorem hasSum_phase (i : Fin p) (w : Word) :
    HasSum (fun n => q.selector w (read x i n)) (phase x q i w) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun _ => q.selector_nonneg ..) ?_
    (q.hasSum_stopTime w.length).summable
  intro n
  simpa only [length_read] using q.selector_le_stopTime w (read x i n)

theorem phase_nonneg (i : Fin p) (w : Word) : 0 ≤ phase x q i w :=
  (hasSum_phase x q i w).nonneg fun _ => q.selector_nonneg ..

@[simp] theorem phase_nil (i : Fin p) : phase x q i [] = 1 := by
  apply (hasSum_phase x q i []).unique
  refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun fun n => ?_
  cases n with
  | zero => simp [read]
  | succ n => simp [read_cons]

theorem phase_cons (i : Fin p) (a : Bool) (w : Word) :
    phase x q i (a :: w) = q.d * phase x q (i+1) (a :: w) +
      if a = x i then q.s * phase x q (i+1) w else 0 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_phase x q i (a :: w))
  simp only [sum_range_one, show read x i 0 = [] by simp [read], q.selector_cons_nil,
    sub_zero] at h
  apply h.unique
  have hd := (hasSum_phase x q (i+1) (a :: w)).mul_left q.d
  split
  · rename_i he
    refine (hd.add ((hasSum_phase x q (i+1) w).mul_left q.s)).congr_fun fun n => ?_
    rw [read_cons, q.selector_cons, ite_eq_left he]
  · rename_i he
    rw [add_zero]
    refine hd.congr_fun fun n => ?_
    rw [read_cons, q.selector_cons, ite_eq_right he, add_zero]

theorem sum_phase (w : Word) :
    ∑ i, phase x q i w = (p:ℝ) * q.survivor (orbit x) w := by
  have h := hasSum_sum (s := univ) (f := fun i n => q.selector w (read x i n))
    (a := fun i => phase x q i w) (fun i _ => hasSum_phase x q i w)
  have he : q.survivor (orbit x) w = (∑ i, phase x q i w) / (p:ℝ) :=
    (q.hasSum_selector (orbit x) w).unique
      ((h.div_const _).congr_fun fun n => mean_orbit x n _)
  rw [he, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]

theorem phase_compare (i j : Fin p) (w : Word) :
    q.d ^ p * phase x q j w ≤ phase x q i w := by
  have step (k : Fin p) : q.d * phase x q (k+1) w ≤ phase x q k w := by
    cases w with
    | nil => simpa using q.lt_one.le
    | cons a w =>
      rw [phase_cons x q k]
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg q.s_pos.le (phase_nonneg ..)
      · exact le_rfl
  have iter (n : ℕ) (k : Fin p) :
      q.d ^ n * phase x q (k + (n : Fin p)) w ≤ phase x q k w := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm (n : Fin p) 1, ← add_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (k+1)) q.pos.le).trans (step k)
  have h := iter (j-i).val i
  rw [Fin.cast_val_eq_self, add_comm, sub_add_cancel] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q.pos.le q.lt_one.le
    (j-i).isLt.le) (phase_nonneg ..)).trans h

theorem phase_lower (i : Fin p) (w : Word) :
    q.d ^ p * q.survivor (orbit x) w ≤ phase x q i w := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos p) : 0 < (p:ℝ))
  rw [mul_left_comm, ← sum_phase, mul_sum]
  simpa using sum_le_sum (s := univ) (fun j _ => phase_compare x q i j w)

theorem phase_upper (i : Fin p) (w : Word) :
    q.d ^ p * phase x q i w ≤ q.survivor (orbit x) w := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos p) : 0 < (p:ℝ))
  rw [← sum_phase]
  simpa using sum_le_sum (s := univ) (fun j _ => phase_compare x q j i w)

private theorem propagate (a b : ℝ) (u v : Word)
    (h : ∀ i, a * phase x q i u ≤ b * phase x q i v) (t : Word) (i : Fin p) :
    a * phase x q i (t ++ u) ≤ b * phase x q i (t ++ v) := by
  induction t generalizing i with
  | nil => exact h i
  | cons c t ih =>
    let g (j : Fin p) := b * phase x q j (c :: (t ++ v)) - a * phase x q j (c :: (t ++ u))
    have step (j : Fin p) : q.d * g (j+1) ≤ g j := by
      unfold g
      rw [phase_cons x q j c (t ++ v), phase_cons x q j c (t ++ u)]
      split
      · linarith only [mul_le_mul_of_nonneg_left (ih (j+1)) q.s_pos.le]
      · exact le_of_eq (by ring)
    obtain ⟨j, _, hj⟩ := univ.exists_min_image g univ_nonempty
    have hm := (mul_le_mul_of_nonneg_left (hj (j+1) (mem_univ _)) q.pos.le).trans (step j)
    have hn : 0 ≤ g j := nonneg_of_mul_nonneg_right
      (show 0 ≤ q.s * g j by unfold DeletionRate.s; linarith only [hm]) q.s_pos
    exact sub_nonneg.mp (hn.trans (hj i (mem_univ i)))

theorem prefix_comparison (a b : ℝ) (u v : Word)
    (h : ∀ i, a * phase x q i u ≤ b * phase x q i v) (t : Word) :
    a * q.survivor (orbit x) (t ++ u) ≤ b * q.survivor (orbit x) (t ++ v) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos p) : 0 < (p:ℝ))
  rw [mul_left_comm _ a, mul_left_comm _ b, ← sum_phase, ← sum_phase, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => propagate x q a b u v h t i

theorem quasi_bernoulli (u v : Word) :
    let F := q.survivor (orbit x)
    q.d ^ p * (F u * F v) ≤ F (u ++ v) ∧ q.d ^ p * F (u ++ v) ≤ F u * F v := by
  let F := q.survivor (orbit x)
  constructor
  · have h := prefix_comparison x q (q.d^p * F v) 1 [] v
      (fun i => by simpa using phase_lower x q i v) u
    simpa only [List.append_nil, one_mul, F, mul_comm, mul_left_comm, mul_assoc] using h
  · have h := prefix_comparison x q (q.d^p) (F v) v []
      (fun i => by simpa using phase_upper x q i v) u
    simpa only [List.append_nil, mul_one, F, mul_comm] using h

theorem phase_floor (hx : Function.Surjective x) (i : Fin p) (w : Word) :
    (q.d ^ p * q.s) ^ w.length ≤ phase x q i w := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j, hj⟩ := hx a
    refine le_trans ?_ (phase_compare x q i j (a :: w))
    rw [List.length_cons, pow_succ', mul_assoc, phase_cons x q j, ite_eq_left hj.symm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg q.pos.le _)
    exact (mul_le_mul_of_nonneg_left (ih (j+1)) q.s_pos.le).trans
      (le_add_of_nonneg_left (mul_nonneg q.pos.le (phase_nonneg ..)))

theorem survivor_floor (hx : Function.Surjective x) (w : Word) :
    (q.d ^ p * q.s) ^ w.length ≤ q.survivor (orbit x) w := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos p) : 0 < (p:ℝ))
  rw [← sum_phase]
  simpa using sum_le_sum (s := univ) fun i _ => phase_floor x q hx i w

theorem take_read (i : Fin p) {m n : ℕ} (h : m ≤ n) :
    (read x i n).take m = read x i m := by
  induction m generalizing i n with
  | zero => simp [read]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => rw [read_cons, List.take_succ_cons, read_cons x i, ih _ (Nat.le_of_succ_le_succ h)]

theorem finite_prefix (i : Fin p) (n : ℕ) (w : Word) :
    q.d ^ p * q.tracePrefix w (read x i n) ≤ q.survivor (orbit x) w := by
  refine le_trans ?_ (phase_upper x q i w)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q.pos.le _)
  rw [DeletionRate.tracePrefix, length_read]
  refine le_trans ?_ ((hasSum_phase x q i w).summable.sum_le_tsum (range (n+1))
    (fun _ _ => q.selector_nonneg ..))
  exact le_of_eq (sum_congr rfl fun k hk => by rw [take_read x i (Nat.le_of_lt_succ (mem_range.mp hk))])

end
end DeletionCapacity.Structural.Periodic
