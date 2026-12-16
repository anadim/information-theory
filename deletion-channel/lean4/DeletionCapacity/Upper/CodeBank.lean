import BdcUpper.FastTrace

/-! A lower enclosure for exp by integer repeated squaring. For each cost pair
we construct a positive rational binary code, rather than trusting a log table. -/

namespace DeletionCapacity.Upper
open BdcUpper

def lane (w x i : ℕ) : ℕ := (x >>> (w*i)) % (2^w)

theorem lane_lt (w x i : ℕ) : lane w x i < 2^w := Nat.mod_lt _ (by positivity)

namespace CodeBank

def square (u : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => square u j (x*x/u)

theorem square_le {u x : ℕ} (hu : 0 < u) (j : ℕ) (t : ℝ)
    (h : (x : ℝ) ≤ u * Real.exp t) :
    (square u j x : ℝ) ≤ u * Real.exp ((2:ℝ)^j*t) := by
  induction j generalizing x t with
  | zero => simpa [square]
  | succ j ih =>
    have p : (0:ℝ) < u := by exact_mod_cast hu
    have h' : ((x*x/u : ℕ) : ℝ) * u ≤ (x:ℝ)*x := by
      exact_mod_cast Nat.div_mul_le_self (x*x) u
    have he : ((x*x/u : ℕ) : ℝ) ≤ u * Real.exp (t+t) := by
      rw [Real.exp_add]
      apply (mul_le_mul_iff_left₀ p).mp
      calc
        _ ≤ _ := h'
        _ ≤ _ := mul_self_le_mul_self (Nat.cast_nonneg _) h
        _ = _ := by ring
    rw [square, pow_succ, mul_assoc, two_mul]
    exact ih _ he

def unit : ℕ := 2^96

def lower (s cost : ℕ) : ℕ :=
  square unit 48 (unit + (unit*cost)/(s*2^48))

theorem lower_le (s cost : ℕ) (hs : 0 < s) :
    (lower s cost : ℝ) ≤ unit * Real.exp ((cost : ℝ) / s) := by
  have p : (0:ℝ) < s := by exact_mod_cast hs
  have r : (0:ℝ) < unit := by unfold unit; positivity
  let t := (cost : ℝ) / (s*2^48)
  have h : ((unit*cost/(s*2^48) : ℕ) : ℝ) ≤ unit*t := by
    rw [show (unit : ℝ)*t = unit*cost/(s*2^48 : ℝ) by unfold t; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (unit*cost) (s*2^48)
  have b : ((unit + unit*cost/(s*2^48) : ℕ) : ℝ) ≤ unit * Real.exp t := by
    rw [Nat.cast_add]
    linarith only [h, mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) r.le]
  have H := square_le (show 0 < unit by decide) 48 t b
  rw [show (2:ℝ)^48*t = cost/s by unfold t; field_simp] at H
  exact H

def passes (s a b : ℕ) : Prop :=
  let x := lower s a
  let y := lower s b
  unit ≤ x ∧ unit ≤ y ∧ unit * (x+y) ≤ x*y

instance (s a b : ℕ) : Decidable (passes s a b) := by unfold passes; infer_instance

def tick (s cost : ℕ) (hs : 0 < s) (ok : unit ≤ lower s cost) : LogTick s where
  prob := (unit : ℚ) / lower s cost
  lo := -(cost : ℤ)
  hi := 0
  pos := by
    have : 0 < unit := by decide
    have := this.trans_le ok
    positivity
  lower := by
    have p : (0:ℝ) < s := by exact_mod_cast hs
    have r : (0:ℝ) < unit := by unfold unit; positivity
    have l : (0:ℝ) < lower s cost := r.trans_le (by exact_mod_cast ok)
    have e := Real.log_le_log l (lower_le s cost hs)
    rw [Real.log_mul r.ne' (Real.exp_pos _).ne', Real.log_exp] at e
    push_cast
    rw [Real.log_div r.ne' l.ne']
    have m := mul_le_mul_of_nonneg_left e p.le
    rw [mul_add, mul_div_cancel₀ _ p.ne'] at m
    linarith
  upper := by
    have r : (0:ℝ) < unit := by unfold unit; positivity
    have l : (unit : ℝ) ≤ lower s cost := by exact_mod_cast ok
    push_cast
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos (div_nonneg r.le (r.le.trans l)) ((div_le_one (r.trans_le l)).mpr l))

def pair (s a b : ℕ) (hs : 0 < s) (h : passes s a b) : TickPair s where
  zero := tick s a hs h.1
  one := tick s b hs h.2.1
  kraft := by
    have pu : 0 < unit := by decide
    have p : (0:ℚ) < lower s a := by exact_mod_cast pu.trans_le h.1
    have q : (0:ℚ) < lower s b := by exact_mod_cast pu.trans_le h.2.1
    change (unit : ℚ) / lower s a + (unit : ℚ) / lower s b ≤ 1
    rw [div_add_div _ _ p.ne' q.ne', div_le_one (mul_pos p q)]
    have hh := h.2.2
    rw [Nat.add_comm, Nat.mul_add, Nat.mul_comm unit (lower s a)] at hh
    exact_mod_cast hh

end CodeBank

structure Bank where
  bits : ℕ
  tbl0 : ℕ
  tbl1 : ℕ

namespace Bank
variable (B : Bank)

def cost (b : Bool) (i : ℕ) : ℕ :=
  lane 40 (if b then B.tbl1 else B.tbl0) (i % (2^B.bits))

def test (s i : ℕ) : Bool :=
  decide (CodeBank.passes s (lane 40 B.tbl0 i) (lane 40 B.tbl1 i))

def code {s : ℕ} (hs : 0 < s) (ok : allBelow (B.test s) (2^B.bits) = true) (i : ℕ) :
    TickPair s :=
  CodeBank.pair s (B.cost false i) (B.cost true i) hs
    (of_decide_eq_true (allBelow_sound _ ok (Nat.mod_lt i (by positivity))))

end Bank
end DeletionCapacity.Upper
