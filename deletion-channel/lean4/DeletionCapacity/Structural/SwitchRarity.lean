import DeletionCapacity.Structural.GapCharge
import DeletionCapacity.Structural.ThresholdCoding

/-! # Exponential switch tails for every stationary optimizer -/

namespace DeletionCapacity.Structural

open BDCFormal Finset Real Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : ℝ} {q : DeletionRate} {μ : StationaryLaw}

namespace Information

theorem flag_debit (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    (flagBits p/p + fee (n*(1-p)/p)) * log 2 ≤ 1 + log (1+n) - 2 * log p := by
  have h : binEntropy p / p ≤ 1 - log p := by
    rw [div_le_iff₀ hp, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show negMulLog p = -p * log p from rfl]
    linarith [negMulLog_le_one_sub_self (sub_nonneg.mpr hp')]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hx : 0 < 1 + n*(1-p)/p := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg hn (sub_nonneg.mpr hp')) hp.le)
  have he : 1 + n*(1-p)/p ≤ (1+n)/p := by
    rw [le_div_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith
  have hu := log_le_log hx he
  rw [log_div (by positivity) hp.ne'] at hu
  rw [add_mul, flagBits, fee, div_right_comm, div_mul_cancel₀ _ log_two.ne',
    div_mul_cancel₀ _ log_two.ne']
  linarith

/-- The standard two-log rarity bill, in nats. -/
theorem rare_nats (hμ : Optimal q μ) (V : Law (BitWord n)) (hp : 0 < p) (hp' : p ≤ 1)
    (h : ∀ x, p * V.mass x ≤ (μ.block n).mass x) :
    n * (C q * log 2) ≤ I q V * log 2 + 1 + log (1+n) - 2 * log p := by
  have h₁ := rare_conditioning q μ V hp hp' h
  rw [show μ.infoRate q = C q from hμ, sub_self, mul_zero, zero_div, sub_zero] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ log_two.le, flag_debit n hp hp']

def eventMass {α : Type} [Fintype α] (P : Law α) (E : α → Prop) [DecidablePred E] :=
  ∑ x, if E x then P.mass x else 0

theorem eventMass_nonneg {α : Type} [Fintype α] (P : Law α) (E : α → Prop)
    [DecidablePred E] : 0 ≤ eventMass P E :=
  sum_nonneg fun x _ => by split; exact P.nonneg _; exact le_rfl

theorem eventMass_le {α : Type} [Fintype α] (P : Law α) (E : α → Prop)
    [DecidablePred E] : eventMass P E ≤ 1 := by
  rw [← P.total]
  exact sum_le_sum fun x _ => by split; exact le_rfl; exact P.nonneg _

theorem condition {α : Type} [Fintype α] (P : Law α) (E : α → Prop)
    [DecidablePred E] (hp : 0 < eventMass P E) :
    ∃ V : Law α, (∀ x, eventMass P E * V.mass x ≤ P.mass x) ∧
      ∀ x, V.mass x ≠ 0 → E x := by
  let V : Law α := {
    mass := fun x => (eventMass P E)⁻¹ * (if E x then P.mass x else 0)
    nonneg := fun x => mul_nonneg (inv_pos.mpr hp).le (by split; exact P.nonneg _; exact le_rfl)
    total := by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne' }
  refine ⟨V, fun x => ?_, fun x hx => ?_⟩
  · simp only [V, mul_inv_cancel_left₀ hp.ne']
    split; exact le_rfl; exact P.nonneg _
  · by_contra h; exact hx (by simp [V, h])

end Information

open Information

def switchesFrom : Bool → Word → ℕ
  | _, [] => 0
  | a, b :: x => (if a = b then 0 else 1) + switchesFrom b x

def switches : Word → ℕ
  | [] => 0
  | a :: x => switchesFrom a x

theorem switches_bounds (a : Bool) (x : Word) :
    switches x ≤ switchesFrom a x ∧ switchesFrom a x ≤ switches x + 1 := by
  cases x with
  | nil => simp [switches, switchesFrom]
  | cons b x =>
    simp only [switches, switchesFrom]
    split <;> omega

namespace Switch

private theorem partition (r : ℝ) (a : Bool) (n : ℕ) :
    ∑ x ∈ words n, r ^ switchesFrom a x = (1+r)^n := by
  induction n generalizing a with
  | zero => simp [words, switchesFrom]
  | succ n ih =>
    rw [sum_words_succ]
    cases a <;> simp [switchesFrom, pow_add, sum_add_distrib, ← mul_sum, ih, pow_succ] <;> ring

def low (η : ℝ) (n : ℕ) (x : BitWord n) := (switches (List.ofFn x) : ℝ) < η*n

instance (η : ℝ) (n : ℕ) : DecidablePred (low η n) := fun _ => Real.decidableLT _ _

def lowMass (μ : StationaryLaw) (η : ℝ) (n : ℕ) := eventMass (μ.block n) (low η n)

private theorem low_cost {η r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (q : DeletionRate) (V : Law (BitWord n)) (h : ∀ x, V.mass x ≠ 0 → low η n x) :
    I q V * log 2 ≤ n * log (1+r) - (η*n+1)*log r := by
  let R : Law (BitWord n) := {
    mass := fun x => (r ^ switchesFrom false (List.ofFn x)) * ((1+r)^n)⁻¹
    nonneg := fun _ => by positivity
    total := by
      rw [← sum_mul, sum_words_fn n (fun w => r ^ switchesFrom false w), partition,
        mul_inv_cancel₀ (by positivity)] }
  rw [I, deletionInformation, div_mul_cancel₀ _ log_two.ne']
  refine (mi_le_entropy V _).trans ((V.entropy_le_crossEntropy R (fun x => by
    simp only [R]; positivity)).trans ?_)
  rw [Law.crossEntropy]
  have hm (x) : V.mass x * ((η*n+1)*log r - n * log (1+r)) ≤ V.mass x * log (R.mass x) := by
    by_cases hx : V.mass x = 0
    · simp [hx]
    have hb : (switches (List.ofFn x) : ℝ) < η*n := h x hx
    have he : (switchesFrom false (List.ofFn x) : ℝ) ≤ η*n + 1 :=
      (Nat.cast_le.mpr (switches_bounds false _).2).trans (by push_cast; linarith)
    apply mul_le_mul_of_nonneg_left _ (V.nonneg x)
    simp only [R, log_mul (by positivity : r ^ switchesFrom false (List.ofFn x) ≠ 0)
      (by positivity : ((1+r)^n)⁻¹ ≠ 0), log_inv, log_pow]
    linarith [mul_le_mul_of_nonpos_right he (log_neg hr hr').le]
  have ht := sum_le_sum (s := univ) (fun x _ => hm x)
  rw [← sum_mul, V.total, one_mul] at ht
  linarith

private theorem end_bill {H : ℝ} (hH : 0 < H) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 + log (1+n) - log r ≤ n*H/4 := by
  have h := potentialEnvelope_limit 0 ((1 - log r)/2)
  rw [zero_div] at h
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < H/4/log 2))] with n hn e
  rw [potentialEnvelope, div_lt_iff₀ (Nat.cast_pos.mpr hn), div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right log_two, add_comm (n:ℝ) 1] at e
  linarith

end Switch

open Switch

theorem Optimal.low_switch_rare (hμ : Optimal q μ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      lowMass μ η n ≤ exp (-(C q * log 2 / 4) * n) := by
  let H := C q * log 2
  have hH : 0 < H := mul_pos (infoRate_pos q.d q.pos.le q.lt_one) log_two
  let r := min (1/2) (H/8)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hlog := log_neg hr hr'
  let η := (H/8) / -log r
  have hη : 0 < η := div_pos (by positivity) (neg_pos.mpr hlog)
  have hη' : η * log r = -(H/8) := by
    unfold η; field_simp [hlog.ne]
  have hu : log (1+r) ≤ H/8 := (log_le_sub_one_of_pos (by positivity)).trans
    (by linarith [show r ≤ H/8 from min_le_right ..])
  refine ⟨η, hη, ?_⟩
  filter_upwards [end_bill hH r] with n hn
  let p := lowMass μ η n
  by_cases hp : 0 < p
  · obtain ⟨V, hv, he⟩ := condition (μ.block n) (low η n) hp
    have h₁ : n * H ≤ I q V * log 2 + 1 + log (1+n) - 2 * log p :=
      rare_nats hμ V hp (eventMass_le _ _) hv
    have h₂ := low_cost hr hr' q V he
    change p ≤ exp (-(H/4)*n)
    rw [← log_le_log_iff hp (exp_pos _), log_exp]
    linarith only [h₁, h₂, hn, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),
      congrArg (· * (n:ℝ)) hη']
  exact (le_of_not_gt hp).trans (exp_pos _).le

end
end DeletionCapacity.Structural
