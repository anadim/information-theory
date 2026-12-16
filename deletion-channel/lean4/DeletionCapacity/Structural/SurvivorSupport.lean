import DeletionCapacity.Structural.SwitchRarity

/-! # Every survivor cylinder at an optimizer has at least exponential mass -/

namespace DeletionCapacity.Structural

open BDCFormal Finset Real Filter Topology Information Switch

set_option autoImplicit false
noncomputable section

variable {q : DeletionRate} {μ : StationaryLaw}

namespace Switch

private def need : Bool → Word → ℕ
  | _, [] => 0
  | a, c :: y => 2*y.length + if c = a then 2 else 1

private theorem need_le (a : Bool) (w : Word) : need a w ≤ 2*w.length := by
  cases w with
  | nil => simp [need]
  | cons c y =>
    rw [need, List.length_cons]
    split <;> omega

theorem trace_nonneg (q : DeletionRate) (w x : Word) : 0 ≤ q.tracePrefix w x :=
  sum_nonneg fun _ _ => q.selector_nonneg _ _

private theorem greedy (q : DeletionRate) (x w : Word) (a : Bool)
    (h : need a w ≤ switchesFrom a x) :
    min q.d q.s ^ x.length ≤ q.tracePrefix w x := by
  have hp := lt_min q.pos q.s_pos
  have h1 : min q.d q.s ≤ 1 := (min_le_left ..).trans q.lt_one.le
  induction x generalizing a w with
  | nil =>
    cases w with
    | nil => simp
    | cons c y =>
      rw [need, switchesFrom] at h
      split at h <;> omega
  | cons b x ih =>
    cases w with
    | nil =>
      rw [q.tracePrefix_nil]
      exact pow_le_one₀ hp.le h1
    | cons c y =>
      rw [switchesFrom, need] at h
      rw [q.tracePrefix_cons, List.length_cons, pow_succ']
      by_cases e : c = b
      · subst c
        rw [ite_eq_left rfl]
        have ht : need b y ≤ switchesFrom b x := by
          have h' := need_le b y
          cases a <;> cases b <;> simp at h <;> omega
        exact (mul_le_mul (min_le_right ..) (ih _ _ ht) (pow_nonneg hp.le _) q.s_pos.le).trans
          (le_add_of_nonneg_left (mul_nonneg q.pos.le (trace_nonneg ..)))
      · rw [ite_eq_right e, add_zero]
        have ht : need b (c :: y) ≤ switchesFrom b x := by
          cases a <;> cases b <;> cases c <;> simp [need] at e h ⊢ <;> omega
        exact mul_le_mul (min_le_left ..) (ih _ _ ht) (pow_nonneg hp.le _) q.pos.le

theorem embed (q : DeletionRate) (x w : Word) (h : 2*w.length ≤ switches x) :
    min q.d q.s ^ x.length ≤ q.tracePrefix w x :=
  greedy q x w false ((need_le _ _).trans (h.trans (switches_bounds false x).1))

theorem finite_prefix_le (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (w : Word) :
    μ.mean n (q.tracePrefix w) ≤ q.survivor μ w := by
  rw [q.mean_tracePrefix]
  exact (q.hasSum_selector μ w).summable.sum_le_tsum _ (fun i _ => μ.mean_nonneg i
    (q.selector_nonneg w))

theorem survivor_lower (q : DeletionRate) (μ : StationaryLaw) {η : ℝ} {n : ℕ}
    (w : Word) (h : 2*(w.length:ℝ) ≤ η*n) :
    (1 - lowMass μ η n) * min q.d q.s ^ n ≤ q.survivor μ w := by
  refine le_trans ?_ (finite_prefix_le q μ n w)
  rw [StationaryLaw.mean_apply, ← sum_words_fn n (fun x => μ x * q.tracePrefix w x)]
  unfold lowMass eventMass
  rw [← (μ.block n).total, ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro x _
  change ((μ.block n).mass x - _) * _ ≤ (μ.block n).mass x * _
  by_cases e : low η n x
  · rw [ite_eq_left e, sub_self, zero_mul]
    exact mul_nonneg ((μ.block n).nonneg _) (trace_nonneg ..)
  rw [ite_eq_right e, sub_zero]
  have hs : 2*w.length ≤ switches (List.ofFn x) := by
    have h' : η*n ≤ (switches (List.ofFn x) : ℝ) := le_of_not_gt e
    exact_mod_cast h.trans h'
  have hx := embed q (List.ofFn x) w hs
  rw [List.length_ofFn] at hx
  exact mul_le_mul_of_nonneg_left hx ((μ.block n).nonneg _)

end Switch

theorem Optimal.survivor_floor (hμ : Optimal q μ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : Word, r ^ w.length ≤ q.survivor μ w := by
  obtain ⟨η, hη, hη'⟩ := hμ.low_switch_rare
  let c := C q * log 2 / 4
  have hc : 0 < c := div_pos (mul_pos (infoRate_pos q.d q.pos.le q.lt_one) log_two)
    (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hη'
  obtain ⟨L, hl⟩ := exists_nat_gt (max (N : ℝ) (max (2/η) (log 2/c)))
  have hL : N ≤ L := Nat.cast_le.mp ((le_max_left ..).trans hl.le)
  have h2 : 2 ≤ η*L := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact (le_max_left ..).trans ((le_max_right ..).trans hl.le)
  have he : log 2 ≤ c*L := by
    rw [mul_comm, ← div_le_iff₀ hc]
    exact (le_max_right ..).trans ((le_max_right ..).trans hl.le)
  let t := min q.d q.s
  have ht : 0 < t := lt_min q.pos q.s_pos
  have ht1 : t^L ≤ 1 := pow_le_one₀ ht.le ((min_le_left ..).trans q.lt_one.le)
  refine ⟨(1/2) * t^L, by positivity, by linarith, fun w => ?_⟩
  rcases Nat.eq_zero_or_pos w.length with hw | hw
  · rw [List.length_eq_zero_iff.mp hw, List.length_nil, pow_zero, (q.survivor μ).empty]
  let n := L*w.length
  have hn : L ≤ n := Nat.le_mul_of_pos_right L hw
  have h₁ : lowMass μ η n ≤ 1/2 := by
    apply (hN n (hL.trans hn)).trans
    rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
      exp_le_exp]
    change -c * (n:ℝ) ≤ _
    linarith only [he, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hc.le]
  have h₂ : 2*(w.length:ℝ) ≤ η*n := by
    rw [show n = L*w.length from rfl, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  rw [mul_pow, ← pow_mul]
  refine le_trans ?_ (survivor_lower q μ w h₂)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le n)
  have hs := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hw
  rw [pow_one] at hs
  linarith

theorem Optimal.survivor_log_bound (hμ : Optimal q μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : Word, 0 < q.survivor μ w ∧
      0 ≤ -log (q.survivor μ w) / log 2 ∧ -log (q.survivor μ w) / log 2 ≤ K*w.length := by
  obtain ⟨r, hr, hr', h⟩ := hμ.survivor_floor
  refine ⟨-log r / log 2, div_pos (neg_pos.mpr (log_neg hr hr')) log_two, fun w => ?_⟩
  have hp := (pow_pos hr w.length).trans_le (h w)
  have h1 : q.survivor μ w ≤ 1 := by
    rw [← (q.survivor μ).total w.length]
    exact single_le_sum (fun x _ => (q.survivor μ).nonneg x) (mem_words.mpr rfl)
  refine ⟨hp, div_nonneg (neg_nonneg.mpr (log_nonpos hp.le h1)) log_two.le, ?_⟩
  have hu := log_le_log (pow_pos hr w.length) (h w)
  rw [log_pow] at hu
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right log_two]
  linarith

end
end DeletionCapacity.Structural
