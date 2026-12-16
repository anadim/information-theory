import DeletionCapacity.Structural.RenewalBackground

/-! # Rare blocks by the decreasing maximum of the future prefix score -/

namespace DeletionCapacity.Structural

open Finset Information Real Trace Renewal

noncomputable section
set_option autoImplicit false

namespace Calibration

variable {q : DeletionRate} {μ : StationaryLaw} {K U p : ℝ}

def future (q : DeletionRate) (μ : StationaryLaw) (x : Word) (N i : ℕ) :=
  (range (N-i+1)).sup' (by simp) fun j => excess q μ (x.take (i+j))

theorem future_ge (x : Word) {i j N : ℕ} (h : i ≤ j) (h' : j ≤ N) :
    excess q μ (x.take j) ≤ future q μ x N i := by
  simpa only [future, Nat.add_sub_of_le h] using le_sup' (s := range (N-i+1))
    (fun k => excess q μ (x.take (i+k))) (b := j-i) (mem_range.mpr (by omega))

theorem future_anti (x : Word) {i j N : ℕ} (h : i ≤ j) (h' : j ≤ N) :
    future q μ x N j ≤ future q μ x N i := by
  apply sup'_le
  intro k hk
  have := mem_range.mp hk
  exact future_ge _ (by omega) (by omega)

def tollAt (T : Toll q μ K) (N i : ℕ) (x : Word) :=
  T.T (x.take i) ((x.drop i).take N)

theorem advance (T : Toll q μ K) (hp : 0 < p) (hp' : p ≤ 1)
    (x : Word) {N j : ℕ} (hj : j ≤ N) (i : ℕ) :
    excess q μ (x.take (i+j)) - excess q μ (x.take i) ≤
      excess q μ ((x.drop i).take j) + K*(1-log p) + p*tollAt T N i x := by
  have he := T.step hp hp' (x.take i) (((x.drop i).take N).take j)
    (((x.drop i).take N).drop j)
  rwa [List.take_append_drop, List.take_take, min_eq_left hj, ← List.take_add] at he

def refund (q : DeletionRate) (μ : StationaryLaw) (A : ℝ) (x : Word) :=
  max 0 (-excess q μ x - A)

/-- An unusually low block forces a drop of the future maximum, up to
two local tolls. All overlapping starts can be charged simultaneously. -/
theorem drop_bound (T : Toll q μ K) (hu : ∀ x, excess q μ x ≤ U)
    (hp : 0 < p) (hp' : p ≤ 1) (x : Word) {i n N : ℕ} (hi : i+n ≤ N) :
    refund q μ (U+2*K*(1-log p)) ((x.drop i).take n) ≤
      future q μ x N i - future q μ x N (i+n) +
      p * (tollAt T N i x + tollAt T N (i+n) x) := by
  apply max_le
  · exact add_nonneg (sub_nonneg.mpr (future_anti x (by omega) hi))
      (mul_nonneg hp.le (add_nonneg (T.nn ..) (T.nn ..)))
  have h : future q μ x N (i+n) ≤
      excess q μ (x.take (i+n)) + U + K*(1-log p) + p*tollAt T N (i+n) x := by
    apply sup'_le
    intro j hj
    have := mem_range.mp hj
    linarith only [advance T hp hp' x (N := N) (j := j) (by omega) (i+n),
      hu ((x.drop (i+n)).take j)]
  linarith only [h, future_ge (q := q) (μ := μ) x (le_refl i) (show i ≤ N by omega),
    advance T hp hp' x (N := N) (j := n) (by omega) i]

theorem sum_shift (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ range m, (f i - f (i+n)) = ∑ j ∈ range n, (f j - f (m+j)) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  have h := sum_range_add f m n
  rw [Nat.add_comm m n, sum_range_add] at h
  simp_rw [Nat.add_comm _ n] at *
  linarith only [h]

theorem window_avg (μ : StationaryLaw) (f : Word → ℝ) {N n i : ℕ} (h : i+n ≤ N) :
    μ.mean N (fun x => f ((x.drop i).take n)) = μ.mean n f := by
  simp_rw [List.take_drop]
  rw [mean_take μ h (fun x => f (x.drop i)), mean_drop]

theorem total_toll (T : Toll q μ K) (N : ℕ) :
    μ.mean (N+N) (fun x => ∑ i ∈ range N, tollAt T N i x) ≤ N*K := by
  rw [avg_sum _ _ _ (tollAt T N)]
  refine le_trans ?_ (T.mean N N)
  apply sum_le_sum
  intro i hi
  have he : i+N ≤ N+N := Nat.add_le_add_right (mem_range.mp hi).le _
  rw [← boundary_eq, ← mean_take μ he (fun x => T.T (x.take i) (x.drop i))]
  simp only [List.take_take, min_eq_left (Nat.le_add_right i N), List.drop_take,
    Nat.add_sub_cancel_left]
  exact le_rfl

theorem refund_bound (hμ : Optimal q μ) (T : Toll q μ K)
    (hu : ∀ x, excess q μ x ≤ U) (hp : 0 < p) (hp' : p ≤ 1) (n : ℕ) :
    μ.mean n (refund q μ (U+2*K*(1-log p))) ≤ 2*p*K := by
  let F := refund q μ (U+2*K*(1-log p))
  apply sub_nonpos.mp
  apply sublinear (b := 0) (c := n*(U+2*K)+2*p*n*K)
  intro m _
  let N := m+n
  have h (x : Word) :
      ∑ i ∈ range m, F ((x.drop i).take n) ≤
        n*(U-excess q μ (x.take N)) + (2*p)*∑ i ∈ range N, tollAt T N i x := by
    let d := fun i => tollAt T N i x
    have hn (i) : 0 ≤ d i := T.nn ..
    have e₁ : ∑ i ∈ range m, d i ≤ ∑ i ∈ range N, d i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right m n)) (fun _ _ _ => hn _)
    have e₂ : ∑ i ∈ range m, d (i+n) ≤ ∑ i ∈ range N, d i := by
      unfold N
      rw [Nat.add_comm m n, sum_range_add]
      simp_rw [Nat.add_comm _ n]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hn _)
    have e₃ : ∑ j ∈ range n, (future q μ x N j - future q μ x N (m+j)) ≤
        n*(U-excess q μ (x.take N)) := by
      rw [show (n:ℝ) * _ = ∑ _j ∈ range n, (U-excess q μ (x.take N)) by
        rw [sum_const, card_range, nsmul_eq_mul]]
      exact sum_le_sum fun j hj => sub_le_sub (sup'_le _ _ fun _ _ => hu _)
        (future_ge _ (Nat.add_le_add_left (mem_range.mp hj).le m) le_rfl)
    have he := sum_le_sum (s := range m) fun i hi =>
      drop_bound T hu hp hp' x (n := n) (i := i) (N := N)
        (Nat.add_le_add_right (mem_range.mp hi).le n)
    rw [sum_add_distrib, sum_shift, ← mul_sum, sum_add_distrib] at he
    exact he.trans (add_le_add e₃ ((mul_le_mul_of_nonneg_left (add_le_add e₁ e₂)
      hp.le).trans_eq (by unfold d; ring)))
  have hu' := avg_mono μ (N+N) fun x _ => h x
  have hw (i : ℕ) (hi : i ∈ range m) :
      μ.mean (N+N) (fun x => F ((x.drop i).take n)) = μ.mean n F :=
    window_avg μ F (by have := mem_range.mp hi; unfold N; omega)
  rw [avg_sum μ _ _ (fun i x => F ((x.drop i).take n)), sum_congr rfl hw, sum_const, card_range,
    nsmul_eq_mul, avg_add, avg_mul, avg_sub, avg_const,
    mean_take μ (Nat.le_add_right N N), avg_mul] at hu'
  have hl := mul_le_mul_of_nonneg_left (mean_lower hμ T N) (Nat.cast_nonneg (α := ℝ) n)
  have ht := mul_le_mul_of_nonneg_left (total_toll T N) (by positivity : 0 ≤ 2*p)
  rw [show (N:ℝ) = m+n by simp [N]] at ht
  change (m:ℝ) * (μ.mean n F - _) ≤ _
  linarith only [hu', hl, ht]

theorem event_bound (hμ : Optimal q μ) (T : Toll q μ K)
    (hu : ∀ x, excess q μ x ≤ U) {n : ℕ} (f : Word → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (he : μ.mean n f = p) (hp : 0 < p) :
    -(U+2*K*(2-log p))*p ≤ μ.mean n (fun x => f x * excess q μ x) := by
  let c := U+2*K*(1-log p)
  have h : μ.mean n (fun x => -c * f x - refund q μ c x) ≤
      μ.mean n (fun x => f x * excess q μ x) := by
    apply avg_mono
    intro x _
    have h₁ := mul_le_mul_of_nonneg_left (show -excess q μ x - c ≤ refund q μ c x
      from le_max_right ..) (hf x)
    have h₂ := mul_le_of_le_one_left (show 0 ≤ refund q μ c x from le_max_left ..) (hf' x)
    linarith
  have hp' : p ≤ 1 := he.symm.trans_le (μ.mean_le _ fun x _ => hf' x)
  rw [avg_sub, avg_mul, he] at h
  unfold c at h
  linarith only [h, refund_bound hμ T hu hp hp' n]

theorem moment_point {A z : ℝ} (ha : 0 < A) (hz : z ≤ A) (m : ℕ)
    (hm : ⌊-z / A⌋₊ < m) :
    z^2 ≤ (2*A)^2 + (72*A)*∑ j ∈ range m, exp (j/2) * max 0 (-z - A*(1+j)) := by
  have hn (j : ℕ) : 0 ≤ exp (j/2) * max 0 (-z - A*(1+j)) :=
    mul_nonneg (exp_pos _).le (le_max_left ..)
  by_cases h : -z < 2*A
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sum_nonneg fun j _ => hn j))
    exact sq_le_sq' (by linarith) (by linarith)
  let j := ⌊-z/A⌋₊ - 2
  have he : 2 ≤ ⌊-z/A⌋₊ := Nat.le_floor ((le_div_iff₀ ha).mpr (by push_cast; linarith))
  have hj : j+2 = ⌊-z/A⌋₊ := Nat.sub_add_cancel he
  have hl := Nat.floor_le (show 0 ≤ -z/A from div_nonneg (by linarith) ha.le)
  have hu := Nat.lt_floor_add_one (-z/A)
  rw [← hj, Nat.cast_add, Nat.cast_ofNat, le_div_iff₀ ha] at hl
  rw [← hj, Nat.cast_add, Nat.cast_ofNat, div_lt_iff₀ ha] at hu
  have hs := single_le_sum (fun i _ => hn i) (mem_range.mpr (show j < m by omega))
  have hx : A ≤ max 0 (-z-A*(1+j)) := le_max_of_le_right (by linarith)
  refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hx (exp_pos ((j:ℝ)/2)).le).trans hs) (by positivity)))
  have hl' := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (j:ℝ)/2)
  have h₁ : ((j:ℝ)+3)^2 ≤ 72 * exp (j/2) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : z^2 ≤ (((j:ℝ)+3)*A)^2 := sq_le_sq' (by linarith) (by linarith)
  rw [mul_pow] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg A)).trans_eq (by ring))

theorem moment (hμ : Optimal q μ) (T : Toll q μ K) (hk : 0 < K)
    (hu : ∀ x, excess q μ x ≤ U) (hu' : 0 < U) (n : ℕ) :
    let A := U+2*K
    μ.mean n (fun x => (excess q μ x)^2) ≤
      (2*A)^2 + 72*A*(2*K*(1-exp (-(1/2)))⁻¹) := by
  intro A
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨m,hm⟩ := exists_nat_subset_range ((words n).image (fun x => ⌊-excess q μ x / A⌋₊))
  let f := fun (j : ℕ) x => exp (j/2) * refund q μ (A*(1+j)) x
  have h : μ.mean n (fun x => excess q μ x ^ 2) ≤
      μ.mean n (fun x => (2*A)^2 + 72*A*∑ j ∈ range m, f j x) :=
    avg_mono _ _ fun x hx => moment_point ha ((hu x).trans (by unfold A; linarith)) m
      (mem_range.mp (hm (mem_image_of_mem _ (mem_words.mpr hx))))
  rw [avg_add, avg_const, avg_mul, avg_sum _ _ _ f] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h₁ (j : ℕ) : μ.mean n (f j) ≤ 2*K*exp (-(1/2)*j) := by
    have hr := refund_bound hμ T hu (exp_pos (-(j:ℝ)))
      (exp_le_one_iff.mpr (by simp)) n
    rw [log_exp] at hr
    unfold f
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left ((avg_mono _ _ ?_).trans hr) (exp_pos _).le).trans_eq ?_
    · intro x _
      exact max_le_max le_rfl (sub_le_sub_left (by
        unfold A; nlinarith [mul_nonneg hu'.le (Nat.cast_nonneg (α := ℝ) j)]) _)
    rw [show -(1/2)*(j:ℝ) = j/2 + -j by ring, exp_add]; ring
  refine (sum_le_sum (s := range m) fun j _ => h₁ j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Alignment.Budget.series (by norm_num : (0:ℝ)<1/2) m)
    (by positivity)

end Calibration

theorem score_exponential_tail (q : DeletionRate) :
    ∃ U K : ℝ, 0 < U ∧ 0 < K ∧ ∀ μ, Optimal q μ → ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r →
      μ.mean n (fun x => if excess q μ x ≤ -(U+2*K*(2+r)) then 1 else 0) ≤ exp (-r) := by
  obtain ⟨U,hu,h⟩ := uniform_upper q
  obtain ⟨K,hk,ht⟩ := toll q
  refine ⟨U,K,hu,hk,fun μ hμ n r hr => ?_⟩
  obtain ⟨T⟩ := ht μ hμ
  have he := Calibration.refund_bound hμ T (h μ hμ) (exp_pos (-r))
    (exp_le_one_iff.mpr (neg_nonpos.mpr hr)) n
  rw [log_exp, sub_neg_eq_add, mul_right_comm 2 (exp (-r)) K] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
  rw [← avg_mul]
  refine le_trans (avg_mono _ _ ?_) he
  intro x _
  unfold Calibration.refund
  split
  · rw [mul_one]; exact le_max_of_le_right (by linarith)
  rw [mul_zero]; exact le_max_left ..

theorem scoreTail (q : DeletionRate) : ScoreTail q := by
  obtain ⟨U,hu,h⟩ := uniform_upper q
  obtain ⟨K,hk,ht⟩ := toll q
  let A := U+2*K
  refine ⟨max U ((2*A)^2 + 72*A*(2*K*(1-exp (-(1/2)))⁻¹)), fun μ hμ => ?_⟩
  obtain ⟨T⟩ := ht μ hμ
  refine ⟨?_, fun n => ?_⟩
  · intro x
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((h μ hμ x).trans (le_max_left ..))
  refine le_trans ?_ ((Calibration.moment hμ T hk (h μ hμ) hu n).trans (le_max_right ..))
  exact avg_mono _ _ fun x hx => by simp only [excess, hx, le_refl]

end
end DeletionCapacity.Structural
