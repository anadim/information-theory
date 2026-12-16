import MimoAllSNR.GaussianTails.Regular

/-! Choosing the precision of the shifted-witness cover. Instead of selecting
a leading eigenvector, test all signed rank-one matrices. A large trace
defect at small Frobenius distance forces a cluster of small gains. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.Scale

open Penalty
open Tail (Mat frobenius_sq frobenius_outer psd_energy_bound)

variable {m n p k : ℕ} {P N : Mat m m} {c q u C T : ℝ}

def spike (a : ℝ) (v : Fin m → ℝ) := a • vecMulVec v v

private theorem trace_spike (a : ℝ) (v : Fin m → ℝ) :
    |(spike a v).trace| = ‖spike a v‖ := by
  rw [spike, trace_smul, smul_eq_mul, abs_mul, trace_vecMulVec, norm_smul,
    Real.norm_eq_abs, frobenius_outer, ← sq, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, ← sq]
  rw [abs_of_nonneg (by positivity : 0 ≤ ∑ i, v i ^ 2)]

theorem norm_diff (hP : P.PosSemidef) (hN : N.PosSemidef) :
    ‖P - N‖ ≤ (P + N).trace := by
  rw [trace_add]
  exact (norm_sub_le _ _).trans (add_le_add (psd_energy_bound (0 : Mat m m) hP).1
    (psd_energy_bound (0 : Mat m m) hN).1)

private theorem defect (hP : P.PosSemidef) (hN : N.PosSemidef) (a : ℝ) (v : Fin m → ℝ) :
    |(P - N - spike a v).trace| ≤ ‖P - N - spike a v‖ + 2 * (P + N).trace := by
  have ht : |(P - N).trace| ≤ (P + N).trace := by
    rw [trace_sub, trace_add]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hP.trace_nonneg,
      abs_of_nonneg hN.trace_nonneg])
  have hr := norm_sub_norm_le (spike a v) (P - N)
  rw [norm_sub_rev (spike a v) (P - N)] at hr
  rw [trace_sub]
  refine (abs_sub _ _).trans ?_
  rw [trace_spike]
  linarith only [hr, ht, norm_diff hP hN]

private def mask (m j : ℕ) : Mat m m :=
  diagonal (fun i => if i.val < j then 0 else 1)

def high (j : ℕ) (M : Mat m m) := mask m j * M * (mask m j)ᵀ

private theorem high_apply (j : ℕ) (M : Mat m m) (i l : Fin m) :
    high j M i l = if i.val < j ∨ l.val < j then 0 else M i l := by
  by_cases hi : i.val < j <;> by_cases hl : l.val < j <;>
    simp [high, mask, diagonal_transpose, mul_diagonal, diagonal_mul, hi, hl]

private theorem high_psd (j : ℕ) (hP : P.PosSemidef) : (high j P).PosSemidef := by
  simpa only [high, conjTranspose_eq_transpose_of_trivial] using
    hP.mul_mul_conjTranspose_same (mask m j)

private theorem norm_high (j : ℕ) (M : Mat m m) : ‖high j M‖ ≤ ‖M‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frobenius_sq, frobenius_sq]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  rw [high_apply]
  split
  · simpa using sq_nonneg (M l i)
  · exact le_rfl

private theorem high_sub (j : ℕ) (A B : Mat m m) : high j (A - B) = high j A - high j B := by
  simp only [high, Matrix.mul_sub, Matrix.sub_mul]

private theorem high_spike (j : ℕ) (a : ℝ) (v : Fin m → ℝ) :
    high j (spike a v) = spike a (fun i => if i.val < j then 0 else v i) := by
  ext i l
  by_cases hi : i.val < j <;> by_cases hl : l.val < j <;>
    simp [high_apply, spike, vecMulVec_apply, hi, hl]

private theorem trace_head (j : ℕ) (M : Mat m m) :
    |M.trace - (high j M).trace| ≤ √j * ‖M‖ := by
  let S := univ.filter fun i : Fin m => i.val < j
  have hS : S.card ≤ j := by
    rw [← card_range j]
    exact card_le_card_of_injOn Fin.val (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      Fin.val_injective.injOn
  have he : M.trace - (high j M).trace = ∑ i ∈ S, M i i := by
    simp only [S, trace, diag_apply, high_apply, or_self, ← sum_sub_distrib, sum_filter]
    exact sum_congr rfl fun i _ => by split <;> simp
  have hd : ∑ i ∈ S, M i i ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [frobenius_sq]
    exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
      (sum_le_sum fun i _ => single_le_sum (f := fun l => M l i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => M i i)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact h.trans (mul_le_mul (Nat.cast_le.mpr hS) hd (by positivity) (by positivity))

/-- The signed leading component need not be positive. Its compression
still has absolute trace equal to its Frobenius norm. -/
theorem trace_defect (hP : P.PosSemidef) (hN : N.PosSemidef) (j : ℕ)
    (a : ℝ) (v : Fin m → ℝ) :
    |(P - N - spike a v).trace| ≤
      (√j + 1) * ‖P - N - spike a v‖ + 2 * (high j (P + N)).trace := by
  let R := P - N - spike a v
  have hh : |(high j R).trace| ≤ ‖high j R‖ + 2 * (high j (P + N)).trace := by
    rw [show high j (P + N) = high j P + high j N by
      simp only [high, Matrix.mul_add, Matrix.add_mul]]
    unfold R
    rw [high_sub, high_sub, high_spike]
    exact defect (high_psd _ hP) (high_psd _ hN) _ _
  have ht := (abs_add_le (R.trace - (high j R).trace) (high j R).trace)
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith only [hh, norm_high j R, trace_head j R])

def spectrum (H : Fin n → Vec p) (i : ℕ) :=
  (Tail.normalizedChannel H).toEuclideanLin.singularValues (p - 1 - i)

theorem spectrum_eq (hn : 0 < n) (H : Fin n → Vec p) (i : ℕ) :
    gain H i = n * spectrum H i := Regular.gain_eq hn H i

private theorem energy_high (hn : 0 < n) (H : Fin n → Vec p) (hP : P.PosSemidef)
    (hb : 0 ≤ C * u)
    (hs : C * u < (channel H).toLinearMap.singularValues (p - clusterIndex n)) :
    (C * u) ^ 2 * (high (clusterIndex n) P).trace ≤
      n * ∑ i : Fin m, spectrum H i ^ 2 * P i i := by
  rw [trace, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := hP.diag_nonneg (i := i)
  simp only [diag_apply, high_apply, or_self]
  split
  · rw [mul_zero]; positivity
  next hj =>
    have h₁ := hs.le.trans ((channel H).toLinearMap.singularValues_antitone
      (show p - 1 - i.val ≤ p - clusterIndex n by omega))
    have h₂ : √n * (C * u) ≤ n * spectrum H i := by
      rw [← spectrum_eq hn]
      exact mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)
    have h₃ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hb) h₂ 2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (n : ℝ), sq (n : ℝ), mul_assoc] at h₃
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ (by positivity :
      0 < (n : ℝ))).mp h₃) hi

def clusterCost (q c : ℝ) := √(71680 / (q * c))

theorem clusterCost_pos (hq : 0 < q) (hc : 0 < c) : 0 < clusterCost q c := by
  unfold clusterCost
  positivity

theorem tail_trace (hp : 3 ≤ p) (hd : p + 3 = n) (H : Fin n → Vec p)
    (hP : P.PosSemidef) (hq : 0 < q) (hc : 0 < c) (hu : 0 < u)
    (hk : q * √p ≤ √k)
    (hs : clusterCost q c * u < (channel H).toLinearMap.singularValues (p - clusterIndex n))
    (he : ∑ i : Fin m, spectrum H i ^ 2 * P i i ≤ 4480 * u ^ 2 / (√p * √k)) :
    (high (clusterIndex n) P).trace ≤ c / 8 := by
  have hp₀ : 0 < (p : ℝ) := by positivity
  have hn : (n : ℝ) ≤ 2 * p := by exact_mod_cast (show n ≤ 2 * p by omega)
  have hs' : q * p ≤ √p * √k := by
    have hr := mul_le_mul_of_nonneg_left hk (sqrt_nonneg (p : ℝ))
    rwa [mul_left_comm (√p) q, Real.mul_self_sqrt hp₀.le] at hr
  have hC := clusterCost_pos hq hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (clusterCost q c * u) ^ 2)
  refine (energy_high (by omega) H hP (by positivity) hs).trans ?_
  refine (mul_le_mul hn (he.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hs')) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) hP.diag_nonneg)
    (by positivity)).trans_eq ?_
  rw [mul_pow, clusterCost, Real.sq_sqrt (by positivity)]
  field_simp
  ring

def floorT (n : ℕ) := (n : ℝ) ^ (-(3 / 10 : ℝ))

def mesh (n j : ℕ) := max (floorT n) (j / (n : ℝ))

def scales (n : ℕ) := (range (n + 1)).image (mesh n)

theorem card_scales (n : ℕ) : (scales n).card ≤ n + 1 :=
  card_image_le.trans (card_range _).le

private theorem floor_bounds (hn : 0 < n) :
    (n : ℝ)⁻¹ ≤ floorT n ∧ floorT n ≤ 1 ∧ (√(clusterIndex n) + 1) * floorT n ≤ 4 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₁ : 1 ≤ (n : ℝ) ^ (3 / 10 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have h₂ : (n : ℝ) ^ (3 / 10 : ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (3 : ℝ) / 10 ≤ 1)
  rw [floorT, Real.rpow_neg hn₀.le]
  refine ⟨inv_anti₀ (by positivity) h₂, inv_le_one_of_one_le₀ h₁, ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h₃ : (clusterIndex n : ℝ) < (n : ℝ) ^ (11 / 20 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₄ : (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n : ℝ) ^ (3 / 10 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have h₅ : √(clusterIndex n) ≤ 2 * (n : ℝ) ^ (3 / 10 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [h₁, h₃, h₄]⟩
  linarith only [h₅, h₁]

theorem scale_bounds (hn : 0 < n) (hT : T ∈ scales n) :
    0 < T ∧ T ≤ 1 ∧ floorT n ≤ T ∧ (n : ℝ)⁻¹ ≤ T := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  obtain ⟨ha, hb, _⟩ := floor_bounds hn
  have h := ha.trans (le_max_left _ (j / (n : ℝ)))
  exact ⟨lt_of_lt_of_le (by positivity) h, max_le hb ((div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr hj')), le_max_left _ _, h⟩

def large (q : ℝ) (p k : ℕ) := q * √p ≤ √k

def close (M : Mat m m) (T : ℝ) : Prop :=
  ∃ a v, ‖M - spike a v‖ ≤ 2 * T

def precise (c : ℝ) (M : Mat m m) (T : ℝ) : Prop :=
  ∀ a v, ‖M - spike a v‖ < c / 16 * T → |(M - spike a v).trace| ≤ c / 2

/-- A polynomial grid suffices in place of the paper's dyadic scales.
Only the non-flat case incurs a rank-one approximation and needs large `k`. -/
theorem choose_scale (hp : 3 ≤ p) (hd : p + 3 = n) (H : Fin n → Vec p)
    (hP : P.PosSemidef) (hN : N.PosSemidef) (hc : 0 < c) (hc' : c ≤ 1)
    (hu : 0 < u)
    (hs : clusterCost (c / 65536) c * u <
      (channel H).toLinearMap.singularValues (p - clusterIndex n))
    (ht : (P + N).trace ≤ 7168 * √k / √p)
    (he : ∑ i : Fin m, spectrum H i ^ 2 * (P + N) i i ≤ 4480 * u ^ 2 / (√p * √k)) :
    ∃ T ∈ scales n, precise c (P - N) T ∧
      (T = 1 ∨ large (c / 65536) p k ∧ close (P - N) T) := by
  classical
  have hn : 0 < n := by omega
  have hp₀ : (0 : ℝ) < p := by positivity
  have hm : mesh n n = 1 := by
    rw [mesh, div_self (by positivity), max_eq_right (floor_bounds hn).2.1]
  have hmem (j) (hj : j ≤ n) : mesh n j ∈ scales n :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases hk : large (c / 65536) p k
  · have hh := tail_trace hp hd H (hP.add hN) (by positivity : 0 < c / 65536) hc hu hk hs he
    let ok := fun j => precise c (P - N) (mesh n j)
    have h₀ : ok 0 := by
      intro a v hv
      rw [mesh, Nat.cast_zero, zero_div, max_eq_left
        (by unfold floorT; positivity)] at hv
      have h := mul_le_mul_of_nonneg_left hv.le
        (by positivity : 0 ≤ √(clusterIndex n) + 1)
      refine (trace_defect hP hN (clusterIndex n) a v).trans ?_
      linarith only [h, hh, mul_le_mul_of_nonneg_left (floor_bounds hn).2.2 hc.le]
    let j := Nat.findGreatest ok n
    have hj : j ≤ n := Nat.findGreatest_le _
    refine ⟨mesh n j, hmem j hj, Nat.findGreatest_spec (Nat.zero_le n) h₀, ?_⟩
    rcases hj.eq_or_lt with h | h
    · exact Or.inl (h ▸ hm)
    have hf : ¬ok (j + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) h
    simp only [ok, precise, not_forall, not_le] at hf
    obtain ⟨a, v, hv, _⟩ := hf
    refine Or.inr ⟨hk, a, v, hv.le.trans ?_⟩
    obtain ⟨hpos, _, hfloor, hinv⟩ := scale_bounds hn (hmem j hj)
    refine (mul_le_of_le_one_left (scale_bounds hn (hmem (j + 1) h)).1.le
      (by linarith only [hc'] : c / 16 ≤ 1)).trans ?_
    apply max_le (by linarith only [hfloor, hpos])
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
    linarith only [hinv, show (j : ℝ) / n ≤ mesh n j from le_max_right _ _]
  · refine ⟨1, hm ▸ hmem n le_rfl, ?_, Or.inl rfl⟩
    have hsmall : (P + N).trace ≤ c / 8 := by
      refine ht.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      linarith only [lt_of_not_ge hk, mul_pos hc (sqrt_pos.mpr hp₀)]
    intro a v hv
    exact (defect hP hN a v).trans (by linarith only [hsmall, hv, hc])

end MimoAllSNR.GaussianTails.Scale
