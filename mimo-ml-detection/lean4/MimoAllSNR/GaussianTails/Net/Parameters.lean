import MimoAllSNR.GaussianTails.Net.Low

/-! Scale the trace and singular-energy allowances together. Their product
does not depend on the witness budget `k`; in the non-flat case the lower
bound on `k` also controls the weighted size of the removed direction. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Scale (large close)
open Tail.Shifted (form)

variable {m n p k : ℕ} {a c d u q T L B δ : ℝ} {s : ℕ → ℝ} {P N : Sq m}

def allowance (q : ℝ) := 20000 + 2000000 / √q

theorem allowance_pos (q : ℝ) : 0 < allowance q := by unfold allowance; positivity

def mass (p k : ℕ) := √(7168 * √k / √p)

def energy (p k : ℕ) (u : ℝ) := √(4480 * u ^ 2 / (√p * √k))

theorem mass_pos (hp : 0 < p) (hk : 0 < k) : 0 < mass p k := by unfold mass; positivity

theorem energy_pos (hp : 0 < p) (hk : 0 < k) (hu : 0 < u) : 0 < energy p k u := by
  unfold energy
  positivity

theorem product_size (hp : 3 ≤ p) (hd : p + 3 = n) (hk : 0 < k) (hu : 0 < u) :
    mass p k * energy p k u * √n ≤ 10000 * u := by
  have hp₀ : 0 < p := by omega
  have hn : (n : ℝ) ≤ 2 * p := by exact_mod_cast (show n ≤ 2 * p by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mass, energy, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
  rw [show (2 : ℝ) * p = 2 * (√p) ^ 2 by rw [Real.sq_sqrt (by positivity)]]
  field_simp
  norm_num

private theorem shapes (hp : 0 < p) (hk : 0 < k) (hu : 0 < u) (h : Parts p k s u P N) :
    Shape (fun i => s i) (mass p k) (energy p k u) P ∧
    Shape (fun i => s i) (mass p k) (energy p k u) N := by
  have ht := h.trace
  have he : load (fun i => s i) (P + N) ≤ 4480 * u ^ 2 / (√p * √k) := h.weighted
  have ht' : (mass p k) ^ 2 = 7168 * √k / √p := Real.sq_sqrt (by positivity)
  have he' : (energy p k u) ^ 2 = 4480 * u ^ 2 / (√p * √k) := Real.sq_sqrt (by positivity)
  rw [trace_add, ← ht'] at ht
  rw [← he'] at he
  have hadd : load (fun i => s i) (P + N) = load (fun i => s i) P + load (fun i => s i) N := by
    simp only [load, Matrix.add_apply, mul_add, sum_add_distrib]
  rw [hadd] at he
  have h₀ (A : Sq m) (hA : A.PosSemidef) : 0 ≤ load (fun i => s i) A :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) hA.diag_nonneg
  exact ⟨⟨h.pos, le_of_add_le_of_nonneg_left ht h.neg.trace_nonneg,
    le_of_add_le_of_nonneg_left he (h₀ N h.neg)⟩,
    ⟨h.neg, le_of_add_le_of_nonneg_right ht h.pos.trace_nonneg,
      le_of_add_le_of_nonneg_right he (h₀ P h.pos)⟩⟩

private theorem large_cost (hp : 3 ≤ p) (hd : p + 3 = n) (hk : 0 < k)
    (hq : 0 < q) (hu : 0 < u) (hl : large q p k) :
    200 * energy p k u * √n ≤ allowance q * u := by
  have hp₀ : 0 < p := by omega
  have hq' : √q ≤ mass p k := by
    apply sqrt_le_sqrt
    rw [le_div_iff₀ (by positivity)]
    unfold large at hl
    linarith only [hl, sqrt_nonneg (k : ℝ)]
  have hb := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq'
    (energy_pos hp₀ hk hu).le) (sqrt_nonneg _)).trans (product_size hp hd hk hu)
  have ht : 200 * energy p k u * √n ≤ 2000000 / √q * u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hb]
  unfold allowance
  linarith only [ht, hu]

private theorem low_data {s : Col m} {t : ℝ} (hP : Shape s a c P) (hN : Shape s a c N)
    (ha : 0 < a) (ha' : a ≤ 100) (hc : 0 < c) (hd : 1 ≤ d)
    (hT : 0 < T) (hu : 0 < u) (hB : L ≤ B * δ)
    (ht : t ≤ 4096 * T) (hshift : ∀ v, form N v ≤ t * ‖v‖ ^ 2)
    (hsmall : 2 * a * c * d ≤ L * u)
    (hcase : T = 1 ∨ 200 * c * d ≤ L * u ∧ close (P - N) T) :
    LowData s (P - N) (L * u) (B / d) (meshWidth δ u T) := by
  have hd₀ := zero_lt_one.trans_le hd
  have he : L * u * √T ≤ B / d * meshWidth δ u T * d := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hu.le)
      (sqrt_nonneg _)).trans_eq ?_
    unfold meshWidth
    field_simp
  have hs : weighted s (P - N) ≤ (2 * a * c) ^ 2 := by
    refine (weighted_sub s P N).trans ?_
    linarith only [hP.square, hN.square]
  refine ⟨hP.psd.isHermitian.sub hN.psd.isHermitian, hs.trans
    (pow_le_pow_left₀ (by positivity)
      ((le_mul_of_one_le_right (by positivity) hd).trans hsmall) 2), ?_⟩
  rcases hcase with rfl | ⟨hc', b, v, hb⟩
  · rw [Real.sqrt_one, mul_one] at he
    refine ⟨0, by simp [Tail.euclid], fun _ => by simp [sq_nonneg], ?_⟩
    simpa using hs.trans (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_iff_left₀ hd₀).mp (hsmall.trans he)) 2)
  have hclose : ‖P - N - Scale.spike b v‖ + t ≤ (100 * √T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT.le]
    linarith only [ht, hb, hT]
  obtain ⟨z, hz, h₁, h₂⟩ := residual hP hN ha.le hshift ⟨b, v, hclose⟩
  refine ⟨z, hz.trans ha', fun i => (h₁ i).trans (pow_le_pow_left₀ hc.le ?_ 2), ?_⟩
  · linarith only [hc', le_mul_of_one_le_right hc.le hd, hc]
  rw [sub_right_comm]
  refine h₂.trans (pow_le_pow_left₀ (by positivity) ((mul_le_mul_iff_left₀ hd₀).mp ?_) 2)
  linarith only [he, mul_le_mul_of_nonneg_right hc' (sqrt_nonneg T)]

theorem parameters (hp : 3 ≤ p) (hd : p + 3 = n) (hk : 0 < k) (hk' : k ≤ p)
    (hq : 0 < q) (hu : 0 < u) (hT : (n : ℝ)⁻¹ ≤ T) (hB : allowance q ≤ B * δ)
    (hl : T = 1 ∨ large q p k) (h : Parts p k s u P N)
    (hcl : T = 1 ∨ close (P - N) T) :
    Shape (fun i => s i) (mass p k) (energy p k u) P ∧
    Shape (fun i => s i) (mass p k) (energy p k u) N ∧
    LowData (fun i => s i) (P - N) (allowance q * u) (B / √n) (meshWidth δ u T) := by
  have hp₀ : 0 < p := by omega
  have hn : 0 < n := by omega
  obtain ⟨hP, hN⟩ := shapes hp₀ hk hu h
  have ha : mass p k ≤ 100 := by
    rw [mass, sqrt_le_iff, div_le_iff₀ (by positivity)]
    refine ⟨by norm_num, ?_⟩
    linarith only [sqrt_le_sqrt (Nat.cast_le.mpr hk' : (k : ℝ) ≤ p), sqrt_nonneg (p : ℝ)]
  refine ⟨hP, hN, low_data hP hN (mass_pos hp₀ hk) ha (energy_pos hp₀ hk hu)
    (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) (lt_of_lt_of_le (by positivity) hT)
    hu hB ((shift_cost hp hd hk').trans
      (mul_le_mul_of_nonneg_left hT (by norm_num))) h.shift ?_ ?_⟩
  · unfold allowance
    linarith only [product_size hp hd hk hu, show 0 ≤ 2000000 / √q * u by positivity]
  rcases hl with h₁ | h₁
  · exact Or.inl h₁
  exact hcl.imp_right fun he => ⟨large_cost hp hd hk hq hu h₁, he⟩

end MimoAllSNR.GaussianTails.RowCover.Net
