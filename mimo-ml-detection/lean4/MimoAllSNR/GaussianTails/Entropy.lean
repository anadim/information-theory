import MimoAllSNR.GaussianTails.Penalty

/-! Ellipsoid packing and the vector part of `paper/paper.tex` §§6–7. The constant
per dimension is harmless here: it is independent of the precision and of
the scale of the channel. -/

noncomputable section

open Finset Metric MeasureTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

namespace MimoAllSNR.GaussianTails.Entropy

open Box (mult)
open Penalty

variable {n p m : ℕ}

private theorem det_mult (a : Fin m → ℝ) : LinearMap.det (mult a) = ∏ i, a i := by
  have he : mult a = (Matrix.diagonal a).toEuclideanLin := by
    ext x i
    change a i * x i = ∑ j, Matrix.diagonal a i j * x j
    simp [Matrix.diagonal_apply]
  rw [he, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal]

private theorem mult_inverse {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (x : Vec m) :
    mult a (mult (fun i => (a i)⁻¹) x) = x := by
  ext i
  exact mul_inv_cancel_left₀ (ha i).ne' _

private theorem contract {a b : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ r * b i) (x : Vec m) :
    ‖mult a x‖ ≤ r * ‖mult b x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow, Box.mult_apply, Box.mult_apply, ← mul_assoc, mul_pow, mul_pow _ (x i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hab i) 2) (sq_nonneg _)

private theorem pack {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Vec m)) (hs : Set.PairwiseDisjoint (↑S : Set (Vec m))
      (fun x => ball x (ε / 2)))
    (ht : (⋃ x ∈ S, ball x (ε / 2)) ⊆ mult a '' ball (0 : Vec m) (2 * ε)) :
    (S.card : ℝ) ≤ 4 ^ m * ∏ i, a i := by
  have vol (x : Vec m) {r : ℝ} (hr : 0 < r) :
      volume.real (ball x r) = r ^ m * volume.real (ball (0 : Vec m) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Vec, measureReal_def]
  have vp : 0 < volume.real (ball (0 : Vec m) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hm : volume (mult a '' ball (0 : Vec m) (2 * ε)) ≠ ⊤ := by
    rw [Measure.addHaar_image_linearMap]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have h := measureReal_mono (μ := volume) ht hm
  have hp : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have hv : volume.real (mult a '' ball (0 : Vec m) (2 * ε)) =
      (∏ i, a i) * volume.real (ball (0 : Vec m) (2 * ε)) := by
    rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, det_mult,
      abs_of_pos hp, ENNReal.toReal_ofReal hp.le, measureReal_def]
  rw [hv, vol _ (by positivity), measureReal_biUnion_finset hs (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  simp_rw [vol _ (show 0 < ε / 2 by positivity), sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (by positivity :
    0 < (ε / 2) ^ m * volume.real (ball (0 : Vec m) 1))
  refine h.trans_eq ?_
  rw [show 2 * ε = 4 * (ε / 2) by ring, mul_pow]
  ring

/-- A Euclidean net for an ellipsoid, with centers inside it. Unlike a
coordinate grid this has no spurious `√m` in any axis. -/
theorem ellipsoid {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ S : Finset (Vec m), (S.card : ℝ) ≤ 4 ^ m * ∏ i, max 1 (R / (ε * s i)) ∧
      (∀ x ∈ S, ‖mult s x‖ ≤ R) ∧
      ∀ x : Vec m, ‖mult s x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε := by
  let E := {x : Vec m | ‖mult s x‖ ≤ R}
  have hc : IsCompact E := by
    have he : E = mult (fun i => (s i)⁻¹) '' closedBall (0 : Vec m) R := by
      ext x
      constructor
      · intro hx
        refine ⟨mult s x, by rwa [mem_closedBall, dist_zero_right], ?_⟩
        ext i
        exact inv_mul_cancel_left₀ (hs i).ne' _
      · rintro ⟨y, hy, rfl⟩
        change ‖mult s _‖ ≤ _
        rwa [mult_inverse hs, ← dist_zero_right, ← mem_closedBall]
    rw [he]
    exact (isCompact_closedBall _ _).image (LinearMap.continuous_of_finiteDimensional _)
  let d : ℝ≥0 := ⟨ε, hε.le⟩
  have hd : d ≠ 0 := ne_of_gt (show 0 < d from hε)
  have hf : packingNumber d E ≠ ⊤ := by
    obtain ⟨N, _, hfin, hcov⟩ := exists_finite_isCover_of_isCompact
      (show d / 2 ≠ 0 by positivity) hc
    have h := (packingNumber_two_mul_le_externalCoveringNumber (d / 2) E).trans
      hcov.externalCoveringNumber_le_encard
    rw [show 2 * (d / 2) = d by ring] at h
    exact (h.trans_lt hfin.encard_lt_top).ne
  have hfin : (maximalSeparatedSet d E).Finite :=
    Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hf).trans_ne hf)
  let S := hfin.toFinset
  have hmem (x) : x ∈ S ↔ x ∈ maximalSeparatedSet d E := hfin.mem_toFinset
  have hx (x) (h : x ∈ S) : ‖mult s x‖ ≤ R :=
    show x ∈ E from maximalSeparatedSet_subset ((hmem x).mp h)
  refine ⟨S, ?_, hx, ?_⟩
  · let a := fun i => max 1 (R / (ε * s i))
    have ha (i) : 0 < a i := one_pos.trans_le (le_max_left _ _)
    refine pack ha hε S ?_ ?_
    · intro x hx y hy hxy
      have h : (d : ENNReal) < edist x y :=
        isSeparated_maximalSeparatedSet ((hmem x).mp hx) ((hmem y).mp hy) hxy
      rw [edist_nndist, ENNReal.coe_lt_coe] at h
      have hh : ε < dist x y := h
      exact ball_disjoint_ball (by linarith)
    intro y hy
    obtain ⟨x, hS, hy⟩ := Set.mem_iUnion₂.mp hy
    let T := mult (fun i => (a i)⁻¹)
    refine ⟨T y, ?_, mult_inverse ha y⟩
    have ht : ‖T x‖ ≤ ε := by
      refine (contract (b := s) (show 0 ≤ ε / R by positivity)
        (fun i => (inv_pos.mpr (ha i)).le) ?_ x).trans
        ((mul_le_mul_of_nonneg_left (hx x hS) (by positivity)).trans_eq (div_mul_cancel₀ _ hR.ne'))
      intro i
      have hi := hs i
      rw [div_mul_eq_mul_div, inv_le_iff_one_le_mul₀ (ha i), div_mul_eq_mul_div,
        one_le_div hR, ← div_le_iff₀' (mul_pos hε hi)]
      exact le_max_right _ _
    have h₁ : ‖T (y - x)‖ ≤ ‖y - x‖ := by
      have h := contract (a := fun i => (a i)⁻¹) (b := fun _ => 1) zero_le_one
        (fun i => (inv_pos.mpr (ha i)).le)
        (fun i => by rw [one_mul]; exact inv_le_one_of_one_le₀ (le_max_left _ _)) (y - x)
      rwa [one_mul, show mult (fun _ => 1) (y - x) = y - x by ext; simp] at h
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hy
    rw [map_sub] at h₁
    linarith only [ht, h₁, hy, norm_sub_norm_le (T y) (T x), hε]
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hf (show x ∈ E from hx)
    exact ⟨y, (hmem y).mpr hy, by rw [← dist_eq_norm]; exact edist_le_coe.mp hxy⟩

/-- The total dimension-dependent loss in a vector net. Extending the
product to `n` costs at most `e^n` by the exponential series. -/
private theorem factorial_bound (hm : m ≤ n) :
    ∏ i : Fin m, ((n : ℝ) / (i + 1 : ℝ)) ≤ exp n := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (n : ℝ) / (i + 1 : ℝ))]
  refine (prod_le_prod_of_subset_of_one_le₀ (range_mono hm) (fun _ _ => by positivity)
    (fun i hi _ => (one_le_div (by positivity)).mpr (by exact_mod_cast mem_range.mp hi))).trans ?_
  rw [prod_div_distrib, prod_const, card_range, show (∏ i ∈ range n, (i + 1 : ℝ)) =
    (n.factorial : ℝ) by rw [Nat.factorial_eq_prod_range_add_one]; push_cast; rfl]
  exact Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) _

theorem vector_net (hd : p + 3 = n) (hp : 3 ≤ p) (hm : m ≤ p)
    {H : Fin n → Vec p} (hg : 0 < gain H 0) {s : Fin m → ℝ}
    (hs : ∀ i : Fin m, gain H i = n * s i) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hr : R ≤ gamma * ε) :
    ∃ S : Finset (Vec m), (S.card : ℝ) ≤ (4 * exp 2) ^ p * weight (fun _ => 1) H ∧
      (∀ x ∈ S, ‖mult s x‖ ≤ R) ∧
      ∀ x : Vec m, ‖mult s x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε := by
  have hn : 0 < n := by omega
  have hpos (i : Fin m) : 0 < s i := by
    have h := hg.trans_le (gain_mono H (Nat.zero_le i))
    rw [hs] at h
    exact pos_of_mul_pos_right h (by positivity)
  obtain ⟨S, hc, hS, hv⟩ := ellipsoid hpos hR hε
  refine ⟨S, hc.trans ?_, hS, hv⟩
  have haxis (i : Fin m) : max 1 (R / (ε * s i)) ≤ (n / (i + 1 : ℝ)) * factor H i := by
    have hi := hpos i
    have hγ := gamma_pos
    have hf : 1 ≤ (n : ℝ) / (i + 1 : ℝ) := (one_le_div (by positivity)).mpr (by
      exact_mod_cast i.isLt.trans_le (show m ≤ n by omega))
    refine max_le (one_le_mul_of_one_le_of_one_le hf (factor_one_le H i)) ?_
    refine (div_le_div_of_nonneg_right hr (by positivity)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hf)))
    rw [hs]
    exact le_of_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => (zero_le_one.trans (le_max_left _ _))) (fun i _ => haxis i)) (by positivity)).trans ?_
  rw [prod_mul_distrib, ← mul_assoc, mul_pow]
  have he : exp n ≤ exp 2 ^ p := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact_mod_cast (show n ≤ p * 2 by omega)
  refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) hm)
    ((factorial_bound (show m ≤ n by omega)).trans he)
    (prod_nonneg fun _ _ => by positivity) (by positivity))
    ?_ (prod_nonneg fun i _ => zero_le_one.trans (factor_one_le H i)) (by positivity)
  rw [Fin.prod_univ_eq_prod_range (factor H)]
  simpa only [weight, Real.rpow_one] using
    prod_mono_set_of_one_le₀ (factor_one_le H) (range_mono hm)

theorem linear_evaluations (G : Fin p → Vec m)
    (hG : ∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖) (x y : Vec m) :
    ∑ i, |⟪x, G i⟫ - ⟪y, G i⟫| ≤ p * (16 * ‖x - y‖) := by
  simp_rw [← inner_sub_left]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin p => (1 : ℝ))
    (fun i => |⟪x - y, G i⟫|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  have hu := pow_le_pow_left₀ (norm_nonneg _) (hG (x - y)) 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hu
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)).trans_eq (by ring)

end MimoAllSNR.GaussianTails.Entropy
