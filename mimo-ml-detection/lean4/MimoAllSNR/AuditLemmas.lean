import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Audit lemmas

Repaired/verified constant and algebra lemmas extracted from the hostile audit of
`paper/paper.tex`, `paper/paper.tex`, `paper/paper.tex` and `paper/paper.tex`.
Pure Mathlib; no project imports; kernel dependencies are only `propext`, `Classical.choice`,
`Quot.sound` (checked with `#print`).
-/

namespace MimoAllSNR.AuditLemmas

open Real Finset
open scoped RealInnerProductSpace

/-- paper/paper.tex Newton start: the initial decrement constant is `< 0.0101` (all `d`). -/
theorem newton_start_decrement (d : ℝ) :
    (7.01 + 3.01 * √d) / (100 * (7 + 3 * √d)) < 0.0101 := by
  have hs : 0 ≤ √d := Real.sqrt_nonneg d
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- paper/paper.tex decrement update `0.08 (1 + δ) + δ √ν < 0.24` with `δ = 0.15/√ν`;
the exact requirement is `1.2 < √ν`. -/
theorem newton_update_decrement (ν : ℝ) (hν : 1.2 < √ν) :
    0.08 * (1 + 0.15 / √ν) + 0.15 / √ν * √ν < 0.24 := by
  have hpos : 0 < √ν := lt_trans (by norm_num) hν
  have h1 : 0.15 / √ν * √ν = 0.15 := div_mul_cancel₀ _ hpos.ne'
  have h2 : 0.15 / √ν < 0.125 := by
    rw [div_lt_iff₀ hpos]
    linarith
  rw [h1]
  linarith

theorem newton_update_decrement_of_three_le (ν : ℝ) (hν : 3 ≤ ν) :
    0.08 * (1 + 0.15 / √ν) + 0.15 / √ν * √ν < 0.24 :=
  newton_update_decrement ν ((Real.lt_sqrt (by norm_num)).2 (by nlinarith))

/-- paper/paper.tex §2: with `d = (1 - m)/2` and `Y_ij = (1 - m_i - m_j + X_ij)/4`,
`Y - d dᵀ = (X - m mᵀ)/4` entrywise. -/
theorem sdp_witness_cov {p : ℕ} (m : Fin p → ℝ) (X : Fin p → Fin p → ℝ) (i j : Fin p) :
    (1 - m i - m j + X i j) / 4 - ((1 - m i) / 2) * ((1 - m j) / 2)
      = (X i j - m i * m j) / 4 := by
  ring

/-- paper/paper.tex §2: `diag Y = d` when `diag X = 1`. -/
theorem sdp_witness_diag {p : ℕ} (m : Fin p → ℝ) (X : Fin p → Fin p → ℝ)
    (hX : ∀ i, X i i = 1) (i : Fin p) :
    (1 - m i - m i + X i i) / 4 = (1 - m i) / 2 := by
  rw [hX]
  ring

/-- paper/paper.tex §2: `tr Y = (p - 1ᵀ m)/2` when `diag X = 1`. -/
theorem sdp_witness_trace {p : ℕ} (m : Fin p → ℝ) (X : Fin p → Fin p → ℝ)
    (hX : ∀ i, X i i = 1) :
    ∑ i, (1 - m i - m i + X i i) / 4 = ((p : ℝ) - ∑ i, m i) / 2 := by
  rw [Finset.sum_congr rfl (fun i _ => sdp_witness_diag m X hX i), ← Finset.sum_div,
    Finset.sum_sub_distrib]
  simp

/-- paper/paper.tex §2: more than `⌊k/2⌋` coordinates with `m_i ≤ 0` force `‖(1 - m)/2‖² > k/8`
(valid under either `sign 0` convention, since `m_i ≤ 0` covers both). -/
theorem sdp_error_mass {p : ℕ} (m : Fin p → ℝ) (k : ℕ)
    (hcard : k / 2 < (Finset.univ.filter (fun i => m i ≤ 0)).card) :
    (k : ℝ) / 8 < ∑ i, ((1 - m i) / 2) ^ 2 := by
  have hk : (k : ℝ) < 2 * ((Finset.univ.filter (fun i => m i ≤ 0)).card : ℝ) := by
    have : k < 2 * (Finset.univ.filter (fun i => m i ≤ 0)).card := by omega
    exact_mod_cast this
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => m i ≤ 0), (1 / 4 : ℝ)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => m i ≤ 0), ((1 - m i) / 2) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : m i ≤ 0 := (Finset.mem_filter.mp hi).2
    nlinarith
  have hc : ∑ i ∈ Finset.univ.filter (fun i => m i ≤ 0), (1 / 4 : ℝ)
      = ((Finset.univ.filter (fun i => m i ≤ 0)).card : ℝ) / 4 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => m i ≤ 0), ((1 - m i) / 2) ^ 2
      ≤ ∑ i, ((1 - m i) / 2) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)
  linarith

/-- `ln (3/2) > 0.40546`, from twelve terms of the series of `-ln (1 - 1/3)`. -/
theorem log_three_halves_gt : (0.40546 : ℝ) < Real.log (3 / 2) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num) 12
  rw [abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)] at h
  have hlog : Real.log (1 - 1 / 3 : ℝ) = -Real.log (3 / 2) := by
    rw [show (1 - 1 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [hlog] at h
  generalize Real.log (3 / 2) = L at h ⊢
  have h' := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at h'
  linarith

/-- paper/paper.tex §5 quick return: `½ ln((1+3.5t)/(1+t)) − t/3 ≥ 0.0721 t` on `[0,1]`.
Proof without concavity: Bernoulli `2.25^t ≤ 1 + 1.25 t ≤ (1+3.5t)/(1+t)`, then `ln 1.5 > 0.40546`. -/
theorem quick_return_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0.0721 * t ≤ (1 / 2) * Real.log ((1 + 3.5 * t) / (1 + t)) - t / 3 := by
  have hB : (1 + (1.25 : ℝ)) ^ t ≤ 1 + t * 1.25 :=
    rpow_one_add_le_one_add_mul_self (by norm_num) ht0 ht1
  have hr : 1 + t * 1.25 ≤ (1 + 3.5 * t) / (1 + t) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  have hpos : 0 < (1 + (1.25 : ℝ)) ^ t := by positivity
  have hlog : t * Real.log (1 + 1.25) ≤ Real.log ((1 + 3.5 * t) / (1 + t)) := by
    rw [← Real.log_rpow (show (0 : ℝ) < 1 + 1.25 by norm_num) t]
    exact Real.log_le_log hpos (hB.trans hr)
  have h225 : Real.log (1 + 1.25 : ℝ) = 2 * Real.log (3 / 2) := by
    rw [show (1 + 1.25 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h225] at hlog
  have hl := log_three_halves_gt
  nlinarith [mul_le_mul_of_nonneg_left hl.le ht0]

/-- Generic sub-cubic exponent: any product exponent `w' < 5/2` gives `w' + 1/2 + ε < 3` for small `ε`
(e.g. the classical `w' = 2.371339`); `9/4 + ε/2 + 1/2 + ε/2 = 11/4 + ε`. -/
theorem generic_exponent_subcubic (w ε : ℝ) (hε : ε < 5 / 2 - w) : w + 1 / 2 + ε < 3 := by
  linarith

theorem exponent_split (ε : ℝ) : 9 / 4 + ε / 2 + 1 / 2 + ε / 2 = 11 / 4 + ε := by
  ring

/-! ## Second pass: `paper/paper.tex`, `paper/paper.tex` §§2–6, `paper/paper.tex` §§4–5 -/

/-- Abel summation behind the paper/paper.tex §5 suffix trick: with `W` the cumulative weight,
`∑_{i<m} (W_{i+1} - W_0) x_i = ∑_{j<m} (W_{j+1} - W_j) ∑_{j≤i<m} x_i`. -/
theorem abel_suffix (W x : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, (W (i + 1) - W 0) * x i =
      ∑ j ∈ range m, (W (j + 1) - W j) * ∑ i ∈ Ico j m, x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ j ∈ range (m + 1), (W (j + 1) - W j) * ∑ i ∈ Ico j (m + 1), x i
        = (W (j + 1) - W j) * ∑ i ∈ Ico j m, x i + (W (j + 1) - W j) * x m := by
      intro j hj
      rw [sum_Ico_succ_top (Nat.lt_succ_iff.mp (mem_range.mp hj)), mul_add]
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul, sum_range_sub,
      sum_range_succ (fun j => (W (j + 1) - W j) * ∑ i ∈ Ico j m, x i), Ico_self, sum_empty,
      mul_zero, add_zero, ← ih, sum_range_succ]

/-- paper/paper.tex §5: if `y` is dominated by `c·x` on every suffix and the weights `s` are
nonnegative and nondecreasing, the weighted norms obey `‖S y‖ ≤ c ‖S x‖`. -/
theorem weighted_suffix_bound (m : ℕ) (s y x : ℕ → ℝ) (c : ℝ)
    (hs0 : 0 ≤ s 0) (hmono : Monotone s)
    (hsuf : ∀ j, ∑ i ∈ Ico j m, y i ^ 2 ≤ c ^ 2 * ∑ i ∈ Ico j m, x i ^ 2) :
    ∑ i ∈ range m, (s i * y i) ^ 2 ≤ c ^ 2 * ∑ i ∈ range m, (s i * x i) ^ 2 := by
  let W : ℕ → ℝ := fun j => if j = 0 then 0 else s (j - 1) ^ 2
  have hW0 : W 0 = 0 := by simp [W]
  have hWs : ∀ i, W (i + 1) = s i ^ 2 := by intro i; simp [W]
  have hδ : ∀ j, 0 ≤ W (j + 1) - W j := by
    intro j
    cases j with
    | zero => rw [hWs, hW0, sub_zero]; positivity
    | succ j =>
      rw [hWs, hWs, sub_nonneg]
      exact pow_le_pow_left₀ (hs0.trans (hmono (Nat.zero_le j))) (hmono (Nat.le_succ j)) 2
  have key : ∀ z : ℕ → ℝ, ∑ i ∈ range m, (s i * z i) ^ 2 =
      ∑ j ∈ range m, (W (j + 1) - W j) * ∑ i ∈ Ico j m, z i ^ 2 := by
    intro z
    have h := abel_suffix W (fun i => z i ^ 2) m
    try simp only at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [hWs, hW0, sub_zero, mul_pow]
  rw [key y, key x, mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc (W (j + 1) - W j) * ∑ i ∈ Ico j m, y i ^ 2
      ≤ (W (j + 1) - W j) * (c ^ 2 * ∑ i ∈ Ico j m, x i ^ 2) :=
        mul_le_mul_of_nonneg_left (hsuf j) (hδ j)
    _ = c ^ 2 * ((W (j + 1) - W j) * ∑ i ∈ Ico j m, x i ^ 2) := by ring

/-- An upper-triangular map with operator bound `c` contracts every suffix by `c`:
rows `i ≥ j` only see coordinates `l ≥ j`. -/
theorem triangular_suffix (m : ℕ) (L : ℕ → ℕ → ℝ) (c : ℝ)
    (htri : ∀ i l, l < i → L i l = 0)
    (hop : ∀ v : ℕ → ℝ, ∑ i ∈ range m, (∑ l ∈ range m, L i l * v l) ^ 2 ≤
      c ^ 2 * ∑ i ∈ range m, v i ^ 2)
    (v : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Ico j m, (∑ l ∈ range m, L i l * v l) ^ 2 ≤ c ^ 2 * ∑ i ∈ Ico j m, v i ^ 2 := by
  let v' : ℕ → ℝ := fun l => if j ≤ l then v l else 0
  have hrow : ∀ i, j ≤ i → ∑ l ∈ range m, L i l * v l = ∑ l ∈ range m, L i l * v' l := by
    intro i hi
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : j ≤ l
    · simp [v', hl]
    · have : L i l = 0 := htri i l (by omega)
      simp [this]
  have hsub : Ico j m ⊆ range m := by
    intro i hi
    rw [mem_Ico] at hi
    exact mem_range.mpr hi.2
  have hv' : ∑ i ∈ range m, v' i ^ 2 = ∑ i ∈ Ico j m, v i ^ 2 := by
    have : ∀ i, v' i ^ 2 = if j ≤ i then v i ^ 2 else 0 := by
      intro i
      by_cases h : j ≤ i <;> simp [v', h]
    simp_rw [this]
    rw [← sum_filter, range_eq_Ico, Ico_filter_le, max_eq_right (Nat.zero_le j)]
  calc ∑ i ∈ Ico j m, (∑ l ∈ range m, L i l * v l) ^ 2
      = ∑ i ∈ Ico j m, (∑ l ∈ range m, L i l * v' l) ^ 2 :=
        sum_congr rfl fun i hi => by rw [hrow i (mem_Ico.mp hi).1]
    _ ≤ ∑ i ∈ range m, (∑ l ∈ range m, L i l * v' l) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ c ^ 2 * ∑ i ∈ range m, v' i ^ 2 := hop v'
    _ = c ^ 2 * ∑ i ∈ Ico j m, v i ^ 2 := by rw [hv']

/-- paper/paper.tex §5, estimate (8): for upper-triangular `L = R⁻¹` with `‖R⁻¹‖ ≤ c` and the
increasing small singular values `s` on the diagonal of `S`, `‖S R⁻¹ v‖ ≤ c ‖S v‖`.
With `c = 4` this gives `‖S b‖ ≤ 4 ‖S Uᵀ d‖/√k ≤ 4 ‖B d‖/√k` and `tr(S²M) ≤ 16 tr(S Uᵀ Y U S)/√(pk)`. -/
theorem weighted_triangular_bound (m : ℕ) (L : ℕ → ℕ → ℝ) (c : ℝ) (s : ℕ → ℝ)
    (htri : ∀ i l, l < i → L i l = 0)
    (hop : ∀ v : ℕ → ℝ, ∑ i ∈ range m, (∑ l ∈ range m, L i l * v l) ^ 2 ≤
      c ^ 2 * ∑ i ∈ range m, v i ^ 2)
    (hs0 : 0 ≤ s 0) (hmono : Monotone s) (v : ℕ → ℝ) :
    ∑ i ∈ range m, (s i * ∑ l ∈ range m, L i l * v l) ^ 2 ≤
      c ^ 2 * ∑ i ∈ range m, (s i * v i) ^ 2 :=
  weighted_suffix_bound m s (fun i => ∑ l ∈ range m, L i l * v l) v c hs0 hmono
    (fun j => triangular_suffix m L c htri hop v j)

/-- paper/paper.tex §5, test (7): a candidate wrong on `S` has residual `r = w + 2√s a`,
`a = ∑_{j∈S} A_j`. If every column passes `|⟨A_i, r⟩| ≤ δ√s` and `‖a‖² ≥ 2δ|S|`, then
`⟨a, w⟩ ≤ -(3/2)√s ‖a‖²` (here `σ = √s`). -/
theorem wrong_acceptance_implication {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (A : Fin N → E) (S : Finset (Fin N)) (w : E) (σ δ : ℝ) (hσ : 0 ≤ σ)
    (htest : ∀ i, |⟪A i, w + (2 * σ) • ∑ j ∈ S, A j⟫| ≤ δ * σ)
    (hnorm : 2 * δ * S.card ≤ ‖∑ j ∈ S, A j‖ ^ 2) :
    ⟪∑ j ∈ S, A j, w⟫ ≤ -(3 / 2) * σ * ‖∑ j ∈ S, A j‖ ^ 2 := by
  have h1 : ⟪∑ j ∈ S, A j, w + (2 * σ) • ∑ j ∈ S, A j⟫ ≤ S.card * (δ * σ) := by
    rw [sum_inner]
    calc ∑ i ∈ S, ⟪A i, w + (2 * σ) • ∑ j ∈ S, A j⟫ ≤ ∑ i ∈ S, δ * σ :=
          sum_le_sum fun i _ => (le_abs_self _).trans (htest i)
      _ = S.card * (δ * σ) := by rw [sum_const, nsmul_eq_mul]
  have h2 : ⟪∑ j ∈ S, A j, w + (2 * σ) • ∑ j ∈ S, A j⟫ =
      ⟪∑ j ∈ S, A j, w⟫ + 2 * σ * ‖∑ j ∈ S, A j‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hσ]

/-- paper/paper.tex §5, small-norm union for `t ≤ 16`: `4 (2eδ) · 17 < 1` at `δ = 10⁻³`. -/
theorem small_norm_union_constant : 4 * (2 * exp 1 * (1 / 1000)) * 17 < (1 : ℝ) := by
  have := Real.exp_one_lt_d9
  linarith

/-- paper/paper.tex §5, `t > 16`: `1.1 e (1+t)/(1+4kt) < 0.79` uniformly for `k ≥ 1`
(the worst case `k = 1, t = 16` gives `0.782`). -/
theorem large_t_ratio (t k : ℝ) (ht : 16 ≤ t) (hk : 1 ≤ k) :
    1.1 * exp 1 * (1 + t) / (1 + 4 * k * t) < 0.79 := by
  have he := Real.exp_one_lt_d9
  have hden : 0 < 1 + 4 * k * t := by nlinarith
  rw [div_lt_iff₀ hden]
  have h4 : 4 * t ≤ 4 * k * t := by nlinarith
  nlinarith [mul_pos (sub_pos.2 he) (by linarith : (0 : ℝ) < 1 + t)]

/-- paper/paper.tex §3: the exceptional-site exponent `0.98²/2.02 > 0.47`. -/
theorem xi_exponent : (0.47 : ℝ) < 0.98 ^ 2 / 2.02 := by norm_num

/-- paper/paper.tex §3: `0.01⁻² · 128² = 1.6384·10⁸ ≤ 1.64·10⁸`. -/
theorem selection_constant : (128 : ℝ) ^ 2 * 10 ^ 4 ≤ 164000000 := by norm_num

/-- `(6.56·10⁸ ℓ)² < 2^ℓ` for every `ℓ ≥ 128`. -/
theorem selection_nat (ℓ : ℕ) (hℓ : 128 ≤ ℓ) : (656000000 * ℓ) ^ 2 < 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ ℓ hℓ ih =>
    have h1 : (ℓ + 1) ^ 2 ≤ 2 * ℓ ^ 2 := by nlinarith
    calc (656000000 * (ℓ + 1)) ^ 2 = 656000000 ^ 2 * (ℓ + 1) ^ 2 := by ring
      _ ≤ 656000000 ^ 2 * (2 * ℓ ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (656000000 * ℓ) ^ 2 := by ring
      _ < 2 * 2 ^ ℓ := by linarith
      _ = 2 ^ (ℓ + 1) := by ring

/-- paper/paper.tex §3 level induction: `|J₀| ≤ 1.64·10⁸ ℓ q² N < N 2^{-ℓ'}/4` for `q = 2^{-ℓ}`,
every `ℓ ≥ 128` and every next level `ℓ' ≤ 3ℓ/2` (the schedule `ℓ' = min(⌊3ℓ/2⌋, b_*)`). -/
theorem selection_level (ℓ ℓ' : ℕ) (hℓ : 128 ≤ ℓ) (h' : 2 * ℓ' ≤ 3 * ℓ) :
    164000000 * (ℓ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ ^ 2 < ((2 : ℝ) ^ ℓ')⁻¹ / 4 := by
  have hN : ((656000000 * ℓ : ℕ) : ℝ) ^ 2 < (2 : ℝ) ^ ℓ := by exact_mod_cast selection_nat ℓ hℓ
  push_cast at hN
  have hp : (2 : ℝ) ^ (2 * ℓ') ≤ 2 ^ (3 * ℓ) := pow_le_pow_right₀ (by norm_num) h'
  have hX : 656000000 * (ℓ : ℝ) * 2 ^ ℓ' < 2 ^ (2 * ℓ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    calc (656000000 * (ℓ : ℝ) * 2 ^ ℓ') ^ 2 = (656000000 * (ℓ : ℝ)) ^ 2 * 2 ^ (2 * ℓ') := by
          ring
      _ < 2 ^ ℓ * 2 ^ (3 * ℓ) := mul_lt_mul hN hp (by positivity) (by positivity)
      _ = (2 ^ (2 * ℓ)) ^ 2 := by ring
  have key : 164000000 * (ℓ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ ^ 2 =
      (656000000 * ℓ * 2 ^ ℓ') / 2 ^ (2 * ℓ) * (((2 : ℝ) ^ ℓ')⁻¹ / 4) := by
    field_simp
    ring
  rw [key]
  have hq : (656000000 * (ℓ : ℝ) * 2 ^ ℓ') / 2 ^ (2 * ℓ) < 1 :=
    (div_lt_one (by positivity)).mpr hX
  calc (656000000 * (ℓ : ℝ) * 2 ^ ℓ') / 2 ^ (2 * ℓ) * (((2 : ℝ) ^ ℓ')⁻¹ / 4)
      < 1 * (((2 : ℝ) ^ ℓ')⁻¹ / 4) := mul_lt_mul_of_pos_right hq (by positivity)
    _ = ((2 : ℝ) ^ ℓ')⁻¹ / 4 := one_mul _

/-- paper/paper.tex §3: relative excess exponent `4 ln 2/3 - 1/2 - 1/5 > 1/5`. -/
theorem excess_exponent : (1 / 5 : ℝ) < 4 * log 2 / 3 - 1 / 2 - 1 / 5 := by
  have := Real.log_two_gt_d9
  linarith

/-- paper/paper.tex §8: site-count exponent `3/4 - 2/(3 ln 2) = -0.2118 < -1/5`. -/
theorem site_count_exponent : 3 / 4 - 2 / (3 * log 2) < (-1 / 5 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hpos : 0 < 3 * log 2 := by linarith
  have h3 : (0.95 : ℝ) < 2 / (3 * log 2) := by
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

/-- paper/paper.tex §7: genie exponent `1/(16 ln 2) = 0.09017 < 0.0902`. -/
theorem genie_exponent : 1 / (16 * log 2) < (0.0902 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- paper/paper.tex §6 contraction constant, scalar part: after the Nishimori symmetrization and
`∫ sech³ = π/2`, `-u² m'(u) ≤ u^{3/2} e^{-u/2} π/(2√(2π))`; its maximum (at `u = 3`) is
`0.7266 < 0.73`. Only this scalar envelope is formalized here. -/
theorem mmse_envelope (u : ℝ) (hu : 0 ≤ u) :
    u * √u * exp (-(u / 2)) * (π / (2 * √(2 * π))) < 0.73 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  have h1 : √u ^ 2 = u := Real.sq_sqrt hu
  have h2 : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have h3 : exp (-(u / 2)) ^ 2 = exp (-u) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : (π / (2 * √(2 * π))) ^ 2 = π / 8 := by
    rw [div_pow, mul_pow, h2]
    field_simp
    ring
  have hsq : (u * √u * exp (-(u / 2)) * (π / (2 * √(2 * π)))) ^ 2 =
      u ^ 3 * exp (-u) * (π / 8) := by
    rw [mul_pow, mul_pow, mul_pow, h1, h3, h4]
    ring
  have hb : u ^ 3 * exp (-u) ≤ 27 * exp (-3) := by
    have h5 : u / 3 ≤ exp (u / 3 - 1) := by linarith [Real.add_one_le_exp (u / 3 - 1)]
    have h6 : (u / 3) ^ 3 ≤ exp (u / 3 - 1) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
    have h7 : exp (u / 3 - 1) ^ 3 = exp (u - 3) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h8 : exp (u - 3) * exp (-u) = exp (-3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h9 : 0 < exp (-u) := exp_pos _
    calc u ^ 3 * exp (-u) = 27 * ((u / 3) ^ 3 * exp (-u)) := by ring
      _ ≤ 27 * (exp (u - 3) * exp (-u)) := by
          rw [← h7]
          gcongr
      _ = 27 * exp (-3) := by rw [h8]
  have he3 : (20.0855 : ℝ) < exp 3 := by
    have h := Real.exp_one_gt_d9
    have hc : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hc]
    have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    linarith [this, show (20.0855 : ℝ) < 2.7182818283 ^ 3 by norm_num]
  have hexp : exp (-3) < 1 / 20.0855 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he3
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  rw [hsq]
  calc u ^ 3 * exp (-u) * (π / 8) ≤ 27 * exp (-3) * (π / 8) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ < 27 * (1 / 20.0855) * (3.1416 / 8) :=
        mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
    _ < 0.73 ^ 2 := by norm_num

/-- paper/paper.tex (5): dominating function for the Craig-formula limit,
`(1 + z²/n)^{n/2} ≥ 1 + z²/2` for real `n ≥ 2` (Bernoulli). -/
theorem bernoulli_dominating (n z : ℝ) (hn : 2 ≤ n) :
    1 + z ^ 2 / 2 ≤ (1 + z ^ 2 / n) ^ (n / 2) := by
  have hn0 : 0 < n := by linarith
  have hs : -1 ≤ z ^ 2 / n := by
    have : 0 ≤ z ^ 2 / n := by positivity
    linarith
  have h := one_add_mul_self_le_rpow_one_add hs (p := n / 2) (by linarith)
  calc 1 + z ^ 2 / 2 = 1 + n / 2 * (z ^ 2 / n) := by
        rw [div_mul_div_comm, mul_comm n (z ^ 2), mul_div_mul_right _ _ hn0.ne']
    _ ≤ _ := h

/-- paper/paper.tex §2: `tr Y = ∑ (1 - m_i)/2 ≤ k + 3k/2 ≤ 5k/2` from `|m_i| ≤ 1`, at most `k`
disagreements of `a` with truth (`a_i = -1` in aligned coordinates) and `p - aᵀ m ≤ 3k`. -/
theorem sdp_trace_budget {p : ℕ} (m a : Fin p → ℝ) (k : ℝ) (hm : ∀ i, |m i| ≤ 1)
    (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hk : ((univ.filter fun i => a i = -1).card : ℝ) ≤ k)
    (hsdp : (p : ℝ) - ∑ i, a i * m i ≤ 3 * k) :
    ∑ i, (1 - m i) / 2 ≤ 5 * k / 2 := by
  have hterm : ∀ i, (1 - m i) / 2 ≤ (1 - a i * m i) / 2 + (if a i = -1 then 1 else 0) := by
    intro i
    have h := abs_le.mp (hm i)
    rcases ha i with h1 | h1
    · rw [ite_eq_right (by rw [h1]; norm_num), h1]
      linarith
    · rw [ite_eq_left h1, h1]
      linarith
  have hsum : ∑ i, ((1 - a i * m i) / 2 + (if a i = -1 then (1 : ℝ) else 0)) =
      ((p : ℝ) - ∑ i, a i * m i) / 2 + ((univ.filter fun i => a i = -1).card : ℝ) := by
    rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_boole]
    simp
  calc ∑ i, (1 - m i) / 2 ≤ ∑ i, ((1 - a i * m i) / 2 + (if a i = -1 then (1 : ℝ) else 0)) :=
        sum_le_sum fun i _ => hterm i
    _ = ((p : ℝ) - ∑ i, a i * m i) / 2 + ((univ.filter fun i => a i = -1).card : ℝ) := hsum
    _ ≤ 5 * k / 2 := by linarith

/-- paper/paper.tex §3: the Wishart powers `a_i = 2i + 2` sum to `l(l + 3)`. -/
theorem wishart_power_sum (l : ℕ) : ∑ i ∈ Icc 1 l, (2 * i + 2) = l * (l + 3) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    ring

/-- paper/paper.tex §6 (and cubic §5 with `P'`): deterministic cluster forcing. If the diagonal of `M`
splits as `λ q_i² + e_i` (unit `q`, `‖diag M_⊥‖ ≤ τ`), the diagonal is nonnegative outside the
low window `I`, and every weight outside `I` is at least `σ`, then
`σ² (tr M - λ - √|I| τ) ≤ ∑_{i∉I} s_i² M_ii`. With `|I| = ⌈n^0.55⌉`, `τ < n^-0.30`,
`tr M - λ ≥ c₁/4` and (8) this forces `s_{|I|+1} ≤ C u/√n`. -/
theorem cluster_forcing {p : ℕ} (I : Finset (Fin p)) (m q e s : Fin p → ℝ) (lam τ σ E : ℝ)
    (hdec : ∀ i, m i = lam * q i ^ 2 + e i) (hq : ∑ i, q i ^ 2 ≤ 1) (hlam : 0 ≤ lam)
    (he : ∑ i, e i ^ 2 ≤ τ ^ 2) (hτ : 0 ≤ τ)
    (hpos : ∀ i ∉ I, 0 ≤ m i) (hσ : 0 ≤ σ) (hs : ∀ i ∉ I, σ ≤ s i)
    (hE : ∑ i ∈ univ \ I, s i ^ 2 * m i ≤ E) :
    σ ^ 2 * (∑ i, m i - lam - √(I.card : ℝ) * τ) ≤ E := by
  have hqI : ∑ i ∈ I, q i ^ 2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => sq_nonneg _).trans hq
  have heI : ∑ i ∈ I, e i ≤ √(I.card : ℝ) * τ := by
    have hcs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) e
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    have he' : ∑ i ∈ I, e i ^ 2 ≤ τ ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => sq_nonneg _).trans he
    have h1 : (∑ i ∈ I, e i) ^ 2 ≤ (√(I.card : ℝ) * τ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))
    have h0 : 0 ≤ √(I.card : ℝ) * τ := by positivity
    nlinarith
  have hmI : ∑ i ∈ I, m i ≤ lam + √(I.card : ℝ) * τ := by
    rw [sum_congr rfl fun i _ => hdec i, sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hqI hlam]
  have hout : σ ^ 2 * ∑ i ∈ univ \ I, m i ≤ E := by
    rw [mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans hE
    have hi' : i ∉ I := (mem_sdiff.mp hi).2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ (hs i hi') 2) (hpos i hi')
  have hsplit := sum_sdiff (f := m) (subset_univ I)
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hle : ∑ i, m i - lam - √(I.card : ℝ) * τ ≤ ∑ i ∈ univ \ I, m i := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hle hσ2]

end MimoAllSNR.AuditLemmas
