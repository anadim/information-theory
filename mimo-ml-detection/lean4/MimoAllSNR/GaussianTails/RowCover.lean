import MimoAllSNR.GaussianTails.Scale
import MimoAllSNR.GaussianTails.Entropy
import MimoAllSNR.ShrinkingRelaxation.Embedding

/-! The shifted-witness test on independent Gaussian rows. Separate the
one-row interval problem from the deterministic matrix covering problem.
The vector net and the choice of scale are not inputs to either. -/

noncomputable section

open Filter Finset Matrix MeasureTheory Real
open ProbabilityTheory (stdGaussian)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.RowCover

open Penalty Scale
open Tail (Mat)
open Tail.Shifted (form rowTest weightedSq)

variable {n m p k : ℕ} {c L q u T η D w : ℝ}

def test (b : Vec m) (M : Mat m m) (z : Vec m) := form M z - ⟪b, z⟫

def interval (b : Vec m) (M : Mat m m) (w : ℝ) :=
  (stdGaussian (Vec m)).real {z | |test b M z| ≤ w}

/-- Only the two zero-centred estimates (small) and (flat) for one
Gaussian row. A leading signed eigencomponent suffices for `spike`. -/
def Intervals (n : ℕ) (c L : ℝ) : Prop :=
  ∀ m ≤ n, ∀ (b : Vec m) (M : Mat m m), 1 / 256 ≤ ‖b‖ → ‖b‖ ≤ 321 →
    M.IsHermitian → ‖M‖ ≤ 7169 → ∀ w : ℝ, exp (-(n : ℝ) ^ 6) ≤ w → w < 1 →
    (∀ v, -(4096 * (w + (n : ℝ)⁻¹)) * ‖v‖ ^ 2 ≤ form M v) →
    ∃ (a : ℝ) (v : Fin m → ℝ),
      interval b M w * √(‖M - spike a v‖ + w) ≤ L * w ∧
      (|(M - spike a v).trace| ≤ c → interval b M w ≤ L * w)

def QuadraticIntervals : Prop :=
  ∃ c L : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ L ∧ ∀ᶠ n in atTop, Intervals n c L

structure Parts (p k : ℕ) (s : ℕ → ℝ) (u : ℝ) (P N : Mat m m) : Prop where
  pos : P.PosSemidef
  neg : N.PosSemidef
  trace : (P + N).trace ≤ 7168 * √k / √p
  weighted : ∑ i : Fin m, s i ^ 2 * (P + N) i i ≤ 4480 * u ^ 2 / (√p * √k)
  shift : ∀ v, form N v ≤ 1024 * √k / (√p * (p + 1)) * ‖v‖ ^ 2

def matrixBudget (H : Fin n → Vec p) :=
  exp 4 ^ p * weight (fun i => beta i - 1) H

def meshWidth (η u T : ℝ) := η * u * √T

/-- The deterministic part of (netrequirements), with one power of each
penalty already reserved for the vector. The set is fixed *before* `G`.
Only the choice of representative may use the rows. -/
def Covers (H : Fin n → Vec p) (k : ℕ) (η u T : ℝ) (S : Finset (Mat m m)) : Prop :=
  (S.card : ℝ) ≤ matrixBudget H ∧
    ∀ G : Fin p → Vec m, (∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖) →
      ∀ P N : Mat m m, Parts p k (spectrum H) u P N → (T = 1 ∨ close (P - N) T) →
      ∃ M ∈ S, M.IsHermitian ∧ ‖P - N - M‖ ≤ meshWidth η u T ∧
        |(P - N - M).trace| ≤ meshWidth η u T ∧
        ∑ i, |form (P - N - M) (G i)| ≤ p * meshWidth η u T

def MatrixNets : Prop :=
  ∀ q η : ℝ, 0 < q → 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    ∀ p, p + 3 = n → ∀ H : Fin n → Vec p, 0 < gain H 0 →
    ∀ k, 0 < k → k ≤ p → ∀ u : ℝ, 0 < u → u ≤ a →
    ∀ T : ℝ, floorT n ≤ T → T ≤ 1 → (T = 1 ∨ large q p k) →
    ∃ S : Finset (Mat (p / 100) (p / 100)), Covers H k η u T S

private theorem form_sub (A B : Mat m m) (z : Vec m) :
    form (A - B) z = form A z - form B z := by
  rw [form, sub_mulVec, dotProduct_sub]; rfl

theorem form_bound (M : Mat m m) (z : Vec m) : |form M z| ≤ ‖M‖ * ‖z‖ ^ 2 := by
  let y : Vec m := WithLp.toLp 2 (M *ᵥ z.ofLp)
  have h : ‖y‖ ≤ ‖M‖ * ‖z‖ := by
    unfold y
    rw [← frobenius_norm_replicateCol (ι := Unit), replicateCol_mulVec]
    simpa only [frobenius_norm_replicateCol, WithLp.toLp_ofLp] using
      frobenius_norm_mul M (replicateCol Unit z.ofLp)
  have he : form M z = ⟪y, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  rw [he, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem shift_cost (hp : 3 ≤ p) (hd : p + 3 = n) (hk : k ≤ p) :
    1024 * √k / (√p * (p + 1)) ≤ 4096 * (n : ℝ)⁻¹ := by
  have hn : 0 < n := by omega
  have hp₀ : 0 < p := by omega
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (n : ℝ) ≤ 2 * p := by exact_mod_cast (show n ≤ 2 * p by omega)
  have hs := mul_le_mul (sqrt_le_sqrt (Nat.cast_le.mpr hk)) he (by positivity) (by positivity)
  linarith only [hs, sqrt_nonneg (p : ℝ), show 0 ≤ √p * p by positivity]

private theorem matrix_bounds (hp : 3 ≤ p) (hd : p + 3 = n) (hk : k ≤ p)
    {s : ℕ → ℝ} {P N M : Mat m m} (h : Parts p k s u P N)
    (hw : w < 1) (he : ‖P - N - M‖ ≤ w) :
    ‖M‖ ≤ 7169 ∧ ∀ v, -(4096 * (w + (n : ℝ)⁻¹)) * ‖v‖ ^ 2 ≤ form M v := by
  have hp₀ : (0 : ℝ) < p := by positivity
  constructor
  · have ht : (P + N).trace ≤ 7168 := h.trace.trans ((div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hk)) (by norm_num)))
    have hn := norm_sub_norm_le M (P - N)
    rw [norm_sub_rev M (P - N)] at hn
    linarith only [hn, norm_diff h.pos h.neg, he, ht, hw]
  intro v
  have h₁ := (le_abs_self _).trans ((form_bound (P - N - M) v).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  rw [form_sub, form_sub] at h₁
  have h₂ := (h.shift v).trans (mul_le_mul_of_nonneg_right (shift_cost hp hd hk) (sq_nonneg _))
  have h₃ : 0 ≤ form P v := by
    simpa only [form, star_trivial] using h.pos.dotProduct_mulVec_nonneg v.ofLp
  linarith only [h₁, h₂, h₃, mul_nonneg ((norm_nonneg _).trans he) (sq_nonneg ‖v‖)]

private theorem trace_transfer {M A : Mat m m} (ht : precise c A T)
    (he : ‖A - M‖ ≤ w) (he' : |(A - M).trace| ≤ c / 2)
    (a : ℝ) (v : Fin m → ℝ) (hr : ‖M - spike a v‖ + w < c / 16 * T) :
    |(M - spike a v).trace| ≤ c := by
  have h₁ := norm_add_le (A - M) (M - spike a v)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := ht a v (by linarith only [h₁, he, hr])
  rw [show M - spike a v = A - spike a v - (A - M) by abel, trace_sub]
  exact (abs_sub _ _).trans ((add_le_add h₂ he').trans_eq (by ring))

def rowCost (c L : ℝ) := exp 1 * (5 * (18 * L / √(c / 16)))

theorem rowCost_pos (hc : 0 < c) (hL : 1 ≤ L) : 0 < rowCost c L := by
  have := zero_lt_one.trans_le hL
  unfold rowCost
  positivity

structure Center (p k : ℕ) (s : ℕ → ℝ) (c η u T : ℝ) (b : Vec m) (M : Mat m m) :
    Prop where
  lower : 1 / 256 ≤ ‖b‖
  upper : ‖b‖ ≤ 321
  symm : M.IsHermitian
  approx : ∃ P N, Parts p k s u P N ∧ precise c (P - N) T ∧
    ‖P - N - M‖ ≤ meshWidth η u T ∧ |(P - N - M).trace| ≤ meshWidth η u T

private theorem interval_le (hc : 0 < c) (hc' : c ≤ 1) (hL : 1 ≤ L)
    (hI : Intervals n c L) (hm : m ≤ n) (hp : 3 ≤ p) (hd : p + 3 = n) (hk : k ≤ p)
    (hT : 0 < T) (hT' : T ≤ 1) {s : ℕ → ℝ} {b : Vec m} {M : Mat m m}
    (hb : Center p k s c η u T b M) (he : meshWidth η u T ≤ c / 2)
    (hw : exp (-(n : ℝ) ^ 6) ≤ w) (hw' : meshWidth η u T ≤ w) :
    interval b M w ≤ L * w / √(c / 16 * T) := by
  have hw₀ := (exp_pos _).trans_le hw
  have hL₀ := zero_lt_one.trans_le hL
  have hd₁ : √(c / 16 * T) ≤ 1 :=
    Real.sqrt_le_one.mpr ((mul_le_of_le_one_right (by positivity) hT').trans (by linarith))
  rw [le_div_iff₀ (by positivity)]
  rcases lt_or_ge w 1 with hw₁ | hw₁
  · obtain ⟨P, N, h, hpr, herr, htr⟩ := hb.approx
    obtain ⟨hnorm, hsign⟩ := matrix_bounds hp hd hk h hw₁ (herr.trans hw')
    obtain ⟨a, v, hrough, hflat⟩ := hI m hm b M hb.lower hb.upper hb.symm hnorm w hw hw₁ hsign
    rcases le_or_gt (c / 16 * T) (‖M - spike a v‖ + w) with hτ | hτ
    · exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hτ) measureReal_nonneg).trans hrough
    exact (mul_le_of_le_one_right measureReal_nonneg hd₁).trans
      (hflat (trace_transfer hpr (herr.trans hw') (htr.trans he) a v hτ))
  exact ((mul_le_of_le_one_right measureReal_nonneg hd₁).trans measureReal_le_one).trans
    (one_le_mul_of_one_le_of_one_le hL hw₁)

def width (D η u T : ℝ) := 18 * D * meshWidth η u T

/-- (perpoint). Larger integer multiples of the interval use the same
prefactor, even when the enlarged interval passes radius one. -/
theorem per_point (hc : 0 < c) (hc' : c ≤ 1) (hL : 1 ≤ L)
    (hI : Intervals n c L) (hm : m ≤ n) (hp : 3 ≤ p) (hd : p + 3 = n) (hk : k ≤ p)
    (hT : 0 < T) (hT' : T ≤ 1) (hη : 0 < η) (hu : 0 < u) (hD : 1 ≤ D)
    {s : ℕ → ℝ} {b : Vec m} {M : Mat m m} (hb : Center p k s c η u T b M)
    (he : meshWidth η u T ≤ c / 2) (hw : exp (-(n : ℝ) ^ 6) ≤ width D η u T) :
    (rows p m).real {G | ∑ i, |test b M (G i)| ≤ p * width D η u T} ≤
      (rowCost c L * η * u * D) ^ p := by
  have hL₀ := zero_lt_one.trans_le hL
  have hD₀ := zero_lt_one.trans_le hD
  have hw₀ := (exp_pos _).trans_le hw
  have hf : Measurable (test b M) := by unfold test form; fun_prop
  let r := 18 * L / √(c / 16) * η * u * D
  refine (empirical_smallBall p hf hw₀ (by unfold r; positivity : 0 < r) ?_).trans_eq ?_
  · intro i
    have hi : width D η u T ≤ (i + 1 : ℝ) * width D η u T :=
      le_mul_of_one_le_left hw₀.le (by simp)
    have hw' : meshWidth η u T ≤ width D η u T :=
      le_mul_of_one_le_left (by unfold meshWidth; positivity) (by linarith only [hD])
    refine (interval_le hc hc' hL hI hm hp hd hk hT hT' hb he
      (hw.trans hi) (hw'.trans hi)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    unfold width meshWidth r
    field_simp
  · congr 1
    unfold r rowCost
    ring

private def slice (m : ℕ) (H : Fin n → Vec p) (k : ℕ) (c D u T : ℝ) :
    Set (Fin p → Vec m) :=
  {G | (∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖) ∧
    (T = 1 ∨ large (c / 65536) p k) ∧
    ∃ (b : Vec m) (P N : Mat m m), 1 / 128 ≤ ‖b‖ ∧ ‖b‖ ≤ 320 ∧
      weightedSq (spectrum H) b ≤ 65536 * u ^ 2 / k ∧
      Parts p k (spectrum H) u P N ∧ precise c (P - N) T ∧ (T = 1 ∨ close (P - N) T) ∧
      ∑ i, |test b (P - N) (G i)| ≤ p * (256 * D * u / √k)}

private theorem to_slices (hp : 3 ≤ p) (hd : p + 3 = n) (H : Fin n → Vec p)
    (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 < u)
    (hs : clusterCost (c / 65536) c * u <
      (channel H).toLinearMap.singularValues (p - clusterIndex n)) :
    rowTest p m k (spectrum H) D u ⊆ ⋃ T ∈ scales n, slice m H k c D u T := by
  rintro G ⟨hG, b, P, N, hP, hN, hl, hh, hb, ht, he, hneg, htest⟩
  obtain ⟨T, hT, hpr, hr⟩ := choose_scale hp hd H hP hN hc hc' hu hs ht he
  exact Set.mem_iUnion₂.mpr ⟨T, hT, hG, hr.imp_right And.left, b, P, N, hl, hh, hb,
    ⟨hP, hN, ht, he, hneg⟩, hpr, hr.imp_right And.right, htest⟩

theorem test_error (G : Fin p → Vec m) (hG : ∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖)
    {A M : Mat m m} {b y : Vec m} {ε : ℝ} (hε : 0 < ε) (hD : 1 ≤ D)
    (ht : ∑ i, |test b A (G i)| ≤ p * (D * ε))
    (hb : ‖b - y‖ ≤ ε) (he : ∑ i, |form (A - M) (G i)| ≤ p * ε) :
    ∑ i, |test y M (G i)| ≤ p * (18 * D * ε) := by
  have hrow (z : Vec m) : |test y M z| ≤
      |test b A z| + |form (A - M) z| + |⟪b, z⟫ - ⟪y, z⟫| := by
    rw [show test y M z = test b A z - form (A - M) z + (⟪b, z⟫ - ⟪y, z⟫) by
      rw [form_sub, test, test]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  refine (sum_le_sum fun i _ => hrow (G i)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hv := (Entropy.linear_evaluations G hG b y).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num))
      (Nat.cast_nonneg p))
  refine (add_le_add (add_le_add ht he) hv).trans ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right hD hε.le])
    (Nat.cast_nonneg p)

def enough (k : ℕ) (η T : ℝ) := 256 ≤ min 1 gamma * η * (√k * √T)

private theorem vector_radius (hk : 0 < k) (hu : 0 < u) (h : enough k η T) :
    256 * u / √k ≤ meshWidth η u T ∧ 256 * u / √k ≤ gamma * meshWidth η u T := by
  have h₁ : 256 * u / √k ≤ min 1 gamma * meshWidth η u T := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h hu.le).trans_eq (by unfold meshWidth; ring)
  have he : 0 ≤ meshWidth η u T :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 256 * u / √k).trans h₁)
      (lt_min zero_lt_one gamma_pos)
  exact ⟨h₁.trans (mul_le_of_le_one_left he (min_le_left _ _)),
    h₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) he)⟩

private theorem vector_mem {H : Fin n → Vec p} (hk : 0 < k) (hu : 0 < u)
    {b : Vec m} (hb : weightedSq (spectrum H) b ≤ 65536 * u ^ 2 / k) :
    ‖Box.mult (fun i : Fin m => spectrum H i) b‖ ≤ 256 * u / √k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [Box.mult_apply, weightedSq, show (256 : ℝ) ^ 2 = 65536 by norm_num] using hb

private theorem center_norm {b y : Vec m} {ε : ℝ} (hl : 1 / 128 ≤ ‖b‖) (hh : ‖b‖ ≤ 320)
    (hb : ‖b - y‖ ≤ ε) (he : ε ≤ 1 / 256) : 1 / 256 ≤ ‖y‖ ∧ ‖y‖ ≤ 321 := by
  have h := norm_sub_norm_le y b
  rw [norm_sub_rev] at h
  constructor <;> linarith only [hl, hh, hb, he, h, norm_sub_norm_le b y]

private theorem split_weight (H : Fin n → Vec p) :
    weight (fun _ => 1) H * weight (fun i => beta i - 1) H = weight beta H := by
  rw [weight, weight, ← prod_mul_distrib, weight]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le (factor_one_le H i)),
    show 1 + (beta i - 1) = beta i by ring]

def coverCost (c L : ℝ) := 4 * exp 2 * exp 4 * rowCost c L

theorem coverCost_pos (hc : 0 < c) (hL : 1 ≤ L) : 0 < coverCost c L := by
  have := rowCost_pos hc hL
  unfold coverCost
  positivity

private theorem count_centers (H : Fin n → Vec p) {S : Finset (Mat m m)} {V : Finset (Vec m)}
    (hS : (S.card : ℝ) ≤ matrixBudget H)
    (hV : (V.card : ℝ) ≤ (4 * exp 2) ^ p * weight (fun _ => 1) H)
    {U : Finset (Vec m × Mat m m)} (hU : U.card ≤ (V ×ˢ S).card)
    (hc : 0 < c) (hL : 1 ≤ L) (hη : 0 < η) (hu : 0 < u) (hD : 1 ≤ D) :
    (U.card : ℝ) * (rowCost c L * η * u * D) ^ p ≤
      (coverCost c L * η * u * D) ^ p * weight beta H := by
  have hD₀ := zero_lt_one.trans_le hD
  have hr := rowCost_pos hc hL
  rw [card_product] at hU
  have hU' : (U.card : ℝ) ≤ V.card * (S.card : ℝ) := by exact_mod_cast hU
  refine (mul_le_mul_of_nonneg_right (hU'.trans
    (mul_le_mul hV hS (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hV)))
    (by positivity : 0 ≤ (rowCost c L * η * u * D) ^ p)).trans_eq ?_
  unfold matrixBudget coverCost
  rw [← split_weight H]
  simp only [mul_pow]
  ring

private theorem slice_bound (hc : 0 < c) (hc' : c ≤ 1) (hL : 1 ≤ L)
    (hI : Intervals n c L) (hp : 3 ≤ p) (hd : p + 3 = n) (hm : m ≤ p)
    (H : Fin n → Vec p) (hg : 0 < gain H 0) (hk : 0 < k) (hkp : k ≤ p)
    (hu : 0 < u) (hD : 1 ≤ D) (hT : 0 < T) (hT' : T ≤ 1)
    (hη : 0 < η) (he : meshWidth η u T ≤ min (1 / 256) (c / 2))
    (hw : exp (-(n : ℝ) ^ 6) ≤ width D η u T) (hen : enough k η T)
    {S : Finset (Mat m m)} (hS : Covers H k η u T S) :
    (rows p m).real (slice m H k c D u T) ≤
      (coverCost c L * η * u * D) ^ p * weight beta H := by
  classical
  let ε := meshWidth η u T
  have hε : 0 < ε := by unfold ε meshWidth; positivity
  obtain ⟨hr, hr'⟩ := vector_radius hk hu hen
  obtain ⟨V, hV, _, hv⟩ := Entropy.vector_net hd hp hm hg (s := fun i => spectrum H i)
    (fun i => spectrum_eq (by omega) H i) (by positivity : 0 < 256 * u / √k) hε hr'
  let U := (V ×ˢ S).filter fun z => Center p k (spectrum H) c η u T z.1 z.2
  let E := fun z : Vec m × Mat m m =>
    {G : Fin p → Vec m | ∑ i, |test z.1 z.2 (G i)| ≤ p * width D η u T}
  have hsub : slice m H k c D u T ⊆ ⋃ z ∈ U, E z := by
    rintro G ⟨hG, _, b, P, N, hl, hh, hb, hparts, hpr, hcl, ht⟩
    obtain ⟨y, hy, hby⟩ := hv b (vector_mem hk hu hb)
    obtain ⟨M, hM, hs, hnorm, htr, hrow⟩ := hS.2 G hG P N hparts hcl
    obtain ⟨hlo, hhi⟩ := center_norm hl hh hby (le_min_iff.mp he).1
    have hmem : (y, M) ∈ U := mem_filter.mpr ⟨mem_product.mpr ⟨hy, hM⟩,
      hlo, hhi, hs, P, N, hparts, hpr, hnorm, htr⟩
    refine Set.mem_iUnion₂.mpr ⟨(y, M), hmem, test_error G hG hε hD ?_ hby hrow⟩
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p))
    rw [show 256 * D * u / √k = D * (256 * u / √k) by ring]
    exact mul_le_mul_of_nonneg_left hr (zero_le_one.trans hD)
  have hpoint (z) (hz : z ∈ U) : (rows p m).real (E z) ≤ (rowCost c L * η * u * D) ^ p :=
    per_point hc hc' hL hI (by omega) hp hd hkp hT hT' hη hu hD
      (mem_filter.mp hz).2 (le_min_iff.mp he).2 hw
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le U E).trans
    ((sum_le_sum hpoint).trans ?_))
  rw [sum_const, nsmul_eq_mul]
  exact count_centers H hS.1 hV (card_filter_le _ _) hc hL hη hu hD

/-- The whole Gaussian row event, before integrating over the channel.
The sole dimension factor outside the exponential is the size of the grid. -/
theorem rows_bound (hc : 0 < c) (hc' : c ≤ 1) (hL : 1 ≤ L) (hI : Intervals n c L)
    (hp : 3 ≤ p) (hd : p + 3 = n) (hm : m ≤ p)
    (H : Fin n → Vec p) (hg : 0 < gain H 0) (hk : 0 < k) (hkp : k ≤ p)
    (hu : 0 < u) (hu' : u ≤ 1) (hD : 1 ≤ D)
    (hs : clusterCost (c / 65536) c * u <
      (channel H).toLinearMap.singularValues (p - clusterIndex n))
    (hη : 0 < η) (hη' : η ≤ min (1 / 256) (c / 2))
    (hw : ∀ T ∈ scales n, exp (-(n : ℝ) ^ 6) ≤ width D η u T)
    (hnet : ∀ T ∈ scales n, T = 1 ∨ large (c / 65536) p k →
      enough k η T ∧ ∃ S : Finset (Mat m m), Covers H k η u T S) :
    (rows p m).real (rowTest p m k (spectrum H) D u) ≤
      (n + 1 : ℝ) * ((coverCost c L * η * u * D) ^ p * weight beta H) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hcost := coverCost_pos hc hL
  have hpos : 0 ≤ (coverCost c L * η * u * D) ^ p * weight beta H :=
    mul_nonneg (by positivity) (weight_nonneg _ _)
  have hf (T) (hT : T ∈ scales n) : (rows p m).real (slice m H k c D u T) ≤
      (coverCost c L * η * u * D) ^ p * weight beta H := by
    by_cases hr : T = 1 ∨ large (c / 65536) p k
    · obtain ⟨hen, S, hS⟩ := hnet T hT hr
      obtain ⟨ht, ht', _⟩ := scale_bounds (by omega) hT
      refine slice_bound hc hc' hL hI hp hd hm H hg hk hkp hu hD ht ht' hη
        (le_trans ?_ hη') (hw T hT) hen hS
      exact (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr ht')).trans
        (mul_le_of_le_one_right hη.le hu')
    rw [show slice m H k c D u T = ∅ from Set.eq_empty_of_forall_notMem
      (fun _ h => hr h.2.1), measureReal_empty]
    exact hpos
  refine (measureReal_mono (to_slices hp hd H hc hc' hu hs) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (scales n) (slice m H k c D u)).trans
      ((sum_le_sum hf).trans ?_))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_scales n) hpos

end MimoAllSNR.GaussianTails.RowCover
