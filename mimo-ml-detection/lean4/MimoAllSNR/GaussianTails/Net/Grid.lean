import MimoAllSNR.GaussianTails.Net.Accuracy

/-! Unbiased rounding and lattice count. Instead of comparing volumes
of cells, majorize the reachable codes by a product of geometric weights.
The ellipsoid constraint pays for the reciprocal weight of every code. -/

noncomputable section

open Finset Real

namespace MimoAllSNR.GaussianTails.RowCover.Net.Grid

open Tail (euclid)

abbrev Digit := Bool × ℕ

def decode (z : Digit) : ℝ := if z.1 then (z.2 : ℝ) else -(z.2 : ℝ)

def digit (x : ℝ) (b : Bool) : Digit :=
  if x = 0 then (true, 0) else (decide (0 ≤ x), ⌊|x|⌋₊ + if b then 1 else 0)

def coin (x : ℝ) : Law Bool where
  mass b := if b then |x| - ⌊|x|⌋₊ else 1 - (|x| - ⌊|x|⌋₊)
  nonneg b := by
    split
    · exact sub_nonneg.mpr (Nat.floor_le (abs_nonneg _))
    linarith only [Nat.lt_floor_add_one |x|]
  total := by simp

def err (x : ℝ) (b : Bool) := x - decode (digit x b)

theorem unbiased (x : ℝ) : (coin x).avg (err x) = 0 := by
  by_cases hx : x = 0
  · simp [hx, Law.avg, coin, err, decode, digit]
  rcases le_or_gt 0 x with h | h
  · simp [Law.avg, coin, err, decode, digit, hx, h, abs_of_nonneg h]
    ring
  simp [Law.avg, coin, err, decode, digit, hx, h.not_ge, abs_of_neg h]
  ring

theorem err_bound (x : ℝ) (b : Bool) : |err x b| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, err, decode, digit]
  have hl := Nat.floor_le (abs_nonneg x)
  have hu := Nat.lt_floor_add_one |x|
  rw [abs_le]
  rcases le_or_gt 0 x with h | h
  · cases b <;> simp [err, decode, digit, hx, h, abs_of_nonneg h] at hl hu ⊢ <;> constructor <;> linarith
  cases b <;> simp [err, decode, digit, hx, h.not_ge, abs_of_neg h] at hl hu ⊢ <;> constructor <;> linarith

theorem down (x : ℝ) : |decode (digit x false)| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx, decode, digit]
  have h := Nat.floor_le (abs_nonneg x)
  simp only [decode, digit, ite_eq_right hx, Bool.false_eq_true, ↓reduceIte, add_zero]
  split <;> simpa using h

private theorem size (x : ℝ) (b : Bool) : ((digit x b).2 : ℝ) ≤ |x| + 1 := by
  by_cases hx : x = 0
  · simp [hx, digit]
  cases b <;> simp [digit, hx] <;> linarith [Nat.floor_le (abs_nonneg x)]

def alphabet (a : ℝ) := (univ : Finset Bool) ×ˢ range (⌊a⌋₊ + 1)

theorem mem_alphabet {z : Digit} {a : ℝ} (h : (z.2 : ℝ) ≤ a) : z ∈ alphabet a :=
  mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))⟩

private theorem cardinal {a : ℝ} (ha : 1 ≤ a) : ((alphabet a).card : ℝ) ≤ 4 * a := by
  simp only [alphabet, card_product, card_univ, Fintype.card_bool, card_range, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [Nat.floor_le (zero_le_one.trans ha), ha]

private theorem geom {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    ∑ i ∈ range N, exp (-(i : ℝ) / a) ≤ 2 * a := by
  have ha₀ := zero_lt_one.trans_le ha
  let q := exp (-a⁻¹)
  have hq : q < 1 := exp_lt_one_iff.mpr (by simp [ha₀])
  have he : q * (1 + a⁻¹) ≤ 1 := by
    unfold q
    rw [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
    exact Real.add_one_le_exp _
  have h (i : ℕ) : exp (-(i : ℝ) / a) = q ^ i := by
    rw [show -(i : ℝ) / a = (i : ℝ) * -a⁻¹ by ring, Real.exp_nat_mul]
  simp_rw [h]
  rw [← Nat.Ico_zero_eq_range]
  refine (geom_sum_Ico_le_of_lt_one (exp_pos _).le hq).trans ?_
  rw [pow_zero, div_le_iff₀ (sub_pos.mpr hq)]
  have hb := mul_le_mul_of_nonneg_right he ha₀.le
  rw [mul_assoc, add_mul, inv_mul_cancel₀ ha₀.ne', one_mul] at hb
  nlinarith only [ha, hq, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hq.le)]

private theorem weighted_card {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    ∑ z ∈ alphabet b, exp (-(z.2 : ℝ) / a) ≤ 4 * a := by
  rw [alphabet, sum_product]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [geom ha (⌊b⌋₊ + 1)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι} {a x : ι → ℝ} {R : ℝ}

def codes (I : Finset ι) (a : ι → ℝ) : Finset (ι → Digit) :=
  Fintype.piFinset fun i => if i ∈ I then alphabet (a i) else {(true, 0)}

theorem codes_card (ha : ∀ i ∈ I, 1 ≤ a i) :
    ((codes I a).card : ℝ) ≤ ∏ i ∈ I, 4 * a i := by
  rw [codes, Fintype.card_piFinset, Nat.cast_prod, ← Fintype.prod_ite_mem I]
  apply prod_le_prod₀
  · intros; positivity
  intro i _
  split
  next hi => exact cardinal (ha i hi)
  simp

def lattice (I : Finset ι) (a : ι → ℝ) (R : ℝ) :=
  (codes I fun i => (R + 1) * a i).filter fun z => ∑ i, (z i).2 / a i ≤ 3 * R ^ 2

theorem lattice_card (ha : ∀ i ∈ I, 1 ≤ a i) (R : ℝ) :
    ((lattice I a R).card : ℝ) ≤ exp (3 * R ^ 2) * ∏ i ∈ I, 4 * a i := by
  let w := fun (i : ι) (z : Digit) => exp (-(z.2 : ℝ) / a i)
  have h (z) (hz : z ∈ lattice I a R) : exp (-(3 * R ^ 2)) ≤ ∏ i, w i (z i) := by
    simp only [w, ← Real.exp_sum, neg_div, sum_neg_distrib, exp_le_exp, neg_le_neg_iff]
    exact (mem_filter.mp hz).2
  have hb := (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le))
  rw [sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (exp_pos _),
    codes, ← prod_univ_sum] at hb
  rw [← Fintype.prod_ite_mem]
  refine hb.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) ?_) (exp_pos _).le)
  intro i _
  split
  next hi => exact weighted_card (ha i hi) _
  simp [w]

theorem digit_mem (ha : ∀ i ∈ I, 1 ≤ a i) (hR : 0 < R) (hi : (I.card : ℝ) ≤ R ^ 2)
    (hs : ∀ i ∉ I, x i = 0) (hx : ∑ i, (x i / a i) ^ 2 ≤ R ^ 2) (b : ι → Bool) :
    (fun i => digit (x i) (b i)) ∈ lattice I a R := by
  have ht (i) (hi : i ∈ I) : 0 < a i := zero_lt_one.trans_le (ha i hi)
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i
    split
    next h =>
      have hd : |x i / a i| ≤ R := le_of_sq_le_sq (by
        rw [sq_abs]
        exact (single_le_sum (f := fun j => (x j / a j) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ _)).trans hx) hR.le
      rw [abs_div, abs_of_pos (ht i h), div_le_iff₀ (ht i h)] at hd
      exact mem_alphabet ((size _ _).trans (by linarith only [hd, ha i h]))
    next h => simp [hs i h, digit]
  · have hb (i) (h : i ∈ I) :
        ((digit (x i) (b i)).2 : ℝ) / a i ≤ 2 + (x i / a i) ^ 2 := by
      have hm : |x i / a i| ≤ 1 + (x i / a i) ^ 2 := by
        nlinarith [sq_nonneg (|x i / a i| - 1), sq_abs (x i / a i)]
      rw [abs_div, abs_of_pos (ht i h)] at hm
      refine (div_le_div_of_nonneg_right (size _ _) (ht i h).le).trans ?_
      rw [add_div]
      linarith only [hm, (div_le_one (ht i h)).mpr (ha i h)]
    refine le_trans (sum_subset (subset_univ I) (fun i _ h => by simp [hs i h, digit])).symm.le ?_
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith only [hi, (sum_le_univ_sum_of_nonneg (s := I)
      (f := fun i => (x i / a i) ^ 2) (fun _ => sq_nonneg _)).trans hx]

variable {m : ℕ}

def vectors (I : Finset (Fin m)) (a : Col m) (d : ℝ) : Finset (Col m) :=
  (codes I a).image fun z i => d * decode (z i)

theorem vectors_card {I : Finset (Fin m)} {a : Col m} (ha : ∀ i ∈ I, 1 ≤ a i) (d : ℝ) :
    ((vectors I a d).card : ℝ) ≤ ∏ i ∈ I, 4 * a i :=
  (Nat.cast_le.mpr card_image_le).trans (codes_card ha)

theorem vector_mem {I : Finset (Fin m)} {a x : Col m} {d : ℝ} (hd : 0 < d)
    (hs : ∀ i ∉ I, x i = 0) (hx : ∀ i ∈ I, |x i| ≤ d * a i) :
    ∃ y ∈ vectors I a d, ‖euclid (x - y)‖ ≤ m * d ∧ ‖euclid y‖ ≤ ‖euclid x‖ := by
  let z := fun i => digit (x i / d) false
  let y := fun i => d * decode (z i)
  have hz : z ∈ codes I a := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    split
    next h =>
      have hb : |x i / d| ≤ a i := by rw [abs_div, abs_of_pos hd, div_le_iff₀' hd]; exact hx i h
      refine mem_alphabet ?_
      unfold z digit
      split
      · simp only [Nat.cast_zero]; exact (abs_nonneg _).trans hb
      simpa using (Nat.floor_le (abs_nonneg _)).trans hb
    next h => simp [z, hs i h, digit]
  refine ⟨y, mem_image_of_mem _ hz, ?_, ?_⟩
  · have h (i) : |x i - y i| ≤ d := by
      have h₁ := mul_le_mul_of_nonneg_left (err_bound (x i / d) false) hd.le
      rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_one, err, mul_sub, mul_div_cancel₀ _ hd.ne']
        at h₁
      exact h₁
    apply le_of_sq_le_sq _ (by positivity)
    rw [vec_sq]
    refine (sum_le_sum fun i _ => (sq_le_sq.mpr ((h i).trans (le_abs_self d)))).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m)
      (sq_nonneg d)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [vec_sq, vec_sq]
  refine sum_le_sum fun i _ => sq_le_sq.mpr ?_
  rw [show y i = _ from rfl, abs_mul, abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left (down _) hd.le).trans_eq ?_
  rw [abs_div, abs_of_pos hd, mul_div_cancel₀ _ hd.ne']

end MimoAllSNR.GaussianTails.RowCover.Net.Grid
