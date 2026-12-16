import Mathlib

/-! The finite line list and the eight true-pin reductions of `paper/paper.tex`, §1. -/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace MimoAllSNR.Tail

abbrev Word (p : ℕ) := Fin p → Bool
abbrev Vec (p : ℕ) := EuclideanSpace ℝ (Fin p)

variable {p n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def signal (x : Word p) : Vec p := WithLp.toLp 2 (fun i => sign (x i))

@[simp] theorem signal_apply (x : Word p) (i : Fin p) : signal x i = sign (x i) := rfl

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

def rounding (m : Fin p → ℝ) : Word p := fun i => decide (0 ≤ m i)

theorem measurable_rounding : Measurable (rounding (p := p)) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have h : (fun m : Fin p → ℝ => rounding m i) ⁻¹' {true} = {m | 0 ≤ m i} := by
    ext m
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  rw [h]
  exact measurableSet_le measurable_const (measurable_pi_apply i)

def crossing (z v : Vec p) (i : Fin p) : ℝ := -z i / v i

def beforeCrossings (z v : Vec p) : Word p := fun i =>
  if v i = 0 then decide (0 ≤ z i) else decide (v i < 0)

/-- At a simultaneous crossing take all signs on the right. Independently assigning
`+1` at every zero could generate extra words for slopes of opposite signs. -/
def atParameter (z v : Vec p) (a : ℝ) : Word p := fun i =>
  if v i = 0 then decide (0 ≤ z i)
  else if crossing z v i ≤ a then decide (0 < v i) else decide (v i < 0)

def sweep (z v : Vec p) : Finset (Word p) :=
  insert (beforeCrossings z v) (univ.image fun i => atParameter z v (crossing z v i))

theorem card_sweep (z v : Vec p) : (sweep z v).card ≤ p + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact card_image_le.trans (by simp)

theorem atParameter_mem (z v : Vec p) (a : ℝ) : atParameter z v a ∈ sweep z v := by
  let s := univ.filter fun i => crossing z v i ≤ a
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hm⟩ := exists_max_image s (crossing z v) hs
    refine mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
    funext i
    have h : crossing z v i ≤ crossing z v j ↔ crossing z v i ≤ a :=
      ⟨fun h => h.trans (mem_filter.mp hj).2, fun h => hm i (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    simp only [atParameter, h]
  · refine mem_insert.mpr (.inl ?_)
    funext i
    have hi : ¬crossing z v i ≤ a := fun h => hs ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simp [atParameter, beforeCrossings, hi]

/-- The finite enumeration contains exactly the right-continuous path. -/
theorem mem_sweep_iff (z v : Vec p) (x : Word p) :
    x ∈ sweep z v ↔ ∃ a, atParameter z v a = x := by
  constructor
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · refine ⟨-(∑ i, |crossing z v i|) - 1, ?_⟩
      funext i
      have hi := single_le_sum (f := fun j => |crossing z v j|)
        (fun j _ => abs_nonneg _) (mem_univ i)
      have h : ¬crossing z v i ≤ -(∑ j, |crossing z v j|) - 1 := by
        linarith [neg_le_abs (crossing z v i)]
      simp only [atParameter, ite_eq_right h, beforeCrossings]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact atParameter_mem z v a

private theorem atParameter_eq_of_no_negative_tie (z v : Vec p) (a : ℝ)
    (h : ∀ i, v i < 0 → crossing z v i ≠ a) :
    atParameter z v a = rounding (fun i => (z + a • v) i) := by
  funext i
  change atParameter z v a i = decide (0 ≤ z i + a * v i)
  rcases lt_trichotomy (v i) 0 with hv | hv | hv
  · have hi := h i hv
    rw [crossing, ne_eq, div_eq_iff hv.ne] at hi
    rcases lt_or_gt_of_ne hi with ht | ht
    · have h₁ : ¬a * v i ≤ -z i := ht.not_ge
      have h₂ : 0 ≤ z i + a * v i := by linarith
      simp [atParameter, crossing, hv.ne, hv, div_le_iff_of_neg hv, h₁, h₂]
    · have h₂ : ¬0 ≤ z i + a * v i := by linarith
      simp [atParameter, crossing, hv.ne, hv.not_gt, div_le_iff_of_neg hv, ht.le, h₂]
  · simp [atParameter, hv]
  · simp [atParameter, crossing, hv.ne', hv, hv.not_gt, div_le_iff₀ hv]
    constructor <;> intro <;> linarith

theorem atParameter_eq_rounding (z v : Vec p) (a : ℝ)
    (h : ∀ i, v i ≠ 0 → crossing z v i ≠ a) :
    atParameter z v a = rounding (fun i => (z + a • v) i) :=
  atParameter_eq_of_no_negative_tie z v a fun i hi => h i hi.ne

/-- All returned words are realized off the nonconstant coordinates' zero set. -/
theorem sweep_roundings (z v : Vec p) (x : Word p) :
    x ∈ sweep z v ↔ ∃ a : ℝ, (∀ i, v i ≠ 0 → crossing z v i ≠ a) ∧
      rounding (fun i => (z + a • v) i) = x := by
  rw [mem_sweep_iff]
  constructor
  · rintro ⟨a, rfl⟩
    let s := univ.filter fun i => a < crossing z v i
    have hb : ∃ b : ℝ, a < b ∧ ∀ i ∈ s, b < crossing z v i := by
      by_cases hs : s.Nonempty
      · obtain ⟨j, hj, hmin⟩ := exists_min_image s (crossing z v) hs
        obtain ⟨b, hab, hbj⟩ := exists_between (mem_filter.mp hj).2
        exact ⟨b, hab, fun i hi => hbj.trans_le (hmin i hi)⟩
      · exact ⟨a + 1, by linarith, fun i hi => (hs ⟨i, hi⟩).elim⟩
    obtain ⟨b, hab, hmin⟩ := hb
    have h (i : Fin p) (hi : a < crossing z v i) :=
      hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hr : ∀ i, v i ≠ 0 → crossing z v i ≠ b := by
      intro i _ he
      exact (h i (hab.trans_eq he.symm)).ne he.symm
    refine ⟨b, hr, ?_⟩
    rw [← atParameter_eq_rounding z v b hr]
    funext i
    have hi : crossing z v i ≤ b ↔ crossing z v i ≤ a :=
      ⟨fun he => le_of_not_gt (fun hh => (h i hh).not_ge he), fun he => he.trans hab.le⟩
    simp only [atParameter, hi]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, atParameter_eq_rounding z v a ha⟩

theorem mem_sweep_of_close (x : Word p) (z v : Vec p) (a : ℝ)
    (h : ‖z + a • v - signal x‖ < 1) : x ∈ sweep z v := by
  suffices atParameter z v a = x from this ▸ atParameter_mem z v a
  funext i
  have hi := (PiLp.norm_apply_le (z + a • v - signal x) i).trans_lt h
  change ‖z i + a * v i - sign (x i)‖ < 1 at hi
  rw [Real.norm_eq_abs, abs_lt] at hi
  rcases lt_trichotomy (v i) 0 with hv | hv | hv
  · cases hx : x i <;>
      simp [hx, sign, atParameter, crossing, hv.ne, hv, hv.not_gt, div_le_iff_of_neg hv] at hi ⊢ <;>
      linarith
  · cases hx : x i <;> simp [hx, sign, atParameter, hv] at hi ⊢ <;> linarith
  · cases hx : x i <;>
      simp [hx, sign, atParameter, crossing, hv.ne', hv, hv.not_gt, div_le_iff₀ hv] at hi ⊢ <;>
      linarith

/-- With the hard decision `0 ↦ +1`, simultaneous crossings of opposite
slopes can give an additional word exactly at a tie. Charge the tie to a
positive slope and the right limit to a negative slope, still one per index. -/
def signSweep (z v : Vec p) : Finset (Word p) :=
  insert (beforeCrossings z v) (univ.image fun i =>
    if 0 < v i then rounding (fun j => (z + crossing z v i • v) j)
    else atParameter z v (crossing z v i))

theorem card_signSweep (z v : Vec p) : (signSweep z v).card ≤ p + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)

theorem sweep_subset_signSweep (z v : Vec p) : sweep z v ⊆ signSweep z v := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_self _ _
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  by_cases hn : ∃ j, v j < 0 ∧ crossing z v j = crossing z v i
  · obtain ⟨j, hj, he⟩ := hn
    exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, by rw [ite_eq_right hj.not_gt, he]⟩)
  refine mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
  split
  · exact (atParameter_eq_of_no_negative_tie _ _ _ fun j hj he => hn ⟨j, hj, he⟩).symm
  · rfl

private theorem previous_parameter (z v : Vec p) (a : ℝ) :
    ∃ b : ℝ, ∀ i, crossing z v i ≤ b ↔ crossing z v i < a := by
  let s := univ.filter fun i => crossing z v i < a
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hm⟩ := exists_max_image s (crossing z v) hs
    exact ⟨crossing z v j, fun i => ⟨fun h => h.trans_lt (mem_filter.mp hj).2,
      fun h => hm i (mem_filter.mpr ⟨mem_univ _, h⟩)⟩⟩
  · refine ⟨-(∑ i, |crossing z v i|) - 1, fun i => iff_of_false ?_ ?_⟩
    · have hi := single_le_sum (f := fun j => |crossing z v j|)
        (fun j _ => abs_nonneg _) (mem_univ i)
      linarith [neg_le_abs (crossing z v i)]
    · exact fun h => hs ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- Exact set equality, including the center, zero slopes and all ties. -/
theorem mem_signSweep_iff (z v : Vec p) (x : Word p) :
    x ∈ signSweep z v ↔ ∃ a : ℝ, rounding (fun i => (z + a • v) i) = x := by
  constructor
  · intro hx
    have h (q : Word p) (hq : q ∈ sweep z v) :
        ∃ a : ℝ, rounding (fun i => (z + a • v) i) = q := by
      obtain ⟨a, _, ha⟩ := (sweep_roundings _ _ _).mp hq
      exact ⟨a, ha⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact h _ (mem_insert_self _ _)
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    split
    · exact ⟨_, rfl⟩
    · exact h _ (atParameter_mem _ _ _)
  · rintro ⟨a, rfl⟩
    by_cases hp : ∃ i, 0 < v i ∧ crossing z v i = a
    · obtain ⟨i, hi, rfl⟩ := hp
      exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, ite_eq_left hi⟩)
    obtain ⟨b, hb⟩ := previous_parameter z v a
    apply sweep_subset_signSweep
    refine (mem_sweep_iff _ _ _).mpr ⟨b, ?_⟩
    funext i
    change _ = decide (0 ≤ z i + a * v i)
    rcases lt_trichotomy (v i) 0 with hv | hv | hv
    · simp only [atParameter, hb]
      by_cases ht : a * v i < -z i
      · simp [crossing, hv.ne, hv.not_gt, div_lt_iff_of_neg hv, ht,
          show ¬0 ≤ z i + a * v i by linarith]
      · simp [crossing, hv.ne, hv, div_lt_iff_of_neg hv, ht,
          show 0 ≤ z i + a * v i by linarith]
    · simp [atParameter, hv]
    · have he : crossing z v i ≠ a := fun h => hp ⟨i, hv, h⟩
      simp only [atParameter, hb, lt_iff_le_and_ne (a := crossing z v i) (b := a), he,
        ne_eq, not_false_eq_true, and_true]
      simp [crossing, hv.ne', hv, hv.not_gt, div_le_iff₀ hv]
      constructor <;> intro <;> linarith

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite tie-breaking choice depends only on the mask of eligible indices. -/
theorem measurable_finite_choice {ι : Type*} [Finite ι] [MeasurableSpace ι]
    {P : Ω → ι → Prop} (h : ∀ t, ∃ i, P t i) (hm : ∀ i, Measurable fun t => P t i) :
    Measurable fun t => (h t).choose := by
  let pick : {s : ι → Prop // ∃ i, s i} → ι := fun s => s.property.choose
  have hP : Measurable P := measurable_pi_iff.mpr hm
  exact (measurable_of_finite pick).comp (hP.subtype_mk (p := fun s => ∃ i, s i) (h := h))

theorem measurable_switch {ι β : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β] {a : Ω → ι} (ha : Measurable a)
    (f : ι → Ω → β) (hf : ∀ i, Measurable (f i)) : Measurable fun t => f (a t) t :=
  (measurable_from_prod_countable_left (f := fun z : Ω × ι => f z.2 z.1) hf).comp
    (measurable_id.prodMk ha)

private theorem measurable_decision {P : Ω → Prop} [DecidablePred P]
    (h : MeasurableSet {t | P t}) : Measurable fun t => decide (P t) := by
  apply measurable_to_bool
  rwa [show (fun t => decide (P t)) ⁻¹' {true} = {t | P t} by
    ext t; exact ⟨of_decide_eq_true, decide_eq_true⟩]

theorem measurable_signSweep {z v : Ω → Vec p} (hz : Measurable z) (hv : Measurable v) :
    Measurable fun t => signSweep (z t) (v t) := by
  have hz' (i : Fin p) : Measurable fun t => z t i := by fun_prop
  have hv' (i : Fin p) : Measurable fun t => v t i := by fun_prop
  have hc (i : Fin p) : Measurable fun t => crossing (z t) (v t) i := (hz' i).neg.div (hv' i)
  have hb : Measurable fun t => beforeCrossings (z t) (v t) := by
    refine Measurable.of_eval fun i => Measurable.ite (measurableSet_eq_fun (hv' i) measurable_const)
      (measurable_decision (measurableSet_le measurable_const (hz' i)))
      (measurable_decision (measurableSet_lt (hv' i) measurable_const))
  let table := fun t (i : Fin p) =>
    if 0 < v t i then rounding (fun j => (z t + crossing (z t) (v t) i • v t) j)
    else atParameter (z t) (v t) (crossing (z t) (v t) i)
  have ht : Measurable table := by
    refine Measurable.of_eval fun i => Measurable.ite (measurableSet_lt measurable_const (hv' i))
      (measurable_rounding.comp ?_) ?_
    · exact Measurable.of_eval fun j => (hz' j).add ((hc i).mul (hv' j))
    · exact Measurable.of_eval fun j =>
        Measurable.ite (measurableSet_eq_fun (hv' j) measurable_const)
          (measurable_decision (measurableSet_le measurable_const (hz' j)))
          (Measurable.ite (measurableSet_le (hc j) (hc i))
            (measurable_decision (measurableSet_lt measurable_const (hv' j)))
            (measurable_decision (measurableSet_lt (hv' j) measurable_const)))
  exact (measurable_of_finite fun s : Word p × (Fin p → Word p) =>
    insert s.1 (univ.image s.2)).comp (hb.prodMk ht)

end Measurability

section Spectral

variable (B : Vec p →ₗ[ℝ] Vec n)

/-- `B† y`: remove the kernel component from a preimage of the range projection. -/
def leastSquares (y : Vec n) : Vec p :=
  let z := Classical.choose (LinearMap.mem_range.mp (B.range.starProjection_apply_mem y))
  z - B.ker.starProjection z

theorem leastSquares_spec (y : Vec n) :
    B (leastSquares B y) = B.range.starProjection y := by
  unfold leastSquares
  dsimp only
  rw [map_sub, LinearMap.mem_ker.mp (B.ker.starProjection_apply_mem _), sub_zero]
  exact Classical.choose_spec (LinearMap.mem_range.mp (B.range.starProjection_apply_mem y))

theorem leastSquares_orthogonal (y : Vec n) :
    leastSquares B y ∈ B.kerᗮ :=
  B.ker.sub_starProjection_mem_orthogonal _

theorem leastSquares_eq_iff (y : Vec n) (z : Vec p) :
    leastSquares B y = z ↔ z ∈ B.kerᗮ ∧ y - B z ∈ B.rangeᗮ := by
  constructor
  · rintro rfl
    rw [leastSquares_spec]
    exact ⟨leastSquares_orthogonal B y, B.range.sub_starProjection_mem_orthogonal y⟩
  · rintro ⟨hz, hr⟩
    have hk : leastSquares B y - z ∈ B.ker := by
      rw [LinearMap.mem_ker, map_sub, leastSquares_spec,
        B.range.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) hr, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (B.ker.inner_right_of_mem_orthogonal hk
      (B.kerᗮ.sub_mem (leastSquares_orthogonal B y) hz)))

def rightBasis : OrthonormalBasis (Fin p) ℝ (Vec p) :=
  B.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

/-- Mathlib orders singular values decreasingly and indexes from zero. -/
def weakest (hp : 2 ≤ p) : Vec p := rightBasis B ⟨p - 1, by omega⟩

theorem rightBasis_eigen (i : Fin p) :
    B.adjoint (B (rightBasis B i)) = B.singularValues i ^ 2 • rightBasis B i := by
  rw [B.sq_singularValues_fin finrank_euclideanSpace_fin i]
  exact B.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i

theorem singular_energy (e : Vec p) :
    ‖B e‖ ^ 2 = ∑ i : Fin p, B.singularValues i ^ 2 * ⟪rightBasis B i, e⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← B.adjoint_inner_right,
    ← (rightBasis B).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [B.adjoint_inner_right, ← B.adjoint_inner_left, rightBasis_eigen,
    real_inner_smul_left, real_inner_comm e]
  ring

theorem smallest_gain (e : Vec p) :
    B.singularValues (p - 1) * ‖e‖ ≤ ‖B e‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← (rightBasis B).sum_sq_inner_right, Finset.mul_sum, singular_energy]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (B.singularValues_nonneg _)
    (B.singularValues_antitone (show i.val ≤ p - 1 by omega)) 2

theorem perpendicular_error (hp : 2 ≤ p) (e : Vec p) :
    B.singularValues (p - 2) * ‖e - ⟪weakest B hp, e⟫ • weakest B hp‖ ≤ ‖B e‖ := by
  let j : Fin p := ⟨p - 1, by omega⟩
  let b := rightBasis B
  rw [sub_eq_add_neg, ← neg_smul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum, singular_energy]
  refine sum_le_sum fun i _ => ?_
  change _ * ⟪b i, e + (-⟪b j, e⟫) • b j⟫ ^ 2 ≤ _ * ⟪b i, e⟫ ^ 2
  rw [inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hij : i = j
  · simp only [hij, ite_true, mul_one, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have hi : i.val ≤ p - 2 := by
      have : i.val ≠ p - 1 := fun h => hij (Fin.ext h)
      omega
    simp only [ite_eq_right hij, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (B.singularValues_nonneg _) (B.singularValues_antitone hi) 2)
      (sq_nonneg _)

theorem perpendicular_bound (hp : 2 ≤ p) (e : Vec p) :
    ∃ a : ℝ, B.singularValues (p - 2) * ‖e + a • weakest B hp‖ ≤ ‖B e‖ :=
  ⟨-⟪weakest B hp, e⟫, by rw [neg_smul, ← sub_eq_add_neg]; exact perpendicular_error B hp e⟩

/-- The weakest eigenvalue need not be simple. With multiplicity at least two,
even the unshifted least-squares center meets the perpendicular bound. -/
theorem perpendicular_bound_of_eigenvector (hp : 2 ≤ p) (e v : Vec p) (hv : v ≠ 0)
    (heig : B.adjoint (B v) = B.singularValues (p - 1) ^ 2 • v) :
    ∃ a : ℝ, B.singularValues (p - 2) * ‖e + a • v‖ ≤ ‖B e‖ := by
  rcases lt_or_ge (B.singularValues (p - 1)) (B.singularValues (p - 2)) with hg | hg
  · let j : Fin p := ⟨p - 1, by omega⟩
    let b := rightBasis B
    have vanish (i : Fin p) (hi : i ≠ j) : ⟪b i, v⟫ = 0 := by
      have hij : i.val ≠ p - 1 := fun h => hi (Fin.ext h)
      have hlt := hg.trans_le (B.singularValues_antitone (show i.val ≤ p - 2 by omega))
      have hsq := pow_lt_pow_left₀ hlt (B.singularValues_nonneg _) (by decide : 2 ≠ 0)
      suffices h : (B.singularValues i ^ 2 - B.singularValues (p - 1) ^ 2) * ⟪b i, v⟫ = 0 from
        (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hsq.ne')
      rw [sub_mul, ← real_inner_smul_left, ← real_inner_smul_right,
        ← heig, show B.singularValues i ^ 2 • b i = B.adjoint (B (b i)) from
          (rightBasis_eigen B i).symm, B.adjoint_inner_left, B.adjoint_inner_right, sub_self]
    have hm : ⟪b j, v⟫ • b j = v := by
      have h := b.sum_repr' v
      rw [sum_eq_single j (fun i _ hi => by rw [vanish i hi, zero_smul])
        (by simp)] at h
      exact h
    have hc : ⟪b j, v⟫ ≠ 0 := fun h => hv (hm.symm.trans (by rw [h, zero_smul]))
    obtain ⟨a, ha⟩ := perpendicular_bound B hp e
    refine ⟨a / ⟪b j, v⟫, ?_⟩
    rw [show (a / ⟪b j, v⟫) • v = a • b j by
      conv_lhs => arg 2; rw [← hm]
      rw [smul_smul, div_mul_cancel₀ _ hc]]
    exact ha
  · refine ⟨0, ?_⟩
    rw [zero_smul, add_zero]
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (smallest_gain B e)

theorem center_error (x : Word p) (y : Vec n) {z : Vec p}
    (hz : B z = B.range.starProjection y) :
    ‖B (z - signal x)‖ ≤ ‖y - B (signal x)‖ := by
  have hx : B.range.starProjection (B (signal x)) = B (signal x) :=
    B.range.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
  have h := B.range.norm_starProjection_apply_le (y - B (signal x))
  rw [map_sub, hx] at h
  rw [map_sub, hz]
  exact h

/-- Any least-squares solution and any nonzero weakest right singular vector work.
The exact eigenvector only requires `u < s₂`, without the power-method slack. -/
theorem lineSweep_exact_of_gap (hp : 2 ≤ p) (x : Word p) (y : Vec n)
    {z v : Vec p} (hz : B z = B.range.starProjection y) (hv : v ≠ 0)
    (heig : B.adjoint (B v) = B.singularValues (p - 1) ^ 2 • v) {u : ℝ}
    (noise : ‖y - B (signal x)‖ ≤ u) (gap : u < B.singularValues (p - 2)) :
    x ∈ sweep z v := by
  have he := (center_error B x y hz).trans noise
  obtain ⟨a, ha⟩ := perpendicular_bound_of_eigenvector B hp (z - signal x) v hv heig
  refine mem_sweep_of_close x z _ a ?_
  rw [show z + a • v - signal x = z - signal x + a • v by abel]
  have hu := (norm_nonneg _).trans noise
  exact (mul_lt_mul_iff_right₀ (hu.trans_lt gap)).mp
    (by rw [mul_one]; exact (ha.trans he).trans_lt gap)

theorem lineSweep_exact_of_eigenvector (hp : 2 ≤ p) (x : Word p) (y : Vec n)
    {z v : Vec p} (hz : B z = B.range.starProjection y) (hv : v ≠ 0)
    (heig : B.adjoint (B v) = B.singularValues (p - 1) ^ 2 • v) {u : ℝ}
    (noise : ‖y - B (signal x)‖ ≤ u) (gap : 4 * u < B.singularValues (p - 2)) :
    x ∈ sweep z v :=
  lineSweep_exact_of_gap B hp x y hz hv heig noise (by linarith [(norm_nonneg _).trans noise])

theorem lineSweep_exact (hp : 2 ≤ p) (x : Word p) (y : Vec n) {u : ℝ}
    (noise : ‖y - B (signal x)‖ ≤ u) (gap : 4 * u < B.singularValues (p - 2)) :
    x ∈ sweep (leastSquares B y) (weakest B hp) :=
  lineSweep_exact_of_eigenvector B hp x y (leastSquares_spec B y)
    ((rightBasis B).orthonormal.ne_zero ⟨p - 1, by omega⟩)
    (rightBasis_eigen B ⟨p - 1, by omega⟩) noise gap

/-- The literal hard-decision range, including ties, for any weakest eigenvector. -/
theorem lineSweep_roundings (hp : 2 ≤ p) (x : Word p) (y : Vec n) {v : Vec p} (hv : v ≠ 0)
    (heig : B.adjoint (B v) = B.singularValues (p - 1) ^ 2 • v) {u : ℝ}
    (noise : ‖y - B (signal x)‖ ≤ u) (gap : 4 * u < B.singularValues (p - 2)) :
    let z := leastSquares B y
    let S := signSweep z v
    x ∈ S ∧ S.card ≤ p + 1 ∧
      (S : Set (Word p)) = Set.range (fun a : ℝ => rounding fun i => (z + a • v) i) := by
  intro z S
  exact ⟨sweep_subset_signSweep _ _ (lineSweep_exact_of_eigenvector B hp x y
    (leastSquares_spec _ _) hv heig noise gap), card_signSweep _ _,
    Set.ext fun q => mem_signSweep_iff z v q⟩

end Spectral

/-! ### Inverse-power implementation (`paper/paper.tex` §9, `cubic` §6) -/

section Power

open Matrix

theorem measurable_matrix_product {Ω ι κ τ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ τ ℝ} (ha : Measurable A) (hb : Measurable B) :
    Measurable fun z => A z * B z := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => ha.eval_matrix.mul hb.eval_matrix

theorem measurable_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem continuous_matrix_apply :
    Continuous (fun z : Matrix (Fin n) (Fin p) ℝ × Vec p => z.1.toEuclideanLin z.2) := by
  change Continuous (fun z : Matrix (Fin n) (Fin p) ℝ × Vec p =>
    WithLp.toLp 2 (z.1 *ᵥ WithLp.ofLp z.2))
  fun_prop

theorem measurable_matrix_apply {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin n) (Fin p) ℝ} {v : Ω → Vec p} (ha : Measurable A) (hv : Measurable v) :
    Measurable fun t => (A t).toEuclideanLin (v t) := by
  have h := (continuous_matrix_apply (n := n) (p := p)).measurable.comp (ha.prodMk hv)
  exact h

private theorem leastSquares_normal (B : Matrix (Fin n) (Fin p) ℝ) (y : Vec n) (z : Vec p) :
    leastSquares B.toEuclideanLin y = z ↔ (∃ w, Bᵀ.toEuclideanLin w = z) ∧
      Bᵀ.toEuclideanLin (y - B.toEuclideanLin z) = 0 := by
  have ht : Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  rw [leastSquares_eq_iff, LinearMap.orthogonal_ker, LinearMap.orthogonal_range,
    LinearMap.mem_ker, LinearMap.mem_range, ht]

theorem measurable_closed_projection {α β : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β]
    [SigmaCompactSpace (α × β)] {E : Set (α × β)} (hc : IsClosed E) :
    MeasurableSet (Prod.fst '' E) := by
  obtain ⟨K, hK, hU⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ _)).image continuous_fst
  rw [← hU]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

private theorem measurable_of_normal {α β γ : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    [T2Space γ] [Zero γ] [MeasurableSpace γ] [BorelSpace γ] [SigmaCompactSpace (α × β)]
    (F : α → γ) {Z : α × β → γ} {R : α × γ → γ} (hz : Continuous Z) (hr : Continuous R)
    (h : ∀ a z, F a = z ↔ (∃ w, Z (a, w) = z) ∧ R (a, z) = 0) : Measurable F := by
  refine measurable_of_isClosed fun s hs => ?_
  let E := {t | R (t.1, Z t) = 0} ∩ Z ⁻¹' s
  have hc : IsClosed E :=
    (isClosed_eq (hr.comp (continuous_fst.prodMk hz)) continuous_const).inter (hs.preimage hz)
  have he : F ⁻¹' s = Prod.fst '' E := by
    apply Set.ext
    intro a
    constructor
    · intro hm
      obtain ⟨⟨w, hw⟩, hv⟩ := (h a _).mp rfl
      exact ⟨(a, w), ⟨show R (a, Z (a, w)) = 0 by rwa [hw],
        show Z (a, w) ∈ s by rw [hw]; exact hm⟩, rfl⟩
    · rintro ⟨⟨b, w⟩, ⟨hv, hm⟩, rfl⟩
      change F b ∈ s
      rw [(h b _).mpr ⟨⟨w, rfl⟩, hv⟩]
      exact hm
  rw [he]
  exact measurable_closed_projection hc

/-- Even across rank changes, the inverse image of a closed set is a countable
union of compact sets: write `z = Bᵀw`, impose the normal equations, and project. -/
theorem measurable_leastSquares :
    Measurable (fun z : Matrix (Fin n) (Fin p) ℝ × Vec n => leastSquares z.1.toEuclideanLin z.2) := by
  let M := Matrix (Fin n) (Fin p) ℝ
  let _ : SigmaCompactSpace M := inferInstanceAs (SigmaCompactSpace (Fin n → Fin p → ℝ))
  let Z := fun t : (M × Vec n) × Vec n => t.1.1ᵀ.toEuclideanLin t.2
  let R := fun t : (M × Vec n) × Vec p =>
    t.1.1ᵀ.toEuclideanLin (t.1.2 - t.1.1.toEuclideanLin t.2)
  have hZ : Continuous Z := by
    have hB : Continuous (fun t : (M × Vec n) × Vec n => t.1.1) := continuous_fst.fst
    have hw : Continuous (fun t : (M × Vec n) × Vec n => t.2) := continuous_snd
    have ht := (continuous_matrix_apply (n := p) (p := n)).comp (hB.matrix_transpose.prodMk hw)
    exact ht
  have hR : Continuous R := by
    have hB : Continuous (fun t : (M × Vec n) × Vec p => t.1.1) := continuous_fst.fst
    have hz : Continuous (fun t : (M × Vec n) × Vec p => t.2) := continuous_snd
    have hy : Continuous (fun t : (M × Vec n) × Vec p => t.1.2) := continuous_fst.snd
    have hv := (continuous_matrix_apply (n := n) (p := p)).comp (hB.prodMk hz)
    have ht := (continuous_matrix_apply (n := p) (p := n)).comp (hB.matrix_transpose.prodMk (hy.sub hv))
    exact ht
  exact measurable_of_normal _ hZ hR (fun t => leastSquares_normal t.1 t.2)

variable (B : Matrix (Fin n) (Fin p) ℝ)

theorem gram_lin :
    (Bᵀ * B).toEuclideanLin = B.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact toLpLin_mul_same _ _ _

theorem gram_unit (hinj : Function.Injective B.toEuclideanLin) : IsUnit (Bᵀ * B) := by
  have hi : Function.Injective (Bᵀ * B).toEuclideanLin := by
    rw [gram_lin, LinearMap.coe_comp, LinearMap.adjoint_comp_self_injective_iff]
    exact hinj
  refine mulVec_injective_iff_isUnit.mp fun x y h => ?_
  exact congrArg WithLp.ofLp (hi (show (Bᵀ * B).toEuclideanLin (WithLp.toLp 2 x) =
    (Bᵀ * B).toEuclideanLin (WithLp.toLp 2 y) from congrArg (WithLp.toLp 2) h))

theorem leastSquares_eq_inverse (hinj : Function.Injective B.toEuclideanLin) (y : Vec n) :
    leastSquares B.toEuclideanLin y = (Bᵀ * B)⁻¹.toEuclideanLin (Bᵀ.toEuclideanLin y) := by
  have h := B.toEuclideanLin.range.sub_starProjection_mem_orthogonal y
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero,
    ← leastSquares_spec] at h
  have ht : Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.comp_apply, ← gram_lin] at h
  rw [ht, h, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (gram_unit B hinj)), toLpLin_one,
    LinearMap.id_apply]

def powerColumn (k : ℕ) (i : Fin p) : Vec p :=
  ((Bᵀ * B)⁻¹ ^ k).toEuclideanLin (EuclideanSpace.single i 1)

private theorem power_coordinate (hinj : Function.Injective B.toEuclideanLin)
    (k : ℕ) (i j : Fin p) :
    (B.toEuclideanLin.singularValues j ^ 2) ^ k *
      ⟪rightBasis B.toEuclideanLin j, powerColumn B k i⟫ = rightBasis B.toEuclideanLin j i := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, powerColumn, pow_zero, toLpLin_one, LinearMap.id_apply,
      real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]
  | succ k ih =>
    have h : (Bᵀ * B).toEuclideanLin (powerColumn B (k + 1) i) = powerColumn B k i := by
      rw [powerColumn, pow_succ', ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (gram_unit B hinj)),
        Matrix.one_mul]
      rfl
    rw [gram_lin, LinearMap.comp_apply] at h
    rw [pow_succ, mul_assoc, ← real_inner_smul_left, ← rightBasis_eigen,
      LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right, h]
    exact ih

private theorem power_perp (hp : 2 ≤ p) (hinj : Function.Injective B.toEuclideanLin)
    (k : ℕ) (i : Fin p) :
    let v := weakest B.toEuclideanLin hp
    let w := powerColumn B k i
    (B.toEuclideanLin.singularValues (p - 2) ^ 2) ^ k * ‖w - ⟪v, w⟫ • v‖ ≤ 1 := by
  intro v w
  let j : Fin p := ⟨p - 1, by omega⟩
  let b := rightBasis B.toEuclideanLin
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
  have hu : ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := by simp
  conv_rhs => rw [← hu, ← b.sum_sq_inner_right]
  refine sum_le_sum fun l _ => ?_
  change _ * ⟪b l, w - ⟪b j, w⟫ • b j⟫ ^ 2 ≤ _
  rw [inner_sub_right, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : l = j
  · simp only [h, ite_true, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  have hi : l.val ≠ p - 1 := fun he => h (Fin.ext he)
  have ht := B.toEuclideanLin.singularValues_antitone (show l.val ≤ p - 2 by omega)
  rw [ite_eq_right h, mul_zero, sub_zero, real_inner_comm (EuclideanSpace.single i 1) (b l),
    EuclideanSpace.inner_single_left, map_one, one_mul,
    show b l i = _ from (power_coordinate B hinj k i l).symm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
      (B.toEuclideanLin.singularValues_nonneg _) ht 2) k) 2) (sq_nonneg _)

private theorem power_lower (hp : 2 ≤ p) (hinj : Function.Injective B.toEuclideanLin)
    (k : ℕ) (i : Fin p) (hmax : ∀ l, ‖powerColumn B k l‖ ≤ ‖powerColumn B k i‖) :
    1 ≤ p * ((B.toEuclideanLin.singularValues (p - 1) ^ 2) ^ k * ‖powerColumn B k i‖) := by
  let j : Fin p := ⟨p - 1, by omega⟩
  let v := rightBasis B.toEuclideanLin j
  let A := (B.toEuclideanLin.singularValues (p - 1) ^ 2) ^ k * ‖powerColumn B k i‖
  have hv : ‖v‖ = 1 := (rightBasis B.toEuclideanLin).orthonormal.1 j
  have hc (l : Fin p) : |v l| ≤ A := by
    rw [show v l = _ from (power_coordinate B hinj k l j).symm, abs_mul,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v _).trans ?_) (by positivity)
    rw [hv, one_mul]
    exact hmax l
  have h : 1 ≤ (p : ℝ) * A ^ 2 := calc
    _ = ‖v‖ ^ 2 := by rw [hv, one_pow]
    _ = ∑ l, (v l) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ _ : Fin p, A ^ 2 := sum_le_sum fun l _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hc l) 2
    _ = _ := by simp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow, mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

private theorem power_ratio {s t : ℝ} {k : ℕ} (hs : 0 ≤ s) (ht : 2 * s ≤ t)
    (hk : 0 < k) (hpk : p ≤ 2 ^ k) :
    t * p * (s ^ 2) ^ k ≤ s * (t ^ 2) ^ k := by
  have ht₀ : 0 ≤ t := by linarith
  have h₁ : (p : ℝ) * s ^ k ≤ t ^ k := by
    refine (mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 ^ k by exact_mod_cast hpk)
      (by positivity : 0 ≤ s ^ k)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht k
  have h₂ : t * s ^ k ≤ s * t ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs (show s ≤ t by linarith) l) (mul_nonneg hs ht₀)]
  calc
    _ = (p * s ^ k) * (t * s ^ k) := by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
    _ ≤ t ^ k * (s * t ^ k) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

private theorem projection_swap (v w : Vec p) (hv : ‖v‖ = 1) (hw : 0 < ‖w‖) :
    ‖v - (⟪v, w⟫ / ‖w‖ ^ 2) • w‖ * ‖w‖ = ‖w - ⟪v, w⟫ • v‖ := by
  rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm w v, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hv]
  field_simp

/-- Any largest inverse-power column suffices. No normalization, eigenvalue test,
or knowledge of the noise radius is needed by the enumeration. -/
theorem powerSweep_exact (hp : 2 ≤ p) (hinj : Function.Injective B.toEuclideanLin)
    {k : ℕ} (hpk : p ≤ 2 ^ k) (i : Fin p)
    (hmax : ∀ l, ‖powerColumn B k l‖ ≤ ‖powerColumn B k i‖)
    (x : Word p) (y : Vec n) {u : ℝ} (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (gap : 4 * u < B.toEuclideanLin.singularValues (p - 2)) :
    x ∈ sweep (leastSquares B.toEuclideanLin y) (powerColumn B k i) := by
  let T := B.toEuclideanLin
  let e := leastSquares T y - signal x
  let v := weakest T hp
  let w := powerColumn B k i
  let s := T.singularValues (p - 1)
  let t := T.singularValues (p - 2)
  have hs : 0 ≤ s := T.singularValues_nonneg _
  have hu : 0 ≤ u := (norm_nonneg _).trans noise
  have ht : 0 < t := (by positivity : 0 ≤ 4 * u).trans_lt gap
  have he : ‖T e‖ ≤ u := (center_error T x y (leastSquares_spec T y)).trans noise
  have hsmall : s * ‖e‖ ≤ u := (smallest_gain T e).trans he
  change 4 * u < t at gap
  rcases lt_or_ge t (2 * s) with h | h
  · refine mem_sweep_of_close x _ _ 0 ?_
    rw [zero_smul, add_zero]
    change ‖e‖ < 1
    exact (mul_lt_mul_iff_right₀ (show 0 < s by linarith)).mp (by linarith)
  have hk : 0 < k := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hpk; omega
  have hl : 1 ≤ p * ((s ^ 2) ^ k * ‖w‖) := power_lower B hp hinj k i hmax
  have hw : 0 < ‖w‖ := by
    by_contra! h₀
    rw [le_antisymm h₀ (norm_nonneg _), mul_zero, mul_zero] at hl
    norm_num at hl
  have hv : ‖v‖ = 1 := (rightBasis T).orthonormal.1 _
  let d := ⟪v, w⟫ / ‖w‖ ^ 2
  have hangle : t * ‖v - d • w‖ ≤ s := by
    apply le_of_mul_le_mul_right _ hw
    rw [mul_assoc, projection_swap v w hv hw]
    apply le_of_mul_le_mul_left _ (show 0 < (t ^ 2) ^ k by positivity)
    calc
      _ = t * ((t ^ 2) ^ k * ‖w - ⟪v, w⟫ • v‖) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (power_perp B hp hinj k i) ht.le
      _ ≤ t * (p * ((s ^ 2) ^ k * ‖w‖)) := mul_le_mul_of_nonneg_left hl ht.le
      _ = t * p * (s ^ 2) ^ k * ‖w‖ := by ring
      _ ≤ s * (t ^ 2) ^ k * ‖w‖ := mul_le_mul_of_nonneg_right
        (power_ratio hs h hk hpk) (norm_nonneg _)
      _ = _ := by ring
  let c := ⟪v, e⟫
  have hc : |c| ≤ ‖e‖ := (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul])
  have hd : t * ‖c • (v - d • w)‖ ≤ u := by
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact (mul_le_mul hc hangle (by positivity) (norm_nonneg _)).trans (by rwa [mul_comm])
  refine mem_sweep_of_close x _ _ (-(c * d)) ?_
  rw [show leastSquares T y + (-(c * d)) • w - signal x =
    (e - c • v) + c • (v - d • w) by unfold e; rw [smul_sub, smul_smul, neg_smul]; abel]
  apply (mul_lt_mul_iff_right₀ ht).mp
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans_lt ?_
  have hv' : t * ‖e - c • v‖ ≤ u := (perpendicular_error T hp e).trans he
  linarith

private theorem exists_kernel (h : ¬Function.Injective B.toEuclideanLin) :
    ∃ v, v ≠ 0 ∧ B.toEuclideanLin v = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨v, w, hvw, hn⟩ := h
  exact ⟨v - w, sub_ne_zero.mpr hn, by rw [map_sub, hvw, sub_self]⟩

private theorem max_column (hp : 2 ≤ p) (f : Fin p → Vec p) :
    ∃ i, ∀ l, ‖f l‖ ≤ ‖f i‖ := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => ‖f i‖)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  exact ⟨i, fun l => hi l (mem_univ _)⟩

def kernelColumn (i : Fin p) : Vec p :=
  let e := EuclideanSpace.single i (1 : ℝ)
  e - leastSquares B.toEuclideanLin (B.toEuclideanLin e)

theorem kernelColumn_mem (i : Fin p) : B.toEuclideanLin (kernelColumn B i) = 0 := by
  simp only [kernelColumn, map_sub, leastSquares_spec,
    B.toEuclideanLin.range.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _), sub_self]

theorem all_kernelColumn_zero :
    (∀ i, kernelColumn B i = 0) ↔ Function.Injective B.toEuclideanLin := by
  refine ⟨fun hz => ?_, fun hi i => hi ((kernelColumn_mem B i).trans (map_zero _).symm)⟩
  by_contra h
  obtain ⟨v, hv, he⟩ := exists_kernel B h
  apply hv
  ext i
  have h' := sub_eq_zero.mp (hz i)
  have ho : EuclideanSpace.single i (1 : ℝ) ∈ B.toEuclideanLin.kerᗮ :=
    h'.symm ▸ leastSquares_orthogonal _ _
  have hi := B.toEuclideanLin.ker.inner_left_of_mem_orthogonal (LinearMap.mem_ker.mpr he) ho
  change v i = 0
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hi

/-- A null vector also handles a singular pivot when the nullity is one.
At higher nullity the second-value gap is impossible. Selecting a largest
projected column, rather than an arbitrary null vector, keeps the rule Borel. -/
def sweepDirection (hp : 2 ≤ p) : Vec p := by
  classical
  let k := Nat.clog 2 (max n p)
  exact if Function.Injective B.toEuclideanLin then
    powerColumn B k (max_column hp (powerColumn B k)).choose
  else kernelColumn B (max_column hp (kernelColumn B)).choose

theorem implemented_sweep_exact (hp : 2 ≤ p) (x : Word p) (y : Vec n) {u : ℝ}
    (noise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (gap : 4 * u < B.toEuclideanLin.singularValues (p - 2)) :
    x ∈ sweep (leastSquares B.toEuclideanLin y) (sweepDirection B hp) := by
  unfold sweepDirection
  dsimp only
  split
  · rename_i h
    exact powerSweep_exact B hp h ((le_max_right n p).trans (Nat.le_pow_clog (by decide) _))
      _ (max_column hp _).choose_spec x y noise gap
  · rename_i h
    let i := (max_column hp (kernelColumn B)).choose
    have hz := kernelColumn_mem B i
    have hv : kernelColumn B i ≠ 0 := by
      intro h₀
      apply h
      refine (all_kernelColumn_zero B).mp fun j => norm_eq_zero.mp ?_
      have hl : ‖kernelColumn B j‖ ≤ ‖kernelColumn B i‖ := (max_column hp _).choose_spec j
      exact le_antisymm (hl.trans (norm_eq_zero.mpr h₀).le) (norm_nonneg _)
    refine lineSweep_exact_of_eigenvector _ hp x y (leastSquares_spec _ _) hv ?_ noise gap
    have hs := smallest_gain B.toEuclideanLin (kernelColumn B i)
    rw [hz, norm_zero] at hs
    have h₀ := le_antisymm (nonpos_of_mul_nonpos_left hs (norm_pos_iff.mpr hv))
      (B.toEuclideanLin.singularValues_nonneg _)
    rw [hz, map_zero, h₀, zero_pow (by decide : 2 ≠ 0), zero_smul]

private theorem measurable_longest {Ω : Type*} [MeasurableSpace Ω] (hp : 2 ≤ p)
    (f : Ω → Fin p → Vec p) (hf : ∀ i, Measurable fun t => f t i) :
    Measurable fun t => f t (max_column hp (f t)).choose := by
  have hi := measurable_finite_choice (fun t => max_column hp (f t)) (fun i =>
    Measurable.forall fun j => measurableSet_setOfPred.mp (measurableSet_le (hf j).norm (hf i).norm))
  exact measurable_switch hi (fun i t => f t i) hf

theorem measurable_sweepDirection (hp : 2 ≤ p) :
    Measurable (fun A : Matrix (Fin n) (Fin p) ℝ => sweepDirection A hp) := by
  let M := Matrix (Fin n) (Fin p) ℝ
  have hk (i : Fin p) : Measurable (fun A : M => kernelColumn A i) := by
    let e := EuclideanSpace.single i (1 : ℝ)
    have he : Measurable (fun A : M => A.toEuclideanLin e) :=
      measurable_matrix_apply (A := id) (v := fun _ => e) measurable_id measurable_const
    have hls := (measurable_leastSquares (n := n) (p := p)).comp (measurable_id.prodMk he)
    exact (measurable_const (a := e)).sub hls
  have h : MeasurableSet {A : M | Function.Injective A.toEuclideanLin} := by
    simp only [← all_kernelColumn_zero, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hk i) measurable_const
  let k := Nat.clog 2 (max n p)
  have hg : Continuous (fun A : M => Aᵀ * A) := by fun_prop
  have hpw : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A ^ k) := by fun_prop
  have hG : Measurable (fun A : M => (Aᵀ * A)⁻¹ ^ k) :=
    hpw.measurable.comp (measurable_matrix_inverse.comp hg.measurable)
  have hpow (i : Fin p) : Measurable fun A : M => powerColumn A k i :=
    measurable_matrix_apply hG (measurable_const (a := EuclideanSpace.single i (1 : ℝ)))
  exact Measurable.ite h
    (measurable_longest hp (fun A => powerColumn A k) hpow)
    (measurable_longest hp kernelColumn hk)

end Power

theorem card_pins : Fintype.card (Word 3) = 8 := by simp [Word]

def pinUnion (branch : Word 3 → Finset (Word p)) : Finset (Word (3 + p)) :=
  univ.biUnion fun c => (branch c).image (Fin.append c)

theorem card_pinUnion (branch : Word 3 → Finset (Word p)) {N : ℕ}
    (h : ∀ c, (branch c).card ≤ N) : (pinUnion branch).card ≤ 8 * N := by
  refine card_biUnion_le.trans ((sum_le_sum fun c _ => card_image_le.trans (h c)).trans ?_)
  simp

theorem card_pinUnion_eq (branch : Word 3 → Finset (Word p)) :
    (pinUnion branch).card = ∑ c, (branch c).card := by
  rw [pinUnion, card_biUnion]
  · refine sum_congr rfl fun c _ => card_image_of_injective _ ?_
    intro a b h
    funext i
    simpa using congrFun h (Fin.natAdd 3 i)
  · intro a _ b _ hab
    refine disjoint_left.mpr fun x hx hy => hab ?_
    obtain ⟨q, _, rfl⟩ := mem_image.mp hx
    obtain ⟨r, _, h⟩ := mem_image.mp hy
    funext i
    simpa using congrFun h.symm (Fin.castAdd p i)

theorem mem_pinUnion (branch : Word 3 → Finset (Word p)) (x : Word (3 + p))
    (h : (fun i => x (Fin.natAdd 3 i)) ∈ branch (fun i => x (Fin.castAdd p i))) :
    x ∈ pinUnion branch := by
  exact mem_biUnion.mpr ⟨_, mem_univ _, mem_image.mpr ⟨_, h, Fin.append_castAdd_natAdd⟩⟩

theorem mem_pinUnion_iff (branch : Word 3 → Finset (Word p)) (x : Word (3 + p)) :
    x ∈ pinUnion branch ↔
      (fun i => x (Fin.natAdd 3 i)) ∈ branch (fun i => x (Fin.castAdd p i)) := by
  refine ⟨fun hx => ?_, mem_pinUnion branch x⟩
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
  simpa using hb

def freeChannel (A : Matrix (Fin n) (Fin (3 + p)) ℝ) : Vec p →ₗ[ℝ] Vec n :=
  (A.submatrix id (Fin.natAdd 3)).toEuclideanLin

def pinData (A : Matrix (Fin n) (Fin (3 + p)) ℝ) (y : Vec n) (c : Word 3) : Vec n :=
  y - (A.submatrix id (Fin.castAdd p)).toEuclideanLin (signal c)

theorem measurable_pinData (c : Word 3) :
    Measurable fun z : Matrix (Fin n) (Fin (3 + p)) ℝ × Vec n => pinData z.1 z.2 c :=
  (continuous_snd.sub (continuous_matrix_apply.comp
    ((continuous_fst.matrix_submatrix id (Fin.castAdd p)).prodMk (continuous_const (y := signal c))))).measurable

theorem true_pins_residual (A : Matrix (Fin n) (Fin (3 + p)) ℝ) (y : Vec n)
    (x : Word (3 + p)) :
    pinData A y (fun i => x (Fin.castAdd p i)) -
      freeChannel A (signal (fun i => x (Fin.natAdd 3 i))) =
        y - A.toEuclideanLin (signal x) := by
  ext i
  change y i - (∑ j : Fin 3, A i (Fin.castAdd p j) * sign (x (Fin.castAdd p j))) -
    (∑ j : Fin p, A i (Fin.natAdd 3 j) * sign (x (Fin.natAdd 3 j))) =
    y i - ∑ j, A i j * sign (x j)
  rw [Fin.sum_univ_add, sub_sub]

theorem pinned_sweep_exact (hp : 2 ≤ p) (A : Matrix (Fin n) (Fin (3 + p)) ℝ)
    (y : Vec n) (x : Word (3 + p)) {u : ℝ} (noise : ‖y - A.toEuclideanLin (signal x)‖ ≤ u)
    (gap : 4 * u < (freeChannel A).singularValues (p - 2)) :
    x ∈ pinUnion (fun c => sweep (leastSquares (freeChannel A) (pinData A y c))
      (weakest (freeChannel A) hp)) := by
  apply mem_pinUnion
  exact lineSweep_exact _ hp _ _ (by rw [true_pins_residual]; exact noise) gap

theorem pinned_powerSweep_exact (hp : 2 ≤ p) (A : Matrix (Fin (3 + p)) (Fin (3 + p)) ℝ)
    (y : Vec (3 + p)) (x : Word (3 + p)) {u : ℝ} (noise : ‖y - A.toEuclideanLin (signal x)‖ ≤ u)
    (gap : 4 * u < (freeChannel A).singularValues (p - 2)) :
    let B := A.submatrix id (Fin.natAdd 3)
    let L := fun c => signSweep (leastSquares B.toEuclideanLin (pinData A y c)) (sweepDirection B hp)
    x ∈ pinUnion L ∧ (∀ c, (L c).card ≤ p + 1) ∧ (pinUnion L).card ≤ 8 * (p + 1) := by
  intro B L
  refine ⟨mem_pinUnion _ _ ?_, fun _ => card_signSweep _ _,
    card_pinUnion _ (fun _ => card_signSweep _ _)⟩
  apply sweep_subset_signSweep
  apply implemented_sweep_exact B hp _ _ _ gap
  rw [show B.toEuclideanLin = freeChannel A from rfl, true_pins_residual]
  exact noise

end MimoAllSNR.Tail
