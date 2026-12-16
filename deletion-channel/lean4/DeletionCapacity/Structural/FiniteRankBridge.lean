module

public import DeletionCapacity.Structural.PredictiveRank
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Instances.Matrix

/-!
# Arc operators at a finite-rank marker

Coordinates are relative to actual rows and a nonsingular minor of test
columns. Matrices act on the right, with the maximum absolute row-sum norm.
Nothing requires a nonnegative realization in these coordinates.
-/

@[expose] public section

namespace DeletionCapacity.Structural

open Finset Filter Topology Matrix
open scoped Matrix.Norms.Operator

set_option autoImplicit false

def Arc (z w : Word) : Prop := w = [] ∨ ∃ a, w = a ++ z

theorem Arc.append {z v w : Word} (hv : Arc z v) (hw : Arc z w) : Arc z (v ++ w) := by
  rcases hw with rfl | ⟨a, rfl⟩
  · simpa using hv
  · exact .inr ⟨v ++ a, (List.append_assoc ..).symm⟩

def copies (w : Word) : ℕ → Word
  | 0 => []
  | j + 1 => copies w j ++ w

theorem Arc.copies {z v : Word} (hv : Arc z v) (j : ℕ) : Arc z (copies v j) := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih => exact ih.append hv

noncomputable def arcProb (μ : StationaryLaw) (z w : Word) := μ (z ++ w) / μ z

noncomputable def exterior (μ : StationaryLaw) (z w x y : Word) :=
  μ (x ++ z ++ (w ++ y)) / μ z

noncomputable def reference (μ : StationaryLaw) (z x y : Word) :=
  (μ (x ++ z) / μ z) * μ y

theorem arcProb_nonneg (μ : StationaryLaw) (z w : Word) : 0 ≤ arcProb μ z w :=
  div_nonneg (μ.nonneg _) (μ.nonneg _)

def gaps (N : ℕ) := (range N).biUnion words

@[simp] theorem mem_gaps {a : Word} {N : ℕ} : a ∈ gaps N ↔ a.length < N := by
  simp [gaps]

theorem sum_gaps {E : Type*} [AddCommMonoid E] (N : ℕ) (f : Word → E) :
    ∑ a ∈ gaps N, f a = ∑ j ∈ range N, ∑ a ∈ words j, f a := by
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hi hj => hij ((mem_words.mp hi).symm.trans (mem_words.mp hj))

/-- Ergodicity in cylinder form. No rate or pointwise mixing is required. -/
def StationaryLaw.CesaroIndependent (μ : StationaryLaw) : Prop :=
  ∀ x y : Word, Tendsto (fun N : ℕ =>
    (N : ℝ)⁻¹ * ∑ a ∈ gaps N, μ (x ++ a ++ y)) atTop (𝓝 (μ x * μ y))

structure MarkerFrame (μ : StationaryLaw) (z : Word) (n : ℕ) where
  pos : 0 < μ z
  X : Fin n → Word
  Y : Fin n → Word
  unit : IsUnit ((markerHankel μ z).submatrix X Y).det
  maximal : ∀ u v : Fin n ⊕ Unit → Word, ((markerHankel μ z).submatrix u v).det = 0

theorem RankLE.frame {μ : StationaryLaw} {z : Word} {r : ℕ}
    (hr : RankLE (markerHankel μ z) r) (hz : 0 < μ z) :
    ∃ n ≤ r, Nonempty (MarkerFrame μ z n) := by
  classical
  let K := markerHankel μ z
  let P (n : ℕ) := ∃ X Y : Fin n → Word, IsUnit (K.submatrix X Y).det
  have hle (n) (hn : P n) : n ≤ r := by
    obtain ⟨X, Y, hu⟩ := hn
    have h : (K.submatrix X Y).rank ≤ r := hr X Y
    rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hu), Fintype.card_fin] at h
  have hzero : P 0 := ⟨fun _ => [], fun _ => [], by simp⟩
  let n := Nat.findGreatest P r
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le r) hzero
  refine ⟨n, hle _ hn, ?_⟩
  obtain ⟨X, Y, hu⟩ := hn
  refine ⟨⟨hz, X, Y, hu, fun u v => ?_⟩⟩
  by_contra hne
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit := (Fintype.equivFinOfCardEq (by simp)).symm
  have hsucc : P (n + 1) := by
    refine ⟨u ∘ e, v ∘ e, ?_⟩
    change IsUnit (((markerHankel μ z).submatrix u v).submatrix e e).det
    rw [det_submatrix_equiv_self]
    exact isUnit_iff_ne_zero.mpr hne
  exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (hle _ hsucc) hsucc)

namespace MarkerFrame

variable {μ : StationaryLaw} {z : Word} {n : ℕ} (F : MarkerFrame μ z n)

noncomputable def core := (markerHankel μ z).submatrix F.X F.Y

noncomputable def row (x : Word) : Matrix Unit (Fin n) ℝ :=
  of fun _ j => μ (x ++ z ++ F.Y j)

noncomputable def col (y : Word) : Matrix (Fin n) Unit ℝ :=
  of fun i _ => μ (F.X i ++ z ++ y)

noncomputable def block (w : Word) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => μ (F.X i ++ z ++ (w ++ F.Y j))

noncomputable def r (x : Word) := (μ z)⁻¹ • (F.row x * F.core⁻¹)

noncomputable def T (w : Word) := F.block w * F.core⁻¹

/-- Border the maximal minor by one row and column. The scalar Schur
complement must vanish, including when the new tests repeat old tests. -/
theorem interpolate (x y : Word) :
    (F.row x * F.core⁻¹ * F.col y) () () = μ (x ++ z ++ y) := by
  let D : Matrix Unit Unit ℝ := of fun _ _ => μ (x ++ z ++ y)
  have hd : (fromBlocks F.core (F.col y) (F.row x) D).det = 0 := by
    have he : fromBlocks F.core (F.col y) (F.row x) D =
        (markerHankel μ z).submatrix (Sum.elim F.X (fun _ => x)) (Sum.elim F.Y (fun _ => y)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he, F.maximal]
  have hu : IsUnit F.core.det := F.unit
  obtain ⟨_⟩ := ((isUnit_iff_isUnit_det F.core).mpr hu).nonempty_invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit), Matrix.sub_apply] at hd
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hu.ne_zero)).symm

theorem act (x w : Word) (j : Fin n) :
    (F.row x * F.core⁻¹ * F.block w) () j = μ (x ++ z ++ (w ++ F.Y j)) :=
  F.interpolate x (w ++ F.Y j)

@[simp] theorem T_empty : F.T [] = 1 := by
  change F.core * F.core⁻¹ = 1
  exact mul_nonsing_inv _ F.unit

theorem r_act (x a : Word) : F.r x * F.T (a ++ z) = F.r (x ++ z ++ a) := by
  have he : F.row x * F.core⁻¹ * F.block (a ++ z) = F.row (x ++ z ++ a) := by
    ext _ j
    rw [F.act]
    simp [row]
  rw [r, T, Matrix.smul_mul, ← Matrix.mul_assoc, he]
  rfl

theorem T_append {v : Word} (hv : Arc z v) (w : Word) :
    F.T (v ++ w) = F.T v * F.T w := by
  rcases hv with rfl | ⟨a, rfl⟩
  · simp
  have he : F.block (a ++ z) * F.core⁻¹ * F.block w = F.block (a ++ z ++ w) := by
    ext i j
    have h := F.act (F.X i ++ z ++ a) w j
    simp only [row, Matrix.mul_apply, of_apply, List.append_assoc] at h
    simpa only [block, Matrix.mul_apply, of_apply, List.append_assoc] using h
  rw [T, T, T, ← Matrix.mul_assoc, he]

theorem eval (x w y : Word) (hw : Arc z w) :
    (F.r x * F.T w * F.col y) () () = exterior μ z w x y := by
  rcases hw with rfl | ⟨a, rfl⟩
  · rw [T_empty, Matrix.mul_one, r, Matrix.smul_mul, Matrix.smul_apply, F.interpolate]
    simp [exterior, div_eq_inv_mul]
  · rw [r_act, r, Matrix.smul_mul, Matrix.smul_apply, F.interpolate]
    simp [exterior, div_eq_inv_mul]

theorem prob {w : Word} (hw : Arc z w) :
    (F.r [] * F.T w * F.col []) () () = arcProb μ z w := by
  simpa [exterior, arcProb] using F.eval [] w [] hw

private theorem norm_bound {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    {p : ℝ} (hp : 0 ≤ p) (ha : ∀ i j, |A i j| ≤ p) : ‖A‖ ≤ Fintype.card κ * p := by
  rw [linfty_opNorm_def]
  let B : NNReal := ⟨Fintype.card κ * p, mul_nonneg (Nat.cast_nonneg _) hp⟩
  change _ ≤ (B : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  change (∑ j, ‖A i j‖) ≤ Fintype.card κ * p
  simpa [Real.norm_eq_abs] using sum_le_card_nsmul univ (fun j => |A i j|) p (fun j _ => ha i j)

noncomputable def K := (n : ℝ) * ‖F.core⁻¹‖ + 1

theorem K_pos : 0 < F.K := by unfold K; positivity

private theorem norm_times_inverse {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℝ)
    {p : ℝ} (hp : 0 ≤ p) (ha : ∀ i j, |A i j| ≤ p) :
    ‖A * F.core⁻¹‖ ≤ F.K * p := by
  have h := norm_bound A hp ha
  rw [Fintype.card_fin] at h
  apply (linfty_opNorm_mul _ _).trans
  apply (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
  unfold K
  linarith

theorem norm_T (w : Word) : ‖F.T w‖ ≤ F.K * arcProb μ z w := by
  have he : μ z ≤ 1 := by simpa [μ.empty] using μ.append_le_left [] z
  apply (F.norm_times_inverse (F.block w) (μ.nonneg (z ++ w)) ?_).trans
  · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ F.pos).mpr
      (mul_le_of_le_one_right (μ.nonneg _) he)) F.K_pos.le
  intro i j
  rw [block, of_apply, abs_of_nonneg (μ.nonneg _), ← List.append_assoc, List.append_assoc (F.X i)]
  exact (μ.append_le_left _ _).trans (μ.append_le_right _ _)

theorem norm_r (x : Word) : ‖F.r x‖ ≤ F.K * (μ (x ++ z) / μ z) := by
  rw [r, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr F.pos.le), div_eq_inv_mul,
    mul_left_comm F.K]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr F.pos.le)
  apply F.norm_times_inverse _ (μ.nonneg _)
  intro i j
  rw [row, of_apply, abs_of_nonneg (μ.nonneg _)]
  exact μ.append_le_left _ _

theorem norm_col (y : Word) : ‖F.col y‖ ≤ μ y := by
  suffices ‖F.col y‖ ≤ Fintype.card Unit * μ y by simpa using this
  apply norm_bound _ (μ.nonneg _)
  intro i j
  rw [col, of_apply, abs_of_nonneg (μ.nonneg _)]
  exact μ.append_le_right _ _

theorem pair_bound (A : Matrix (Fin n) (Fin n) ℝ) (x y : Word) :
    |(F.r x * A * F.col y) () ()| ≤ F.K * ‖A‖ * reference μ z x y := by
  have unit_norm (M : Matrix Unit Unit ℝ) : |M () ()| = ‖M‖ := by
    simp [linfty_opNorm_def, Real.norm_eq_abs]
  rw [unit_norm]
  calc
    _ ≤ ‖F.r x * A‖ * ‖F.col y‖ := linfty_opNorm_mul _ _
    _ ≤ F.K * (μ (x ++ z) / μ z) * ‖A‖ * μ y :=
      mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (F.norm_r x) (norm_nonneg _))) (F.norm_col y)
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (F.norm_r x)) (norm_nonneg _))
    _ = _ := by unfold reference; ring

theorem exterior_bound {w : Word} (hw : Arc z w) (u : ℝ) (x y : Word) :
    |u * exterior μ z w x y| ≤ F.K * ‖u • F.T w‖ * reference μ z x y := by
  have h := F.pair_bound (u • F.T w) x y
  rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, F.eval x w y hw] at h

theorem exterior_diff {v w : Word} (hv : Arc z v) (hw : Arc z w) (u t : ℝ) (x y : Word) :
    |u * exterior μ z v x y - t * exterior μ z w x y| ≤
      F.K * ‖u • F.T v - t • F.T w‖ * reference μ z x y := by
  have h := F.pair_bound (u • F.T v - t • F.T w) x y
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, F.eval x v y hv, F.eval x w y hw] using h

noncomputable def B (N : ℕ) :=
  (μ z)⁻¹ • ((N : ℝ)⁻¹ • ∑ a ∈ gaps N, F.T (a ++ z))

noncomputable def P := F.col [] * F.r []

theorem tendsto_B (he : μ.CesaroIndependent) : Tendsto F.B atTop (𝓝 F.P) := by
  let M (N : ℕ) := (N : ℝ)⁻¹ • ∑ a ∈ gaps N, F.block (a ++ z)
  have hm : Tendsto M atTop (𝓝 (F.col [] * F.row [])) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa [M, Matrix.sum_apply, block, col, row, Matrix.mul_apply] using
      he (F.X i ++ z) (z ++ F.Y j)
  have h := (hm.mul_const F.core⁻¹).const_smul (μ z)⁻¹
  change Tendsto (fun N => F.B N) _ _
  simpa only [B, T, M, P, r, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.mul_assoc] using h

private theorem sandwich_P {v w : Word} (hv : Arc z v) (hw : Arc z w) :
    (F.r [] * (F.T v * F.P * F.T w) * F.col []) () () = arcProb μ z v * arcProb μ z w := by
  have he : F.r [] * (F.T v * F.P * F.T w) * F.col [] =
      (F.r [] * F.T v * F.col []) * (F.r [] * F.T w * F.col []) := by
    simp only [P, Matrix.mul_assoc]
  rw [he, Matrix.mul_apply, Fintype.sum_unique]
  exact congrArg₂ (· * ·) (F.prob hv) (F.prob hw)

private theorem sandwich_B {v w : Word} (hv : Arc z v) (hw : Arc z w) (N : ℕ) :
    (F.r [] * (F.T v * F.B N * F.T w) * F.col []) () () =
      (μ z)⁻¹ * ((N : ℝ)⁻¹ * ∑ a ∈ gaps N, arcProb μ z (v ++ (a ++ z) ++ w)) := by
  simp only [B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 2
  apply sum_congr rfl
  intro a _
  have ha : Arc z (a ++ z) := .inr ⟨a, rfl⟩
  rw [← F.T_append hv, ← F.T_append (hv.append ha), F.prob ((hv.append ha).append hw)]

theorem sandwich_error {v w : Word} (hv : Arc z v) (hw : Arc z w) (N : ℕ) :
    |arcProb μ z v * arcProb μ z w -
      (μ z)⁻¹ * ((N : ℝ)⁻¹ * ∑ a ∈ gaps N, arcProb μ z (v ++ (a ++ z) ++ w))| ≤
      F.K ^ 3 * ‖F.P - F.B N‖ * (arcProb μ z v * arcProb μ z w) := by
  let E := F.P - F.B N
  have h := F.pair_bound (F.T v * E * F.T w) [] []
  have hr : reference μ z [] [] = 1 := by simp [reference, μ.empty, F.pos.ne']
  rw [hr, mul_one] at h
  have hu : ‖F.T v * E * F.T w‖ ≤
      F.K * arcProb μ z v * ‖E‖ * (F.K * arcProb μ z w) := by
    apply (linfty_opNorm_mul _ _).trans
    have hl := (linfty_opNorm_mul (F.T v) E).trans
      (mul_le_mul_of_nonneg_right (F.norm_T v) (norm_nonneg _))
    exact mul_le_mul hl (F.norm_T w) (norm_nonneg _) ((norm_nonneg _).trans hl)
  have hb := h.trans (mul_le_mul_of_nonneg_left hu F.K_pos.le)
  dsimp only [E] at hb
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
    F.sandwich_P hv hw, F.sandwich_B hv hw] at hb
  exact hb.trans_eq (by ring)

include F in
/-- One finite menu and one positive constant work simultaneously for all
arcs. The number of summands in the average is not its denominator. -/
theorem bridges (he : μ.CesaroIndependent) :
    ∃ (menu : Finset Word) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ (∀ b ∈ menu, Arc z b) ∧
      ∀ v w, Arc z v → Arc z w → ∃ b ∈ menu,
        c * (arcProb μ z v * arcProb μ z w) ≤ arcProb μ z (v ++ b ++ w) := by
  have ht := ((tendsto_const_nhds (x := F.P)).sub (F.tendsto_B he)).norm.const_mul (F.K ^ 3)
  rw [sub_self, norm_zero, mul_zero] at ht
  obtain ⟨N, hN, h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))).exists
  have hne : (gaps N).Nonempty := ⟨[], mem_gaps.mpr hN⟩
  have hm : (0 : ℝ) < (gaps N).card := by exact_mod_cast card_pos.mpr hne
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := F.pos
  let c := (N : ℝ) * μ z / (2 * (gaps N).card)
  refine ⟨(gaps N).image (· ++ z), min 1 c, lt_min zero_lt_one (by unfold c; positivity),
    min_le_left _ _, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact .inr ⟨a, rfl⟩
  intro v w hv hw
  let t := arcProb μ z v * arcProb μ z w
  have ht0 : 0 ≤ t := mul_nonneg (arcProb_nonneg ..) (arcProb_nonneg ..)
  let f (a : Word) := arcProb μ z (v ++ (a ++ z) ++ w)
  have hlow : t / 2 ≤ (μ z)⁻¹ * ((N : ℝ)⁻¹ * ∑ a ∈ gaps N, f a) := by
    have hh := (le_abs_self _).trans ((F.sandwich_error hv hw N).trans
      (mul_le_mul_of_nonneg_right h.le ht0))
    change t - (μ z)⁻¹ * ((N : ℝ)⁻¹ * ∑ a ∈ gaps N, f a) ≤ 1 / 2 * t at hh
    linarith
  rw [le_inv_mul_iff₀ hp, le_inv_mul_iff₀ hn] at hlow
  have hsum : (∑ _a ∈ gaps N, c * t) ≤ ∑ a ∈ gaps N, f a := by
    refine le_trans (le_of_eq ?_) hlow
    rw [sum_const, nsmul_eq_mul]
    unfold c
    field_simp
  obtain ⟨a, ha, ha'⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨a ++ z, mem_image_of_mem _ ha, (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0).trans ha'⟩

theorem trace_limit (he : μ.CesaroIndependent) {v : Word} (hv : Arc z v) :
    Tendsto (fun N => trace (F.T v * F.B N)) atTop (𝓝 (arcProb μ z v)) := by
  have eq : trace (F.T v * F.P) = arcProb μ z v := by
    rw [P, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    simpa [Matrix.trace] using F.prob hv
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => trace (F.T v * A)) := by
    unfold Matrix.trace
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul continuous_id).matrix_elem i i
  rw [← eq]
  exact (hc.tendsto _).comp (F.tendsto_B he)

theorem trace_bridge (he : μ.CesaroIndependent) {v : Word} (hv : Arc z v)
    (hp : 0 < arcProb μ z v) : ∃ a, trace (F.T (v ++ (a ++ z))) ≠ 0 := by
  obtain ⟨N, hN⟩ := ((F.trace_limit he hv).eventually (lt_mem_nhds hp)).exists
  by_contra! h
  have hz (a : Word) : trace (F.T v * F.T (a ++ z)) = 0 := by rw [← F.T_append hv, h]
  simp [B, Matrix.mul_sum, Matrix.trace_sum, hz] at hN

theorem T_copies {v : Word} (hv : Arc z v) (j : ℕ) : F.T (copies v j) = F.T v ^ j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [copies, F.T_append (hv.copies _), ih, pow_succ]

/-- Stabilize the principal right ideals of the powers. The resulting
right inverse on the stable image avoids extending the scalar field. -/
theorem trace_pow_lower (A : Matrix (Fin n) (Fin n) ℝ) (ht : trace A ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ^ j ≤ ‖A ^ j‖ := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp [trace] at ht
  | inr h =>
    let I (j : ℕ) := LinearMap.range (LinearMap.mulLeft ℝ (A ^ j))
    obtain ⟨k, hk⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ => True)
      (fun j => Module.finrank ℝ (I j)) ⟨0, trivial⟩
    have hl : I (k+1) ≤ I k := by
      rintro _ ⟨X, rfl⟩
      exact ⟨A * X, by simp only [LinearMap.mulLeft_apply, pow_succ, mul_assoc]⟩
    have hi : I (k+1) = I k := Submodule.eq_of_le_of_finrank_le hl
      (hk.2 trivial (Submodule.finrank_mono hl))
    have hmem : A ^ k ∈ I (k+1) := by
      rw [hi]
      exact ⟨1, Matrix.mul_one _⟩
    obtain ⟨D, hd⟩ := hmem
    change A ^ (k+1) * D = A ^ k at hd
    have ha : 0 < ‖A ^ k‖ := norm_pos_iff.mpr fun h0 =>
      ht (Matrix.isNilpotent_trace_of_isNilpotent ⟨k, h0⟩).eq_zero
    have hD : 0 < ‖D‖ := norm_pos_iff.mpr fun h0 => by
      rw [h0, Matrix.mul_zero] at hd
      exact ha.ne' (by rw [← hd, norm_zero])
    refine ⟨‖D‖⁻¹, inv_pos.mpr hD, fun j => ?_⟩
    have he : A ^ j * A ^ k * D ^ j = A ^ k := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ A j, pow_succ' D, Matrix.mul_assoc (A ^ j), ← pow_succ' A,
          ← Matrix.mul_assoc, Matrix.mul_assoc (A ^ j), hd, ih]
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hD _)]
    apply le_of_mul_le_mul_right _ ha
    calc
      1 * ‖A ^ k‖ = ‖A ^ j * A ^ k * D ^ j‖ := by rw [he, one_mul]
      _ ≤ ‖A ^ j * A ^ k‖ * ‖D ^ j‖ := norm_mul_le _ _
      _ ≤ ‖A ^ j‖ * ‖A ^ k‖ * ‖D‖ ^ j :=
        mul_le_mul (norm_mul_le ..) (norm_pow_le ..) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem repeatable (he : μ.CesaroIndependent) {v : Word} (hv : Arc z v)
    (hp : 0 < arcProb μ z v) :
    ∃ (a : Word) (c : ℝ), 0 < c ∧ ∀ j : ℕ,
      c ^ j / F.K ≤ arcProb μ z (copies (v ++ (a ++ z)) j) := by
  obtain ⟨a, ha⟩ := F.trace_bridge he hv hp
  obtain ⟨c, hc, h⟩ := trace_pow_lower _ ha
  refine ⟨a, c, hc, fun j => (div_le_iff₀ F.K_pos).mpr ?_⟩
  rw [mul_comm]
  apply le_trans _ (F.norm_T _)
  rw [F.T_copies (hv.append (.inr ⟨a, rfl⟩))]
  exact h j

end MarkerFrame

end DeletionCapacity.Structural
