import MimoAllSNR.GaussianTails.Net.High

/-! The low principal block spends one vector on its first column, one
on a direction supported off that column, and a single lattice on the
signed residual. In particular the direction costs nothing at index 0. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (euclid)

variable {m p n : ℕ} {G : Fin p → Vec m} {I : Finset (Fin m)}
  {s r : Col m} {A : Sq m} {F B e : ℝ}

def rest (I : Finset (Fin m)) := I.filter fun i => 0 < i.val

private def front (I : Finset (Fin m)) (A : Sq m) (t : Fin m) : Col m :=
  fun i => if i ∈ I ∧ t ∈ I then (if i = t then A i t / 2 else A i t) else 0

private def column (t : Fin m) (x : Col m) := mirror (vecMulVec x (Pi.single t 1))

private def restrictTo (I : Finset (Fin m)) (z : Col m) : Col m :=
  fun i => if i ∈ I then z i else 0

private theorem triangle_eq (I : Finset (Fin m)) (hA : A.IsHermitian) :
    mirror (lower I A) = block (rest I) A := by
  ext i j
  have hs := (isHermitian_iff_isSymm.mp hA).apply i j
  simp only [mirror, lower, block, rest, triangle, of_apply, Matrix.add_apply, transpose_apply,
    mem_filter, mem_product, hs]
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · simp only [hi, hj, true_and]
      split_ifs <;> first | ring1 | omega
    simp [hj]
  simp [hi]

private theorem column_eq (I : Finset (Fin m)) (hA : A.IsHermitian) {t : Fin m}
    (ht : t.val = 0) : block I A = column t (front I A t) + block (rest I) A := by
  ext i j
  have h (x : Fin m) : 0 < x.val ↔ x ≠ t := by omega
  have hs := (isHermitian_iff_isSymm.mp hA).apply i j
  simp only [column, mirror, Matrix.add_apply, transpose_apply, vecMulVec_apply]
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      simp [block, rest, front, h]
      split <;> ring
    simp [block, rest, front, h, hj, hs, and_comm]
  by_cases hj : j = t
  · subst j
    simp [block, rest, front, h, hi]
  simp [block, rest, h, hi, hj]

private theorem outer_symm (z : Col m) : (vecMulVec z z).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]

private theorem split_block (I : Finset (Fin m)) (hA : A.IsHermitian) {t : Fin m}
    (ht : t.val = 0) (z : Col m) :
    block I A = column t (front I A t) + vecMulVec (restrictTo (rest I) z)
      (restrictTo (rest I) z) + mirror (lower I (A - vecMulVec z z)) := by
  have h : vecMulVec (restrictTo (rest I) z) (restrictTo (rest I) z) =
      block (rest I) (vecMulVec z z) := by
    ext i j
    by_cases hi : i ∈ rest I <;> by_cases hj : j ∈ rest I <;>
      simp [restrictTo, block, vecMulVec_apply, hi, hj]
  rw [column_eq I hA ht, triangle_eq I (hA.sub (outer_symm z)), block_sub, h]
  abel

private theorem front_bound (I : Finset (Fin m)) (t : Fin m) (h : weighted s A ≤ F ^ 2)
    (i : Fin m) : (s i * front I A t i) ^ 2 ≤ F ^ 2 := by
  have hu : (s i * A i t) ^ 2 ≤ F ^ 2 :=
    (single_le_sum (f := fun j => (s i * A i j) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ t)).trans ((single_le_sum (f := fun j => ∑ k, (s j * A j k) ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans h)
  unfold front
  split
  · split
    · rw [← mul_div_assoc, div_pow]
      linarith only [hu, sq_nonneg (s i * A i t)]
    exact hu
  simpa using sq_nonneg F

private theorem axis_cover (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n) (he : 0 < e)
    (hs : ∀ i, 0 < s i) (hF : 0 < F) (hr : ∀ i, F ≤ e / n * r i * s i)
    (x : Col m) (hz : ∀ i ∉ I, x i = 0) (hx : ∀ i ∈ I, (s i * x i) ^ 2 ≤ F ^ 2) :
    ∃ y ∈ Grid.vectors I r (e / n), ‖euclid (x - y)‖ ≤ e ∧ ‖euclid y‖ ≤ ‖euclid x‖ := by
  have hn₀ := zero_lt_one.trans_le hn
  have h (i) (hi : i ∈ I) : |x i| ≤ e / n * r i := by
    have hu := (abs_le_of_sq_le_sq (hx i hi) hF.le).trans (hr i)
    rw [abs_mul, abs_of_pos (hs i), mul_comm (s i)] at hu
    exact (mul_le_mul_iff_left₀ (hs i)).mp hu
  obtain ⟨y, hy, hu, hy'⟩ := Grid.vector_mem (by positivity) hz h
  refine ⟨y, hy, hu.trans ?_, hy'⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity :
    0 ≤ e / n)).trans_eq (mul_div_cancel₀ _ hn₀.ne')

structure LowData (s : Col m) (A : Sq m) (F B e : ℝ) : Prop where
  hermitian : A.IsHermitian
  first : weighted s A ≤ F ^ 2
  direction : ∃ z : Col m, ‖euclid z‖ ≤ 100 ∧ (∀ i, (s i * z i) ^ 2 ≤ F ^ 2) ∧
    weighted s (A - vecMulVec z z) ≤ (B * e) ^ 2

def low (I : Finset (Fin m)) (t : Fin m) (s r : Col m) (B e : ℝ) (n : ℕ) :=
  image₂ (· + ·) (image₂ (fun y v => column t y + vecMulVec v v)
    (Grid.vectors I r (e / n)) (Grid.vectors (rest I) r (e / n))) (triangles I s B e)

def vectorCost (I : Finset (Fin m)) (r : Col m) := ∑ i ∈ I, log (4 * r i)

def latticeCost (I : Finset (Fin m)) (s : Col m) (B : ℝ) :=
  3 * (I.card + 1 : ℝ) ^ 2 + ∑ i ∈ I, (i.val : ℝ) * log (4 * (B / s i))

theorem low_card (hr : ∀ i, 1 ≤ r i) (hB : ∀ i ∈ I, 1 ≤ B / s i)
    (t : Fin m) (e : ℝ) (n : ℕ) :
    ((low I t s r B e n).card : ℝ) ≤
      exp (vectorCost I r + vectorCost (rest I) r + latticeCost I s B) := by
  have hv (J : Finset (Fin m)) : ((Grid.vectors J r (e / n)).card : ℝ) ≤ exp (vectorCost J r) := by
    refine (Grid.vectors_card (fun i _ => hr i) _).trans_eq ?_
    rw [vectorCost, exp_sum]
    exact prod_congr rfl fun i _ => (exp_log (by linarith only [hr i])).symm
  refine pair_card _ (pair_card _ (hv I) (hv (rest I))) ((triangles_card hB e).trans_eq ?_)
  rw [latticeCost, exp_add, exp_sum]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [exp_nat_mul, exp_log (by linarith only [hB i hi])]

theorem low_cover (hp : 0 < p) (hG : Bounded G) (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n)
    (he : 0 < e) (hB : 0 < B) (hs : ∀ i, 0 < s i) (h : ∀ i ∈ I, 1 ≤ B / s i)
    (hF : 0 < F) (hr : ∀ i, F ≤ e / n * r i * s i)
    {t : Fin m} (ht : t.val = 0) (ha : LowData s A F B e) :
    ∃ M ∈ low I t s r B e n, M.IsHermitian ∧ expense G (block I A - M) ≤ 612 * e := by
  obtain ⟨z, hz, hz', hw⟩ := ha.direction
  let x := front I A t
  let u := restrictTo (rest I) z
  obtain ⟨y, hy, he₁, _⟩ := axis_cover hn hm he hs hF hr x (I := I)
    (fun i hi => by simp [x, front, hi]) (fun i _ => front_bound I t ha.first i)
  obtain ⟨v, hv, he₂, hv'⟩ := axis_cover hn hm he hs hF hr u (I := rest I)
    (fun i hi => by simp [u, restrictTo, hi]) (fun i hi => by simpa [u, restrictTo, hi] using hz' i)
  obtain ⟨M, hM, hsym, he₃⟩ := triangles_cover hp hG he hB hs h hw
  have hu : ‖euclid u‖ ≤ 100 := by
    refine le_trans ?_ hz
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [vec_sq, vec_sq]
    refine sum_le_sum fun i _ => ?_
    unfold u restrictTo
    split
    · exact le_rfl
    simpa using sq_nonneg (z i)
  have hcol : expense G (column t x - column t y) ≤ 6 * e := by
    rw [column, column, ← mirror_sub, ← sub_vecMulVec]
    have hb : ‖euclid (Pi.single t 1)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), vec_sq]
      simp [Pi.single_apply]
    refine (expense_mirror G _).trans ?_
    have hc := expense_outer hp hG (x - y) (Pi.single t 1)
    rw [hb] at hc
    linarith only [he₁, hc]
  have hdir : expense G (vecMulVec u u - vecMulVec v v) ≤ 600 * e := by
    refine (outer_error hp hG u u v v).trans ?_
    linarith only [mul_le_mul he₂ hu (norm_nonneg _) he.le,
      mul_le_mul (hv'.trans hu) he₂ (norm_nonneg _) (by norm_num)]
  refine ⟨_, mem_image₂_of_mem (mem_image₂_of_mem hy hv) hM,
    ((mirror_symm _).add (outer_symm v)).add hsym, ?_⟩
  rw [split_block I ha.hermitian ht z, ← sub_add_sub_comm, ← sub_add_sub_comm]
  refine (expense_add G _ _).trans ((add_le_add ((expense_add G _ _).trans
    (add_le_add hcol hdir)) he₃).trans_eq ?_)
  ring

end MimoAllSNR.GaussianTails.RowCover.Net
