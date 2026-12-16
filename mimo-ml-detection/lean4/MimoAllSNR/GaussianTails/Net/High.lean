import MimoAllSNR.GaussianTails.Net.Deflation
import MimoAllSNR.GaussianTails.Net.Products

/-! The mixed and high blocks of a Gram matrix are one polarized
product. Drop the very short axes before sketching: all sketch vectors
then use the same set of coordinates, independent of the sample. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (frobenius_sq)

variable {m p n l : ℕ} {G : Fin p → Vec m} {I J : Finset (Fin m)}
  {a c v w : ℝ} {X P : Sq m} {s : Col m}

def block (I : Finset (Fin m)) (A : Sq m) : Sq m :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ I then A i j else 0

theorem block_sub (I : Finset (Fin m)) (A B : Sq m) :
    block I (A - B) = block I A - block I B := by
  ext i j
  simp only [block, of_apply, Matrix.sub_apply]
  split <;> simp

private def trim (I : Finset (Fin m)) (X : Sq m) : Sq m :=
  Matrix.of fun i j => if i ∈ I then X i j else 0

private theorem gram (I : Finset (Fin m)) (X : Sq m) :
    block I (X * Xᵀ) = trim I X * (trim I X)ᵀ := by
  ext i j
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [block, trim, mul_apply, hi, hj]

private theorem polar (U V : Sq m) :
    U * Uᵀ - V * Vᵀ = sym ((U + V) * (U - V)ᵀ) := by
  rw [sym, mirror, transpose_mul, transpose_transpose, transpose_sub, transpose_add,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem trim_norm (I : Finset (Fin m)) (X : Sq m) : ‖trim I X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frobenius_sq, frobenius_sq]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  rw [trim, of_apply]
  split
  · exact le_rfl
  simpa using sq_nonneg (X i j)

private theorem trim_diff (hc : 0 < c) (hw : weighted s X ≤ c ^ 2)
    (hv : 0 < v) (hs : ∀ i ∉ I, v ≤ s i) (hIJ : I ⊆ J) :
    ‖trim J X - trim I X‖ ≤ c / v := by
  rw [le_div_iff₀' hv]
  apply le_of_sq_le_sq _ hc.le
  rw [mul_pow, frobenius_sq, sum_comm, Finset.mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) hw
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hi : i ∈ I
  · simp [trim, hi, hIJ hi, sq_nonneg]
  by_cases hj : i ∈ J
  · simp only [trim, Matrix.sub_apply, of_apply, hi, hj, ↓reduceIte, sub_zero, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le (hs i hi) 2) (sq_nonneg _)
  simp [trim, hi, hj, sq_nonneg]

private theorem discarded (hp : 0 < p) (hG : Bounded G) (hx : ‖X‖ ≤ a)
    (hc : 0 < c) (hw : weighted s X ≤ c ^ 2) (hw' : 0 < w) (hs : ∀ i ∉ J, w ≤ s i) :
    expense G (X * Xᵀ - block J (X * Xᵀ)) ≤ 3 * (2 * a * (c / w)) := by
  have he : trim univ X = X := by ext; simp [trim]
  have hd := trim_diff hc hw hw' hs (subset_univ J)
  rw [he] at hd
  rw [gram, polar]
  have h : expense G (sym ((X + trim J X) * (X - trim J X)ᵀ)) ≤
      expense G ((X + trim J X) * (X - trim J X)ᵀ) := by
    simpa [sym, mirror] using sym_expense G ((X + trim J X) * (X - trim J X)ᵀ) 0
  refine h.trans ((expense_product hp hG _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ?_ hd (norm_nonneg _) (by linarith only [hx, norm_nonneg X])) (by norm_num)))
  linarith only [norm_add_le X (trim J X), trim_norm J X, hx]

def highError (n l : ℕ) (a c v w : ℝ) :=
  3 * (2 * a * (c / w)) + (6 * (2 * a * (c / v)) / √l + 6 * (2 * a * (c / v)) / n)

theorem high_cover (hp : 0 < p) (hG : Bounded G) (hl : 0 < l)
    (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n) (ha : 0 < a) (hc : 0 < c)
    (hv : 0 < v) (hw : 0 < w) (hIJ : I ⊆ J)
    (hs : ∀ i ∉ I, v ≤ s i) (ht : ∀ i ∉ J, w ≤ s i) (hP : Shape s a c P) :
    ∃ M ∈ products J n l (2 * a) (c / v), M.IsHermitian ∧
      expense G (P - block I P - M) ≤ highError n l a c v w := by
  obtain ⟨X, rfl, hx, hwx⟩ := hP.factor ha.le
  have hu : supported J (trim J X + trim I X) := by
    intro i hi j
    simp [trim, hi, mt (@hIJ i) hi]
  have hd : supported J (trim J X - trim I X) := by
    intro i hi j
    simp [trim, hi, mt (@hIJ i) hi]
  obtain ⟨M, hM, hsym, hcost⟩ := products_cover hp hG hl hn hm (by positivity : 0 < 2 * a)
    (div_pos hc hv) hu hd ((norm_add_le _ _).trans (by
      linarith only [trim_norm J X, trim_norm I X, hx])) (trim_diff hc hwx hv hs hIJ)
  rw [← polar, ← gram, ← gram] at hcost
  refine ⟨M, hM, hsym, (expense_step G _ (block J (X * Xᵀ) - block I (X * Xᵀ)) M).trans ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact add_le_add (discarded hp hG hx hc hwx hw ht) hcost

end MimoAllSNR.GaussianTails.RowCover.Net
