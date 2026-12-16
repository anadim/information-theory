import MimoAllSNR.GaussianTails.Net.Average

/-! One error functional for (netrequirements), and a common second
moment criterion for rounding a triangle and sketching a product. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (Mat euclid frobenius_sq frobenius_outer)
open Tail.Shifted (form)

abbrev Col (m : ℕ) := Fin m → ℝ
abbrev Sq (m : ℕ) := Mat m m

variable {p m : ℕ} {G : Fin p → Vec m}

def Bounded (G : Fin p → Vec m) := ∀ v, ‖channel G v‖ ≤ 16 * √p * ‖v‖

def expense (G : Fin p → Vec m) (A : Sq m) :=
  ‖A‖ + |A.trace| + (∑ i, |form A (G i)|) / (256 * p)

theorem expense_spec {A : Sq m} (hp : 0 < p) {e : ℝ} (h : expense G A ≤ e) :
    ‖A‖ ≤ e ∧ |A.trace| ≤ e ∧ ∑ i, |form A (G i)| ≤ 256 * p * e := by
  have h₁ : 0 ≤ (∑ i, |form A (G i)|) / (256 * p) := by positivity
  unfold expense at h
  refine ⟨by linarith [abs_nonneg A.trace], by linarith [norm_nonneg A],
    (div_le_iff₀' (by positivity)).mp ?_⟩
  linarith [norm_nonneg A, abs_nonneg A.trace]

theorem expense_add (G : Fin p → Vec m) (A B : Sq m) :
    expense G (A + B) ≤ expense G A + expense G B := by
  have hr : (∑ i, |form (A + B) (G i)|) ≤
      (∑ i, |form A (G i)|) + ∑ i, |form B (G i)| := by
    rw [← sum_add_distrib]
    simp only [form, add_mulVec, dotProduct_add]
    exact sum_le_sum fun _ _ => abs_add_le _ _
  unfold expense
  rw [trace_add]
  refine (add_le_add (add_le_add (norm_add_le _ _) (abs_add_le _ _))
    (div_le_div_of_nonneg_right hr (by positivity))).trans_eq ?_
  ring

theorem expense_sub (G : Fin p → Vec m) (A B : Sq m) :
    expense G (A - B) ≤ expense G A + expense G B := by
  rw [sub_eq_add_neg]
  simpa [expense, form, neg_mulVec] using expense_add G A (-B)

theorem expense_smul (G : Fin p → Vec m) (r : ℝ) (A : Sq m) :
    expense G (r • A) = |r| * expense G A := by
  simp only [expense, form, norm_smul, Real.norm_eq_abs, trace_smul, smul_eq_mul, abs_mul,
    smul_mulVec, dotProduct_smul, ← Finset.mul_sum]
  ring

theorem expense_sum {ι : Type} (G : Fin p → Vec m) (s : Finset ι) (A : ι → Sq m) :
    expense G (∑ i ∈ s, A i) ≤ ∑ i ∈ s, expense G (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expense, form]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (expense_add G _ _).trans (add_le_add le_rfl ih)

def mirror (A : Sq m) := A + Aᵀ

theorem mirror_symm (A : Sq m) : (mirror A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, mirror,
    transpose_add, transpose_transpose, add_comm]

theorem mirror_sub (A B : Sq m) : mirror (A - B) = mirror A - mirror B := by
  simp only [mirror, transpose_sub]
  abel

theorem expense_mirror (G : Fin p → Vec m) (A : Sq m) : expense G (mirror A) ≤ 2 * expense G A := by
  have h : expense G Aᵀ = expense G A := by
    simp only [expense, frobenius_norm_transpose, trace_transpose, form,
      dotProduct_transpose_mulVec]
  exact (expense_add G A Aᵀ).trans_eq (by rw [h, two_mul])

theorem cauchy {ι : Type} [Fintype ι] {f g : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 ≤ a ^ 2) (hg : ∑ i, g i ^ 2 ≤ b ^ 2) :
    ∑ i, f i * g i ≤ a * b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hf hg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

theorem vec_sq (x : Col m) : ‖euclid x‖ ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem dot_bound (x y : Col m) : |x ⬝ᵥ y| ≤ ‖euclid x‖ * ‖euclid y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, vec_sq, vec_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def action (X : Sq m) (x : Col m) := ‖euclid (x ᵥ* X)‖

theorem action_sq (X : Sq m) (x : Col m) :
    action X x ^ 2 = ∑ i, (x ⬝ᵥ X.col i) ^ 2 := vec_sq _

theorem axes (X : Sq m) : ∑ i, action X (Pi.single i 1) ^ 2 = ‖X‖ ^ 2 := by
  simp only [action, single_one_vecMul, vec_sq, row_apply, frobenius_sq]
  rw [sum_comm]

theorem evaluations (hG : Bounded G) (X : Sq m) :
    ∑ i, action X (G i).ofLp ^ 2 ≤ (16 * √p * ‖X‖) ^ 2 := by
  simp_rw [action_sq]
  rw [sum_comm, mul_pow, frobenius_sq, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hG (euclid (X.col j))) 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, vec_sq] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  change _ = ⟪euclid (X.col j), G i⟫ ^ 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem sample_exists {Ω : Type} [Fintype Ω] (μ : Law Ω) (hp : 0 < p) (hG : Bounded G)
    (E : Ω → Sq m) (X Y : Sq m) {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ x y : Col m, μ.avg (fun z => (x ⬝ᵥ E z *ᵥ y) ^ 2) ≤
      (d * (action X x * action Y y)) ^ 2) :
    ∃ z, expense G (E z) ≤ 3 * (d * (‖X‖ * ‖Y‖)) := by
  let a : Fin m → Col m := fun i => Pi.single i 1
  have hcoord (i j) :
      μ.avg (fun z => E z i j ^ 2) ≤ (d * (action X (a i) * action Y (a j))) ^ 2 := by
    simpa only [a, mulVec_single_one, single_dotProduct, col_apply, one_mul] using hv (a i) (a j)
  have ha (x : Col m) :
      μ.avg (fun z => |x ⬝ᵥ E z *ᵥ x|) ≤ d * (action X x * action Y x) := by
    apply le_of_sq_le_sq _ (by unfold action; positivity)
    refine (μ.sq _).trans ?_
    simp only [sq_abs]
    exact hv x x
  have hn : μ.avg (fun z => ‖E z‖) ≤ d * (‖X‖ * ‖Y‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (μ.sq _).trans ?_
    simp_rw [frobenius_sq (E _), Law.sum]
    refine (sum_le_sum (fun j _ => sum_le_sum (fun i _ => hcoord i j))).trans_eq ?_
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, a, axes]
  have ht : μ.avg (fun z => |(E z).trace|) ≤ d * (‖X‖ * ‖Y‖) := by
    refine (μ.mono (fun z => abs_sum_le_sum_abs (E z).diag univ)).trans ?_
    rw [Law.sum]
    have h (i) : μ.avg (fun z => (|(E z).diag i|)) ≤ d * (action X (a i) * action Y (a i)) := by
      simpa only [a, mulVec_single_one, single_dotProduct, col_apply, one_mul, diag_apply] using
        ha (a i)
    refine (sum_le_sum fun i _ => h i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cauchy (norm_nonneg _) (norm_nonneg _)
      (axes X).le (axes Y).le) hd
  have hr : μ.avg (fun z => ∑ i, |form (E z) (G i)|) ≤ 256 * p * (d * (‖X‖ * ‖Y‖)) := by
    rw [Law.sum]
    refine (sum_le_sum fun i _ => ha (G i).ofLp).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (cauchy (by positivity) (by positivity)
      (evaluations hG X) (evaluations hG Y)) hd).trans_eq ?_
    linear_combination 256 * d * ‖X‖ * ‖Y‖ * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  obtain ⟨z, hz⟩ := μ.exists_le fun z => expense G (E z)
  refine ⟨z, hz.trans ?_⟩
  simp only [expense, div_eq_inv_mul, Law.add, Law.mul]
  have hdiv := (div_le_iff₀' (by positivity : 0 < 256 * (p : ℝ))).mpr hr
  rw [div_eq_inv_mul] at hdiv
  linarith only [hn, ht, hdiv]

theorem expense_product (hp : 0 < p) (hG : Bounded G) (X Y : Sq m) :
    expense G (X * Yᵀ) ≤ 3 * (‖X‖ * ‖Y‖) := by
  let μ : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  obtain ⟨_, h⟩ := sample_exists μ hp hG (fun _ => X * Yᵀ) X Y zero_le_one (by
    intro x y
    rw [Law.const, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, one_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dot_bound _ _) 2)
  rwa [one_mul] at h

theorem expense_outer (hp : 0 < p) (hG : Bounded G) (x y : Col m) :
    expense G (vecMulVec x y) ≤ 3 * (‖euclid x‖ * ‖euclid y‖) := by
  have h (v : Col m) : ∑ i, ((G i).ofLp ⬝ᵥ v) ^ 2 ≤ (16 * √p * ‖euclid v‖) ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hG (euclid v)) 2
    rw [EuclideanSpace.real_norm_sq_eq] at h'
    refine le_trans (le_of_eq ?_) h'
    refine sum_congr rfl fun i _ => ?_
    change _ = ⟪euclid v, G i⟫ ^ 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have hr : ∑ i, |form (vecMulVec x y) (G i)| ≤ 256 * p * (‖euclid x‖ * ‖euclid y‖) := by
    have he (v : Vec m) : |form (vecMulVec x y) v| =
        |v.ofLp ⬝ᵥ x| * |v.ofLp ⬝ᵥ y| := by
      rw [form, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm y]
      exact abs_mul _ _
    simp_rw [he]
    refine (cauchy (a := 16 * √p * ‖euclid x‖) (b := 16 * √p * ‖euclid y‖)
      (by positivity) (by positivity) (by simpa only [sq_abs] using h x)
      (by simpa only [sq_abs] using h y)).trans_eq ?_
    linear_combination 256 * ‖euclid x‖ * ‖euclid y‖ * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  rw [expense, trace_vecMulVec, frobenius_outer]
  have ht := dot_bound x y
  unfold euclid at *
  linarith only [ht, (div_le_iff₀' (by positivity : 0 < 256 * (p : ℝ))).mpr hr]

end MimoAllSNR.GaussianTails.RowCover.Net
