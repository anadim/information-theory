import MimoAllSNR.BitFirst.Conditioning

/-! Compare the Gaussian histories to the actual fixed-variance path.
In the augmented matrix the zeroth column is the independent noise,
not a data symbol. The correction in the path is empirical. -/

noncomputable section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {m n L t : ℕ} {c : ℝ} {A : Rect L}

def tail (x : Vec (n + 1)) : Vec n := fun i => x i.succ

def augment (m : ℕ) (c : ℝ) (x : Vec n) : Vec (n + 1) :=
  Fin.cons (√m * (√c)⁻¹) (fun i => 1 - x i)

def decode (H : Design m (n + 1)) (a : ℝ) (p : Vec n × Vec m) :=
  squash (a⁻¹ • (p.1 + tail (applyAT (unitDesign H) p.2)))

def path (H : Design m (n + 1)) (c : ℝ) : ℕ → Vec n × Vec m
  | 0 => (0, applyA (unitDesign H) (augment m c 0))
  | t + 1 =>
    let p := path H c t
    let a := Scalar.variance c t
    let x := decode H a p
    (x, applyA (unitDesign H) (augment m c x) + (coeff m x / a) • p.2)

def output (H : Design m (n + 1)) (c : ℝ) (t : ℕ) :=
  decode H (Scalar.variance c t) (path H c t)

@[fun_prop] theorem measurable_augment (m n : ℕ) (c : ℝ) :
    Measurable (augment (n := n) m c) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simp [augment]
  | succ i => simp only [augment, Fin.cons_succ]; fun_prop

theorem measurable_decode (a : ℝ) {p : Design m (n + 1) → Vec n × Vec m}
    (hp : Measurable p) : Measurable (fun H => decode H a (p H)) := by
  unfold decode squash tail applyAT unitDesign
  simp_rw [tanh_eq]
  fun_prop

theorem measurable_path (m n : ℕ) (c : ℝ) (t : ℕ) :
    Measurable (fun H : Design m (n + 1) => path H c t) := by
  induction t with
  | zero => simp only [path]; unfold applyA unitDesign; fun_prop
  | succ t ih =>
    have hx : Measurable (fun H : Design m (n + 1) =>
        decode H (Scalar.variance c t) (path H c t)) :=
      measurable_decode _ ih
    simp only [path]
    unfold applyA unitDesign coeff uncertainty
    fun_prop

theorem measurable_output (m n : ℕ) (c : ℝ) (t : ℕ) :
    Measurable (fun H : Design m (n + 1) => output H c t) :=
  measurable_decode _ (measurable_path m n c t)

theorem output_bound (H : Design m (n + 1)) (c : ℝ) (t : ℕ) (i : Fin n) :
    |output H c t i| ≤ 1 := (abs_tanh_lt_one _).le

def iterate (A : Rect L) (c : ℝ) (t : ℕ) : Family (N (L := L)) := fun z => (path (A z) c t).1
def current (A : Rect L) (c : ℝ) (t : ℕ) : Row L := fun z => (path (A z) c t).2
def result (A : Rect L) (c : ℝ) (t : ℕ) : Family (N (L := L)) := fun z => output (A z) c t

structure Aligned (A : Rect L) (c : ℝ) (t : ℕ) : Prop where
  data : Coupled (likely L) M (iterate A c t) (ideal c t)
  rows : Coupled (likely L) M (current A c t) (residual c t)

private theorem tail_length (x : Vec (n + 1)) : length₂ (tail x) ≤ length₂ x := by
  apply le_of_sq_le_sq _ (length₂_nonneg _)
  rw [length₂_sq, length₂_sq, sqNorm, sqNorm, Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem tail_coupled {x y : Col L} (h : Coupled (likely L) M x y) :
    Coupled (likely L) M (fun z => tail (x z)) (fun z => tail (y z)) := by
  refine h.map (r := N) (fun _ => tail) zero_le_one (Eventually.of_forall fun z v w => ?_)
  rw [one_mul, one_mul]
  exact ⟨div_le_div_of_nonneg_right (tail_length (v - w)) (sqrt_nonneg _),
    div_le_div_of_nonneg_right (tail_length w) (sqrt_nonneg _)⟩

theorem Aligned.output (hc : 0 < c) (h : Planted c L A) (ht : t < L) (g : Aligned A c t) :
    Coupled (likely L) M (result A c t) (ideal c (t + 1)) := by
  have ha := (h.ctrl.dual.apply g.rows).trans (adjoint_equation hc h ht)
  have hx := (g.data.add (tail_coupled ha)).scale (Scalar.variance c t)⁻¹
  have he : (Scalar.variance c t)⁻¹ •
      (fun z : Path L => ideal c t z + tail ((field (L := L) c t + V (L := L) c t) z)) =
      fun z (i : Fin (N z)) => (Scalar.variance c t)⁻¹ * (1 + field c t z i.succ) := by
    funext z i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, tail, ideal, V, query, Fin.cons_succ,
      error]
    ring
  rw [he] at hx
  exact hx.squash

theorem Aligned.test (hc : 0 < c) (h : Planted c L A) (ht : t < L) (g : Aligned A c t)
    {f : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K) (hf : Measurable f) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 4)
    (hl : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |f x - f y| ≤ K * |x - y|) :
    let u := (Scalar.variance c t)⁻¹
    Tendsto (fun z => avg f (result A c t z)) (likely L)
      (𝓝 (∫ w, f (tanh (u + √u * w)) ∂ProbabilityTheory.gaussianReal 0 1)) :=
  ((g.output hc h ht).weaken (positive L)).transfer (fun _ _ => output_bound _ _ _ _)
    (fun _ _ => value_bound _ _ _) hk hl (ideal_test hc ht hf hb)

theorem uncertainty_bound (x : ℝ) (hx : |x| ≤ 1) : |uncertainty x| ≤ 4 := by
  rw [uncertainty, abs_le]
  constructor <;> linarith [sq_nonneg x, sq_abs x, pow_le_pow_left₀ (abs_nonneg _) hx 2]

theorem Aligned.coefficient (hc : 0 < c) (h : Planted c L A) (ht : t < L) (g : Aligned A c t) :
    Tendsto (fun z => coeff (M z) (result A c t z) / Scalar.variance c t) (likely L)
      (𝓝 (onsager c t)) := by
  have hx : Tendsto (fun z => avg uncertainty (result A c t z)) (likely L)
      (𝓝 (Scalar.mmse (Scalar.variance c t)⁻¹)) := by
    rw [Scalar.mmse_eq_variance]
    exact g.test hc h ht (by norm_num) (by unfold uncertainty; fun_prop)
      uncertainty_bound uncertainty_lip
  have hm := hx.mul (inverse_ratio_limit.comp (dim L))
  rw [mul_one] at hm
  refine (hm.div_const (Scalar.variance c t)).congr' ?_
  filter_upwards [(dim L).eventually (eventually_gt_atTop 0)] with z hz
  exact congrArg (· / Scalar.variance c t) (div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hz.ne'))

private theorem augmented_error (m : ℕ) (c : ℝ) (x y : Vec n) :
    size m (augment m c x - augment m c y) = size m (x - y) := by
  have he : length₂ (augment m c x - augment m c y) = length₂ (x - y) := by
    apply (sq_eq_sq₀ (length₂_nonneg _) (length₂_nonneg _)).mp
    rw [length₂_sq, length₂_sq, sqNorm, sqNorm, Fin.sum_univ_succ]
    simp only [augment, Pi.sub_apply, Fin.cons_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Fin.cons_succ]
    exact sum_congr rfl fun _ _ => by ring
  rw [size, size, he]

theorem Aligned.succ (hc : 0 < c) (h : Planted c L A) (ht : t + 1 < L)
    (g : Aligned A c t) : Aligned A c (t + 1) := by
  have ht' : t < L := by omega
  have hx := g.output hc h ht'
  have hv : Coupled (likely L) M (fun z => augment (M z) c (result A c t z)) (V c (t + 1)) := by
    refine ⟨hx.small.congr fun z => ?_, (input_cov hc le_rfl ht.le).bdd⟩
    exact (augmented_error _ _ _ _).symm
  have hr := (h.ctrl.apply hv).add
    (g.rows.smul (g.coefficient hc h ht') (tendsto_const_nhds (x := onsager c t)))
  exact ⟨hx, hr.trans (forward_equation hc h ht)⟩

theorem aligned (hc : 0 < c) (h : Planted c L A) (ht : t < L) : Aligned A c t := by
  induction t with
  | zero =>
    have he : V (L := L) c 0 = fun z => augment (M z) c (0 : Vec (N z)) := rfl
    have hf := forward_initial hc h ht
    rw [he] at hf
    exact ⟨Coupled.zero, hf⟩
  | succ t ih => exact (ih (by omega)).succ hc h ht

end MimoAllSNR.AllSNR.AMP.Innovation
