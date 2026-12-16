import MimoAllSNR.BitFirst

/-! Fixed-depth AMP stability in normalized Euclidean norm. The ambient
normalization is the number of signs, also for the shorter residual. -/

noncomputable section

open Filter Finset Real
open scoped Topology

namespace MimoAllSNR.BitFirst.Stability

variable {m n : ℕ}

def size (n : ℕ) (x : Vec m) := length₂ x / √n

theorem size_nonneg (n : ℕ) (x : Vec m) : 0 ≤ size n x :=
  div_nonneg (length₂_nonneg _) (sqrt_nonneg _)

theorem size_add (n : ℕ) (x y : Vec m) : size n (x + y) ≤ size n x + size n y := by
  rw [size, size, size, ← add_div]
  exact div_le_div_of_nonneg_right (length₂_add _ _) (sqrt_nonneg _)

theorem size_smul (n : ℕ) (a : ℝ) (x : Vec m) : size n (a • x) = |a| * size n x := by
  unfold size length₂
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc]

theorem size_zero (n m : ℕ) : size n (0 : Vec m) = 0 := by simp [size, length₂]

def avg (f : ℝ → ℝ) (x : Vec n) := (∑ i, f (x i)) / n

def loss (x : ℝ) := (x - 1) ^ 2

def uncertainty (x : ℝ) := 1 - x ^ 2

theorem loss_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |loss x - loss y| ≤ 4 * |x - y| := by
  rw [show loss x - loss y = (x + y - 2) * (x - y) by unfold loss; ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hx, abs_le.mp hy]

theorem uncertainty_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |uncertainty x - uncertainty y| ≤ 2 * |x - y| := by
  rw [show uncertainty x - uncertainty y = -(x + y) * (x - y) by unfold uncertainty; ring,
    abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add hx hy).trans_eq (by norm_num))) (abs_nonneg _)

theorem avg_sub_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |f x - f y| ≤ K * |x - y|)
    {x y : Vec n} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |avg f x - avg f y| ≤ K * size n (x - y) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [avg, size]
  have hs : ∑ i, |x i - y i| ≤ √n * length₂ (x - y) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |x i - y i|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at h
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (length₂_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), length₂_sq]
    exact h
  rw [avg, avg, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf (hx i) (hy i)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs hK).trans_eq ?_
  unfold size
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem tanh_lip (x y : ℝ) : |tanh x - tanh y| ≤ |x - y| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tanh) (f' := fun x => Scalar.sech x ^ 2)
    (fun x _ => (Scalar.hasDerivAt_tanh x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (Scalar.sech_pos x).le (Scalar.sech_le_one x))
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

def squash (x : Vec m) : Vec m := fun i => tanh (x i)

theorem squash_size (n : ℕ) (x y : Vec m) :
    size n (squash x - squash y) ≤ size n (x - y) := by
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  apply le_of_sq_le_sq _ (length₂_nonneg _)
  rw [length₂_sq, length₂_sq]
  exact sum_le_sum fun i _ => by
    simpa only [sq_abs, Pi.sub_apply, squash] using
      pow_le_pow_left₀ (abs_nonneg _) (tanh_lip (x i) (y i)) 2

variable {ι : Type*} {l : Filter ι} {N d r : ι → ℕ}
  {x y u v : ∀ i, Vec (d i)}

/-- Under a high-probability filter this says that the reference sequence
is bounded on a common good event and the normalized discrepancy vanishes. -/
structure Coupled (l : Filter ι) (N : ι → ℕ) {d : ι → ℕ} (x y : ∀ i, Vec (d i)) : Prop where
  small : Tendsto (fun i => size (N i) (x i - y i)) l (𝓝 0)
  bounded : ∃ C : ℝ, ∀ᶠ i in l, size (N i) (y i) ≤ C

theorem Coupled.refl (h : ∃ C : ℝ, ∀ᶠ i in l, size (N i) (x i) ≤ C) :
    Coupled l N x x := by
  refine ⟨?_, h⟩
  simpa only [sub_self, size_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := l))

theorem Coupled.zero : Coupled l N (fun i => (0 : Vec (d i))) (fun _ => 0) :=
  Coupled.refl ⟨0, Eventually.of_forall fun i => (size_zero (N i) (d i)).le⟩

theorem Coupled.add (h : Coupled l N x y) (g : Coupled l N u v) :
    Coupled l N (fun i => x i + u i) (fun i => y i + v i) := by
  constructor
  · refine squeeze_zero (fun _ => size_nonneg _ _) (fun i => ?_)
      (by simpa only [add_zero] using h.small.add g.small)
    rw [show x i + u i - (y i + v i) = x i - y i + (u i - v i) by abel]
    exact size_add _ _ _
  · obtain ⟨C, hC⟩ := h.bounded
    obtain ⟨D, hD⟩ := g.bounded
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i hi hj
    exact (size_add _ _ _).trans (add_le_add hi hj)

theorem Coupled.smul (h : Coupled l N x y) {a b : ι → ℝ} {t : ℝ}
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 t)) :
    Coupled l N (fun i => a i • x i) (fun i => b i • y i) := by
  obtain ⟨C, hC⟩ := h.bounded
  constructor
  · have hs : Tendsto (fun i => |a i| * size (N i) (x i - y i) + |a i - b i| * C) l (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] using
        (ha.abs.mul h.small).add ((ha.sub hb).abs.mul_const C)
    refine squeeze_zero' (Eventually.of_forall fun _ => size_nonneg _ _) ?_ hs
    filter_upwards [hC] with i hi
    rw [show a i • x i - b i • y i =
      a i • (x i - y i) + (a i - b i) • y i by rw [smul_sub, sub_smul]; abel]
    refine (size_add _ _ _).trans ?_
    rw [size_smul, size_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
  · refine ⟨(|t| + 1) * C, ?_⟩
    filter_upwards [hC, hb.abs.eventually (eventually_lt_nhds (lt_add_one |t|))] with i hi hj
    rw [size_smul]
    exact mul_le_mul hj.le hi (size_nonneg _ _) (by positivity)

theorem Coupled.sub (h : Coupled l N x y) (g : Coupled l N u v) :
    Coupled l N (fun i => x i - u i) (fun i => y i - v i) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add
    (g.smul (tendsto_const_nhds (x := (-1 : ℝ))) tendsto_const_nhds)

theorem Coupled.map (h : Coupled l N x y) (f : ∀ i, Vec (d i) → Vec (r i))
    {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ᶠ i in l, ∀ z w,
      size (N i) (f i z - f i w) ≤ K * size (N i) (z - w) ∧
      size (N i) (f i w) ≤ K * size (N i) w) :
    Coupled l N (fun i => f i (x i)) (fun i => f i (y i)) := by
  constructor
  · have ht := h.small.const_mul K
    rw [mul_zero] at ht
    exact squeeze_zero' (Eventually.of_forall fun _ => size_nonneg _ _)
      (hf.mono fun i hi => (hi (x i) (y i)).1) ht
  · obtain ⟨C, hC⟩ := h.bounded
    refine ⟨K * C, ?_⟩
    filter_upwards [hf, hC] with i hi hc
    exact (hi 0 (y i)).2.trans (mul_le_mul_of_nonneg_left hc hk)

theorem Coupled.squash (h : Coupled l N x y) :
    Coupled l N (fun i => Stability.squash (x i)) (fun i => Stability.squash (y i)) := by
  refine h.map (fun _ => Stability.squash) zero_le_one (Eventually.of_forall fun i z w => ?_)
  rw [one_mul, one_mul]
  refine ⟨squash_size _ _ _, ?_⟩
  have hz : Stability.squash (0 : Vec (d i)) = 0 := by ext; simp [Stability.squash]
  simpa only [hz, sub_zero] using squash_size (N i) w 0

theorem Coupled.transfer {x y : ∀ i, Vec (N i)} (h : Coupled l N x y)
    (hx : ∀ i j, |x i j| ≤ 1) (hy : ∀ i j, |y i j| ≤ 1)
    {f : ℝ → ℝ} {K a : ℝ} (hK : 0 ≤ K)
    (hf : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |f x - f y| ≤ K * |x - y|)
    (ht : Tendsto (fun i => avg f (y i)) l (𝓝 a)) :
    Tendsto (fun i => avg f (x i)) l (𝓝 a) := by
  have hs := h.small.const_mul K
  rw [mul_zero] at hs
  have hd : Tendsto (fun i => avg f (x i) - avg f (y i)) l (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun i => avg_sub_le hK hf (hx i) (hy i)) hs
  simpa only [sub_add_cancel, zero_add] using hd.add ht

end MimoAllSNR.BitFirst.Stability
