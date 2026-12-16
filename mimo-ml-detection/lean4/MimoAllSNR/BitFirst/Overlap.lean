import MimoAllSNR.BitFirst.History

/-! Normalized inner products on the varying training spaces. Everything
in this file is deterministic; the filter can in particular encode
convergence in probability. Both sides use the number of rows. -/

noncomputable section

open Filter Finset Real
open scoped Topology

namespace MimoAllSNR.BitFirst.Stability

variable {ι : Type*} {l : Filter ι} {r d : ι → ℕ} {x y z : ∀ i, Vec (d i)}

theorem Coupled.left (h : Coupled l r x y) : ∃ C : ℝ, ∀ᶠ i in l, size (r i) (x i) ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨1 + C, ?_⟩
  filter_upwards [hC, h.small.eventually (eventually_lt_nhds zero_lt_one)] with i hi hj
  simpa only [sub_add_cancel] using
    (size_add (r i) (x i - y i) (y i)).trans (add_le_add hj.le hi)

theorem Coupled.symm (h : Coupled l r x y) : Coupled l r y x := by
  refine ⟨h.small.congr fun i => ?_, h.left⟩
  unfold size length₂
  rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

theorem Coupled.trans (h : Coupled l r x y) (g : Coupled l r y z) : Coupled l r x z := by
  refine ⟨squeeze_zero (fun i => size_nonneg _ _) (fun i => ?_)
    (by simpa only [add_zero] using h.small.add g.small), g.bounded⟩
  simpa only [sub_add_sub_cancel] using size_add (r i) (x i - y i) (y i - z i)

theorem Coupled.scale (h : Coupled l r x y) (a : ℝ) : Coupled l r (a • x) (a • y) :=
  h.smul (tendsto_const_nhds (x := a)) tendsto_const_nhds

theorem Coupled.weaken (h : Coupled l r x y) {n : ι → ℕ}
    (hn : ∀ᶠ i in l, 0 < r i ∧ r i ≤ n i) : Coupled l n x y := by
  have hm : ∀ᶠ i in l, ∀ v : Vec (d i), size (n i) v ≤ size (r i) v := by
    filter_upwards [hn] with i hi
    exact fun _ => div_le_div_of_nonneg_left (length₂_nonneg _)
      (sqrt_pos.mpr (Nat.cast_pos.mpr hi.1)) (sqrt_le_sqrt (Nat.cast_le.mpr hi.2))
  obtain ⟨C, hC⟩ := h.bounded
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ => size_nonneg _ _)
    (hm.mono fun i hi => hi _) h.small, C, (hm.and hC).mono fun _ hi => (hi.1 _).trans hi.2⟩

end MimoAllSNR.BitFirst.Stability

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {ι : Type*} {l : Filter ι} {r d e : ι → ℕ}

abbrev Family (d : ι → ℕ) := ∀ i, Vec (d i)
abbrev Matrices (d e : ι → ℕ) := ∀ i, Design (d i) (e i)

def Bdd (l : Filter ι) (r : ι → ℕ) (x : Family d) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, size (r i) (x i) ≤ C

def dot (r : ι → ℕ) (x y : Family d) (i : ι) := projection (x i) (y i) / r i

def Overlap (l : Filter ι) (r : ι → ℕ) (x y : Family d) (a : ℝ) : Prop :=
  Tendsto (dot r x y) l (𝓝 a)

variable {x y z w : Family d} {a b : ℝ}

theorem Bdd.refl (h : Bdd l r x) : Coupled l r x x := Coupled.refl h

theorem Bdd.sub (h : Bdd l r x) (g : Bdd l r y) : Bdd l r (x - y) :=
  (h.refl.sub g.refl).bounded

theorem Bdd.add (h : Bdd l r x) (g : Bdd l r y) : Bdd l r (x + y) :=
  (h.refl.add g.refl).bounded

theorem Bdd.scale (h : Bdd l r x) (a : ℝ) : Bdd l r (a • x) := (h.refl.scale a).bounded

theorem Overlap.symm (h : Overlap l r x y a) : Overlap l r y x a :=
  Tendsto.congr (fun i => by rw [dot, dot, proj_comm]) h

theorem Overlap.sub (h : Overlap l r x y a) (g : Overlap l r x z b) :
    Overlap l r x (y - z) (a - b) :=
  (Tendsto.sub h g).congr fun i => by simp only [dot, Pi.sub_apply, proj_sub, sub_div]

theorem Overlap.add (h : Overlap l r x y a) (g : Overlap l r x z b) :
    Overlap l r x (y + z) (a + b) :=
  (Tendsto.add h g).congr fun i => by simp only [dot, Pi.add_apply, proj_add, add_div]

theorem Overlap.scale (h : Overlap l r x y a) (b : ℝ) : Overlap l r x (b • y) (b * a) :=
  (Tendsto.const_mul b h).congr fun i => by simp only [dot, Pi.smul_apply, proj_smul, mul_div_assoc]

theorem Overlap.sub_zero (h : Overlap l r x y a) (g : Overlap l r x z a) :
    Overlap l r x (y - z) 0 := by simpa only [sub_self] using h.sub g

theorem Overlap.add_zero (h : Overlap l r x y a) (g : Overlap l r x z 0) :
    Overlap l r x (y + z) a := by simpa only [_root_.add_zero] using h.add g

theorem Overlap.splice (h : Overlap l r x (y - z) 0) (g : Overlap l r x (z - w) 0) :
    Overlap l r x (y - w) 0 := by simpa only [sub_add_sub_cancel] using h.add_zero g

theorem Overlap.norm (h : Overlap l r x x a) :
    Tendsto (fun i => size (r i) (x i)) l (𝓝 (√a)) := by
  refine (Tendsto.sqrt h).congr fun i => ?_
  rw [dot, proj_self, sqrt_div (sqNorm_nonneg _), ← length₂_sq, sqrt_sq (length₂_nonneg _)]
  rfl

theorem Overlap.bdd (h : Overlap l r x x a) : Bdd l r x :=
  ⟨√a + 1, (h.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ hi => hi.le⟩

theorem Overlap.coupled (h : Overlap l r (x - y) (x - y) 0) (g : Bdd l r y) :
    Coupled l r x y := by
  refine ⟨?_, g⟩
  simpa only [sqrt_zero, Pi.sub_apply] using h.norm

theorem abs_proj (x y : Vec m) : |projection x y| ≤ length₂ x * length₂ y := by
  apply le_of_sq_le_sq _ (mul_nonneg (length₂_nonneg _) (length₂_nonneg _))
  rw [sq_abs, mul_pow, length₂_sq, length₂_sq]
  exact sum_mul_sq_le_sq_mul_sq univ x y

theorem orthogonal_error (g : Bdd l r x) (h : Coupled l r y z) :
    Overlap l r x (y - z) 0 := by
  obtain ⟨C, hC⟩ := g
  rw [Overlap, tendsto_iff_dist_tendsto_zero]
  have ht := h.small.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hC] with i hi
  rw [Real.dist_eq, sub_zero, dot, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r i))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (size_nonneg _ _))
  rw [size, size, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_proj _ _) (by positivity)

theorem Overlap.transfer (h : Overlap l r x y a) (g : Bdd l r x) (e : Coupled l r z y) :
    Overlap l r x z a := by
  simpa only [add_sub_cancel] using h.add_zero (orthogonal_error g e)

def act (r : ι → ℕ) (A : Matrices d e) (v : Family e) : Family d :=
  fun i => applyA ((√(r i))⁻¹ • A i) (v i)

def dual (A : Matrices d e) : Matrices e d := fun i => tr (A i)

def Controlled (l : Filter ι) (r : ι → ℕ) (A : Matrices d e) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ v, length₂ (applyA ((√(r i))⁻¹ • A i) v) ≤ K * length₂ v

variable {A : Matrices d e} {u v : Family e}

theorem act_sub (r : ι → ℕ) (A : Matrices d e) (u v : Family e) :
    act r A (u - v) = act r A u - act r A v := funext fun _ => applyA_sub _ _ _

theorem act_scale (r : ι → ℕ) (A : Matrices d e) (a : ℝ) (u : Family e) :
    act r A (a • u) = a • act r A u := by
  funext i j
  simp only [act, applyA, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Overlap.adjoint (h : Overlap l r (act r A u) x a) :
    Overlap l r u (act r (dual A) x) a := by
  refine Tendsto.congr (fun i => ?_) h
  rw [dot, dot, act, act, ← projection_adjoint]
  rfl

theorem Controlled.dual (h : Controlled l r A) : Controlled l r (dual A) := by
  obtain ⟨K, hk, h⟩ := h
  exact ⟨K, hk, h.mono fun i hi => transpose_bound _ hk hi⟩

theorem Controlled.apply (h : Controlled l r A) (g : Coupled l r u v) :
    Coupled l r (act r A u) (act r A v) := by
  obtain ⟨K, hk, h⟩ := h
  refine g.map (fun i => applyA ((√(r i))⁻¹ • A i)) hk ?_
  filter_upwards [h] with i hi
  intro x y
  rw [← applyA_sub]
  constructor <;> rw [size, size, ← mul_div_assoc] <;>
    exact div_le_div_of_nonneg_right (hi _) (sqrt_nonneg _)

theorem Controlled.bdd (h : Controlled l r A) (g : Bdd l r u) : Bdd l r (act r A u) :=
  (h.apply g.refl).bounded

end MimoAllSNR.AllSNR.AMP.Innovation
