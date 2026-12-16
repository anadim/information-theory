import MimoAllSNR.BitFirst.Overlap

/-! Effect of replacing one Gaussian projection. The update is invisible
on asymptotically perpendicular queries, and maps the pivot to the fresh
Gaussian innovation up to a vanishing relative normalization error. -/

noncomputable section

open Filter Finset Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {m n : ℕ}

theorem refresh_apply (r : ℕ) (v : Vec n) (x : Vec m) (H : Design m n) (u : Vec n) :
    applyA ((√r)⁻¹ • refresh v x H) u = applyA ((√r)⁻¹ • H) u +
      (projection v u / sqNorm v) • (size r v • x - applyA ((√r)⁻¹ • H) v) := by
  have h (A : Design m n) (z : Vec n) (i : Fin m) :
      applyA ((√r)⁻¹ • A) z i = (√r)⁻¹ * projection (A i) z := by
    simp only [applyA, projection, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h, refresh, replaceRow,
    proj_comm _ u, proj_add, proj_smul, size, div_eq_mul_inv]
  ring

private theorem length_scale (a : ℝ) (v : Vec n) : length₂ (a • v) = |a| * length₂ v := by
  rw [length₂, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rfl

private theorem length_sub (v w : Vec n) : length₂ (v - w) ≤ length₂ v + length₂ w := by
  unfold length₂
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem contraction_ratio (v u : Vec n) :
    |projection v u / sqNorm v| * length₂ v ≤ length₂ u := by
  rcases (length₂_nonneg v).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact length₂_nonneg u
  rw [← length₂_sq, abs_div, abs_of_pos (by positivity : 0 < length₂ v ^ 2),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (abs_proj _ _) h.le).trans_eq (by ring)

theorem refresh_gain {r : ℕ} {K C : ℝ} (hk : 0 ≤ K) (v : Vec n) {x : Vec m}
    (hx : size r x ≤ C) {H : Design m n}
    (hH : ∀ u, length₂ (applyA ((√r)⁻¹ • H) u) ≤ K * length₂ u) (u : Vec n) :
    length₂ (applyA ((√r)⁻¹ • refresh v x H) u) ≤ (K + (C + K)) * length₂ u := by
  have hC := (size_nonneg _ _).trans hx
  have h₁ : length₂ (size r v • x) ≤ C * length₂ v := by
    rw [length_scale, abs_of_nonneg (size_nonneg _ _), show size r v * length₂ x =
      size r x * length₂ v by unfold size; ring]
    exact mul_le_mul_of_nonneg_right hx (length₂_nonneg _)
  rw [refresh_apply]
  refine (length₂_add _ _).trans ?_
  rw [add_mul (a := K), length_scale]
  refine add_le_add (hH _) ((mul_le_mul_of_nonneg_left
    ((length_sub _ _).trans (add_le_add h₁ (hH v))) (abs_nonneg _)).trans ?_)
  rw [← add_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (contraction_ratio _ _) (add_nonneg hC hk)

variable {ι : Type*} {l : Filter ι} {r d e : ι → ℕ}
  {A : Matrices d e} {v u : Family e} {x : Family d} {a : ℝ}

def update (v : Family e) (x : Family d) (A : Matrices d e) : Matrices d e :=
  fun i => refresh (v i) (x i) (A i)

theorem Controlled.update (h : Controlled l r A) (v : Family e) (hx : Bdd l r x) :
    Controlled l r (update v x A) := by
  obtain ⟨K, hk, h⟩ := h
  obtain ⟨C, hC⟩ := hx
  refine ⟨K + (max C 0 + K), by positivity, ?_⟩
  filter_upwards [h, hC] with i hi hx
  exact refresh_gain hk (v i) (hx.trans (le_max_left _ _)) hi

private theorem denom (hv : Overlap l r v v a) (ha : 0 < a) :
    ∀ᶠ i in l, sqNorm (v i) ≠ 0 ∧ (r i : ℝ) ≠ 0 := by
  filter_upwards [(show Tendsto _ _ _ from hv).eventually (eventually_gt_nhds ha)] with i hi
  rw [dot, proj_self] at hi
  exact ⟨fun h => by simp [h] at hi, fun h => by simp [h] at hi⟩

theorem update_hit (A : Matrices d e) (hv : Overlap l r v v a) (ha : 0 < a)
    (hx : Bdd l r x) : Coupled l r (act r (update v x A) v) (√a • x) := by
  have ht := hx.refl.smul hv.norm (tendsto_const_nhds (x := √a))
  refine ⟨ht.small.congr' ?_, ht.bounded⟩
  filter_upwards [denom hv ha] with i hi
  simp only [act, update, refresh_apply, proj_self, div_self hi.1, one_smul, add_sub_cancel,
    Pi.smul_apply]

theorem update_orthogonal (hA : Controlled l r A) (hv : Overlap l r v v a) (ha : 0 < a)
    (hx : Bdd l r x) (hu : Bdd l r u) (ho : Overlap l r u v 0) :
    Coupled l r (act r (update v x A) u) (act r A u) := by
  have h₁ : Tendsto (fun i => projection (v i) (u i) / sqNorm (v i)) l (𝓝 0) := by
    have h := Tendsto.div ho.symm hv ha.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [denom hv ha] with i hi
    change dot r v u i / dot r v v i = _
    rw [dot, dot, proj_self, div_div_div_cancel_right₀ hi.2]
  have hb := hx.refl.smul hv.norm hv.norm
  have hc := hb.sub (hA.bdd hv.bdd).refl
  have he := (hA.bdd hu).refl.add (hc.smul h₁ (tendsto_const_nhds (x := 0)))
  have eq : act r (update v x A) u = fun i => act r A u i +
      (projection (v i) (u i) / sqNorm (v i)) • (size (r i) (v i) • x i - act r A v i) :=
    funext fun _ => refresh_apply _ _ _ _ _
  rw [eq]
  simpa only [zero_smul, add_zero] using he

end MimoAllSNR.AllSNR.AMP.Innovation
