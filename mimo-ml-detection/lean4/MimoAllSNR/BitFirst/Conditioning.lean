import MimoAllSNR.BitFirst.Moments
import MimoAllSNR.BitFirst.Overwrite

/-! Gaussian conditioning without random Gram inverses. Each query is
orthogonalized using the limiting scalar covariance. On bounded test
vectors perpendicular to the earlier pivots, resampling the earlier
projections has vanishing effect. -/

noncomputable section

open Filter Real

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

section

variable {ι : Type*} {l : Filter ι} {r d e : ι → ℕ}
  {x y z : Family d} {u : Family e} {A B : Matrices d e} {a : ℝ}

theorem Overlap.move (h : Overlap l r x (act r A u - act r B u) 0) :
    Overlap l r u (act r (dual A) x - act r (dual B) x) 0 := by
  refine Tendsto.congr (fun i => ?_) h
  simp only [dot, Pi.sub_apply, proj_sub, act]
  rw [proj_comm (x i), proj_comm (x i), ← projection_adjoint, ← projection_adjoint]
  rfl

theorem Overlap.replace (h : Overlap l r x y a) (g : Overlap l r x (z - y) 0) :
    Overlap l r x z a := by simpa only [add_sub_cancel] using h.add_zero g

end

variable {L s t : ℕ} {c : ℝ} {A : Rect L}

def assemble (c : ℝ) (t : ℕ) (A : Rect L) : Rect L :=
  fun z => sweep c t z.2.1 (A z)

def halfStep (c : ℝ) (t : ℕ) (A : Rect L) : Rect L :=
  dual (update (X c t) (rawY t) (dual A))

def stage (c : ℝ) (t : ℕ) (A : Rect L) : Rect L :=
  update (U c t) (rawX t) (halfStep c t A)

theorem assemble_succ (c : ℝ) (t : ℕ) (A : Rect L) :
    assemble c (t + 1) A = assemble c t (stage c t A) := rfl

structure Planted (c : ℝ) (t : ℕ) (A : Rect L) : Prop where
  ctrl : Controlled (likely L) M A
  forward : ∀ s < t, ∀ w : Row L, Bdd (likely L) M w →
    (∀ j < s, Overlap (likely L) M w (X c j) 0) →
    Overlap (likely L) M w (act M A (U c s) - X c s) 0
  backward : ∀ s < t, ∀ v : Col L, Bdd (likely L) M v →
    (∀ j ≤ s, Overlap (likely L) M v (U c j) 0) →
    Overlap (likely L) M v (act M (dual A) (X c s) - Y c s) 0

def Silent (c : ℝ) (t : ℕ) (A : Rect L) : Prop :=
  ∀ (v : Col L) (w : Row L), Bdd (likely L) M v → Bdd (likely L) M w →
    (∀ j < t, Overlap (likely L) M v (U c j) 0) →
    (∀ j < t, Overlap (likely L) M w (X c j) 0) →
    Overlap (likely L) M w (act M (assemble c t A) v - act M A v) 0

theorem conditioning (hc : 0 < c) (ht : t ≤ L) (hA : Controlled (likely L) M A) :
    Planted c t (assemble c t A) ∧ Silent c t A := by
  induction t generalizing A with
  | zero =>
    refine ⟨⟨hA, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, ?_⟩
    exact fun _ _ hv hw _ _ => orthogonal_error hw (hA.bdd hv).refl
  | succ t ih =>
    have ht' : t < L := ht
    have hj := energy_pos hc t
    have hu := U_energy hc ht'
    have hx := X_energy hc ht'
    have hb := rawX_bdd hc ht'
    have hd := rawY_bdd hc ht'
    have hh : Controlled (likely L) M (halfStep c t A) :=
      (hA.dual.update (X c t) hd).dual
    have hst : Controlled (likely L) M (stage c t A) := hh.update _ hb
    obtain ⟨hg, hprev⟩ := ih ht'.le hst
    have hpre (v : Col L) (w : Row L) (hv : Bdd (likely L) M v) (hw : Bdd (likely L) M w)
        (pv : ∀ j ≤ t, Overlap (likely L) M v (U c j) 0)
        (pw : ∀ j < t, Overlap (likely L) M w (X c j) 0) :
        Overlap (likely L) M w (act M (assemble c (t + 1) A) v - act M (halfStep c t A) v) 0 :=
      (hprev v w hv hw (fun j hj => pv j hj.le) pw).splice
        (orthogonal_error hw (update_orthogonal hh hu hj hb hv (pv t le_rfl)))
    refine ⟨⟨hg.ctrl, ?_, ?_⟩, ?_⟩
    · intro s hs w hw pw
      rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl | h
      · exact (hprev _ w hu.bdd hw (fun _ hj => U_orthogonal hc hj ht') pw).splice
          (orthogonal_error hw (update_hit (halfStep c s A) hu hj hb))
      exact hg.forward s h w hw pw
    · intro s hs v hv pv
      rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl | h
      · exact (hpre v _ hv hx.bdd pv (fun _ hj => X_orthogonal c hj ht')).move.splice
          (orthogonal_error hv (update_hit (dual A) hx hj hd))
      exact hg.backward s h v hv pv
    intro v w hv hw pv pw
    have h : Overlap (likely L) M v (act M (dual (halfStep c t A)) w - act M (dual A) w) 0 :=
      orthogonal_error hv (update_orthogonal hA.dual hx hj hd hw (pw t (by omega)))
    exact (hpre v w hv hw (fun j hj => pv j (by omega))
      (fun j hj => pw j (by omega))).splice h.move

/-- Inner products with *all* earlier pivots follow from the forward
constraints; the diagonal agrees because both innovations have energy `j`. -/
private theorem adjoint_pivots (hc : 0 < c) (h : Planted c L A) (hs : s ≤ t) (ht : t < L) :
    Overlap (likely L) M (U c s) (act M (dual A) (X c t) - (Y c t + U c t)) 0 := by
  have hw := h.forward s (hs.trans_lt ht) (X c t) (X_energy hc ht).bdd
    (fun _ hj => X_orthogonal c (hj.trans_le hs) ht)
  have hy := (Y_orthogonal hc hs ht).symm
  rcases hs.eq_or_lt with rfl | hst
  · have hx := ((X_energy hc ht).replace hw).symm.adjoint
    rw [add_comm (Y c s)]
    exact hx.sub_zero ((U_energy hc ht).add_zero hy)
  have hx := ((X_orthogonal c hst ht).replace hw).symm.adjoint
  exact hx.sub_zero (hy.add_zero (U_orthogonal hc hst ht).symm)

theorem adjoint_innovation (hc : 0 < c) (h : Planted c L A) (ht : t < L) :
    Coupled (likely L) M (act M (dual A) (X c t)) (Y c t + U c t) := by
  let e := act M (dual A) (X c t) - (Y c t + U c t)
  have hb := (Y_energy hc ht).bdd.add (U_energy hc ht).bdd
  have he : Bdd (likely L) M e := (h.ctrl.dual.bdd (X_energy hc ht).bdd).sub hb
  have hp (s) (hs : s ≤ t) : Overlap (likely L) M e (U c s) 0 :=
    (adjoint_pivots hc h hs ht).symm
  have hz := (h.backward t ht e he hp).sub_zero (hp t le_rfl)
  rw [sub_sub] at hz
  exact hz.coupled hb

theorem adjoint_equation (hc : 0 < c) (h : Planted c L A) (ht : t < L) :
    Coupled (likely L) M (act M (dual A) (residual c t)) (field c t + V c t) := by
  induction t with
  | zero =>
    have ha := adjoint_innovation hc h ht
    rw [← delta_row c ht, ← delta_col c ht, ← delta_input] at ha
    exact ha
  | succ t ih =>
    have ha := adjoint_innovation hc h ht
    rw [← delta_row c ht, ← delta_col c ht, ← delta_input, diff, diff, diff, act_sub, act_scale] at ha
    have hh := ha.add ((ih (by omega)).scale (shrink c t))
    change Coupled (likely L) M
      (act M (dual A) (residual c (t + 1)) - shrink c t • act M (dual A) (residual c t) +
        shrink c t • act M (dual A) (residual c t))
      (field c (t + 1) - shrink c t • field c t + (V c (t + 1) - shrink c t • V c t) +
        shrink c t • (field c t + V c t)) at hh
    rw [sub_add_cancel, smul_add, show ∀ a b c d : Col L,
      a - b + (c - d) + (b + d) = a + c by intros; abel] at hh
    exact hh

private theorem forward_test (h : Planted c L A) (ht : t < L) {w : Row L}
    (hw : Bdd (likely L) M w) (pw : ∀ j < t, Overlap (likely L) M w (X c j) 0) :
    Overlap (likely L) M w (act M A (V c t) - residual c t) 0 := by
  induction t with
  | zero =>
    have ha := h.forward 0 ht w hw pw
    rw [← delta_row c ht, ← delta_input] at ha
    exact ha
  | succ t ih =>
    have ha := h.forward (t + 1) ht w hw pw
    rw [← delta_row c ht, ← delta_input, diff, diff, act_sub, act_scale] at ha
    have hb := (ih (by omega) (fun j hj => pw j (by omega))).scale (shrink c t)
    rw [mul_zero, smul_sub] at hb
    have hh := ha.add_zero hb
    rw [show ∀ a b c d : Row L, a - b - (c - d) + (b - d) = a - c by intros; abel] at hh
    exact hh

theorem forward_initial (hc : 0 < c) (h : Planted c L A) (ht : 0 < L) :
    Coupled (likely L) M (act M A (V c 0)) (residual c 0) := by
  have hb := (residual_cov hc le_rfl ht).bdd
  exact (forward_test h ht ((h.ctrl.bdd (input_cov hc le_rfl ht.le).bdd).sub hb)
    (fun j hj => False.elim (Nat.not_lt_zero j hj))).coupled hb

/-- The mixed moment cancels the Onsager correction in every earlier
residual direction, not only the immediately preceding one. -/
theorem forward_equation (hc : 0 < c) (h : Planted c L A) (ht : t + 1 < L) :
    Coupled (likely L) M (act M A (V c (t + 1)) + onsager c t • residual c t)
      (residual c (t + 1)) := by
  have ht' : t < L := by omega
  let e := act M A (V c (t + 1)) + onsager c t • residual c t - residual c (t + 1)
  have hb := (residual_cov hc le_rfl ht).bdd
  have hv := (input_cov hc le_rfl ht.le).bdd
  have he : Bdd (likely L) M e :=
    ((h.ctrl.bdd hv).add ((residual_cov hc le_rfl ht').bdd.scale _)).sub hb
  have hp (j) (hj : j ≤ t) : Overlap (likely L) M e (residual c j) 0 := by
    have hu := ((mixed_cov hc hj ht').symm.add
      (input_cov hc (hj.trans (Nat.le_succ _)) ht.le).symm).transfer hv
        (adjoint_equation hc h (hj.trans_lt ht'))
    have hd := hu.symm.adjoint.add ((residual_cov hc hj ht').scale (onsager c t))
    rw [show -onsager c t * Scalar.variance c t + Scalar.variance c (t + 1) +
      onsager c t * Scalar.variance c t = Scalar.variance c (t + 1) by ring] at hd
    exact (hd.sub_zero (residual_cov hc (hj.trans (Nat.le_succ _)) ht)).symm
  have hw (j) (hj : j < t + 1) : Overlap (likely L) M e (X c j) 0 := by
    rw [← delta_row c (hj.trans ht)]
    cases j with
    | zero => exact hp 0 (by omega)
    | succ j =>
      have hz := (hp j (by omega)).scale (shrink c j)
      rw [mul_zero] at hz
      exact (hp _ (by omega : j + 1 ≤ t)).sub_zero hz
  have h₁ := (hp t le_rfl).scale (onsager c t)
  rw [mul_zero] at h₁
  have hf := (forward_test h ht he hw).add_zero h₁
  rw [sub_add_eq_add_sub] at hf
  exact hf.coupled hb

end MimoAllSNR.AllSNR.AMP.Innovation
