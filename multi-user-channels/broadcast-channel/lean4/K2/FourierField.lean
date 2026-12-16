module

public import K2.FourierPorts
public import K2.Catalogue.Shear

@[expose] public section

/-! The tensor catalogue and the actual scaled field pairing of the test. -/

noncomputable section
open Finset Module
open scoped Classical K2.Catalogue

namespace K2.FourierPFR

variable {E L J P K : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

set_option synthInstance.maxSize 1024

def ofTensor (A : Index L J → K2.Catalogue.Tensor E) : Catalogue L J E where
  Q i := K2.Catalogue.quadratic (A i)
  d := (finBasis F E).toDualEquiv
  D := K2.Catalogue.pencil A
  polar a j k h s v x y :=
    K2.Catalogue.polar_pair A (a,j,s) (a,k,s) (by simp [h]) v x y

theorem ofTensor_chart (A : Index L J → K2.Catalogue.Tensor E) (label : P → L) (τ : P → J)
    (x : Word P E) (i : P) :
    chart ((ofTensor A).pattern label τ) x i = K2.Catalogue.chart A (label i) (τ i) (x i) := by
  ext <;> simp [chart,shear,shift,upper,ofTensor,Catalogue.pattern,K2.Catalogue.chart,
    K2.Catalogue.shear]

section Field

variable [Field K] [Module K E]

/-- Any nonzero additive character works, in particular a nonzero
frequency times the absolute trace. The dual coordinates are binary. -/
theorem identify_dual (d : E ≃ₗ[F] Dual F E) (B : K2.Catalogue.Pairing K E)
    (r : K →+ F) (hr : r ≠ 0) :
    ∃ l : E ≃ₗ[F] E, ∀ w u, d w (l u) = r (B.form w u) := by
  have scalar : ∀ a : F, a = 0 ∨ a = 1 := by decide
  let T : E →ₗ[F] Dual F E := LinearMap.mk₂ F (fun u w => r (B.form w u))
    (by intros; simp) (by intro a u w; rcases scalar a with rfl|rfl <;> simp)
    (by intros; simp) (by intro a u w; rcases scalar a with rfl|rfl <;> simp)
  have ht : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro u hu
    by_contra hn
    obtain ⟨w,hw⟩ := B.full u hn
    apply hr
    refine AddMonoidHom.ext fun z => ?_
    have he : r (B.form ((z/B.form w u) • w) u) = 0 :=
      LinearMap.congr_fun hu ((z/B.form w u) • w)
    simpa [div_mul_cancel₀ _ hw] using he
  have equiv (f : E →ₗ[F] Dual F E) (hf : Function.Injective f) : Function.Bijective f :=
    ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hf⟩
  let D := LinearEquiv.ofBijective d.toLinearMap.flip
    (equiv _ (LinearMap.flip_injective_iff₁.mpr d.surjective))
  refine ⟨(LinearEquiv.ofBijective T (equiv _ ht)).trans D.symm, fun w u => ?_⟩
  exact LinearMap.congr_fun (D.apply_symm_apply (T u)) w

variable [Fintype P]

theorem phase_field (d : E ≃ₗ[F] Dual F E) (B : K2.Catalogue.Pairing K E)
    (r : P → K →+ F) (hr : ∀ i, r i ≠ 0) :
    ∃ l : P → E ≃ₗ[F] E, ∀ x y : Word P E,
      phase d l x y = ∑ i, r i ((K2.Catalogue.physical B).form (x i) (y i)) := by
  choose l hl using fun i => identify_dual d B (r i) (hr i)
  refine ⟨l,fun x y => ?_⟩
  rw [phase, LinearMap.mk₂_apply]
  apply sum_congr rfl
  intro i _
  simp only [cross,hl,K2.Catalogue.physical_apply,map_add]
  rw [B.symm (x i).1.1, B.symm (x i).2.1, add_comm]

theorem phase_trace (d : E ≃ₗ[F] Dual F E) (B : K2.Catalogue.Pairing K E)
    (r : K →+ F) (hr : r ≠ 0) (c : P → K) (hc : ∀ i, c i ≠ 0) :
    ∃ l : P → E ≃ₗ[F] E, ∀ x y : Word P E,
      phase d l x y = r (∑ i, c i * (K2.Catalogue.physical B).form (x i) (y i)) := by
  let f := fun i => r.comp (AddMonoidHom.mulLeft (c i))
  have hf (i : P) : f i ≠ 0 := by
    intro he
    apply hr
    refine AddMonoidHom.ext fun z => ?_
    have hz : r (c i * (z / c i)) = 0 := DFunLike.congr_fun he (z/c i)
    simpa [mul_div_cancel₀ _ (hc i)] using hz
  obtain ⟨l,hl⟩ := phase_field d B f hf
  exact ⟨l,fun x y => by rw [map_sum]; exact hl x y⟩

end Field

section Characters

open K2.Catalogue (Target Pairing physical)

variable [Field K] [Fintype K] [Fintype P] [DecidableEq P]

theorem field_character (K : Type) [Field K] [Module F K] : ∃ r : K →+ F, r ≠ 0 := by
  have h : ¬∀ f : Dual F K, f 1 = 0 :=
    fun he => one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F _).mp he)
  obtain ⟨f,hf⟩ := not_forall.mp h
  exact ⟨f.toAddMonoidHom,fun he => hf (DFunLike.congr_fun he 1)⟩

theorem field_sum (r : K →+ F) (hr : r ≠ 0) (x t : K) :
    (∑ a : K, sign (r (a*(x-t)))) = if x = t then (Fintype.card K : ℝ) else 0 := by
  by_cases h : x = t
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨z,hz⟩ : ∃ z, r z ≠ 0 := by
    by_contra! hn
    exact hr (AddMonoidHom.ext hn)
  have he := Equiv.sum_comp (Equiv.addRight (z / (x-t))) (fun a : K => sign (r (a*(x-t))))
  have hs : sign (r z) = -1 := ite_eq_right hz
  simp only [Equiv.coe_addRight,add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr h),
    map_add,sign_add,hs,← sum_mul] at he
  linarith

def coeff (r : K →+ F) (t : K) (a : Target K) : ℝ :=
  sign (r (-(a.val*t))) / Fintype.card K

theorem scalar_expansion (r : K →+ F) (hr : r ≠ 0) (x t : K) :
    (if x = t then (1:ℝ) else 0) - (Fintype.card K:ℝ)⁻¹ =
      ∑ a : Target K, coeff r t a * sign (r (a.val*x)) := by
  have he := field_sum r hr x t
  rw [K2.Catalogue.split_targets] at he
  have h (a : Target K) : coeff r t a * sign (r (a.val*x)) =
      sign (r (a.val*(x-t))) / Fintype.card K := by
    rw [coeff,div_mul_eq_mul_div,← sign_add,← map_add,mul_sub,sub_eq_add_neg,add_comm]
  simp only [h,← sum_div]
  simp only [zero_mul,map_zero,sign_zero] at he
  apply (eq_div_iff (by positivity)).mpr
  rw [sub_mul,inv_mul_cancel₀ (by positivity),ite_mul,one_mul,zero_mul]
  exact sub_eq_iff_eq_add.mpr he.symm

def weights (r : K →+ F) (t : P → K) (a : P → Target K) := ∏ i, coeff r (t i) (a i)

theorem weight_bound (r : K →+ F) (t : P → K) :
    ∑ a, |weights r t a| ≤ 1 := by
  have h : (Fintype.card (Target K):ℝ) ≤ Fintype.card K := by
    rw [K2.Catalogue.target_card]; linarith
  simp only [weights,abs_prod,coeff,abs_div,abs_sign,Nat.abs_cast,prod_const,card_univ,
    sum_const,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow,← mul_pow,mul_one_div]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr h)

omit [DecidableEq P] in
theorem sign_sum (f : P → F) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  classical
  induction (univ : Finset P) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

theorem center_product (r : K →+ F) (hr : r ≠ 0) (x t : P → K) :
    (∏ i, ((if x i = t i then (1:ℝ) else 0) - (Fintype.card K:ℝ)⁻¹)) =
      ∑ a : P → Target K, weights r t a * sign (r (∑ i, (a i).val * x i)) := by
  simp_rw [scalar_expansion r hr]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun a _ => by rw [prod_mul_distrib,map_sum,sign_sum]; rfl

variable [Module K E] [Fintype E] [Fintype J]

omit [DecidableEq P] in
theorem gate_norm :
    (∏ _i : P, Real.sqrt (Fintype.card (K2.Catalogue.Port E))) = volume P E := by
  rw [prod_const,card_univ,K2.Catalogue.port_card,Nat.cast_pow,Nat.cast_ofNat]
  apply (sq_eq_sq₀ (by positivity) volume_pos.le).mp
  rw [← pow_mul, Nat.mul_comm (Fintype.card P), pow_mul, Real.sq_sqrt (by positivity),
    ← pow_mul,volume,← pow_mul]
  congr 1
  ring

def gateEntry (A : Index L J → K2.Catalogue.Tensor E) (B : Pairing K E)
    (θ : L → J → Target K) (label : P → L) (τ : P → J) (x y : Word P E) : ℝ :=
  (∏ i, (physical B).gate (K2.Catalogue.chart A (label i) (τ i))
    (θ (label i) (τ i)).val (x i) (y i) / Fintype.card J) / volume P E

set_option maxHeartbeats 600000 in
theorem gate_expansion (A : Index L J → K2.Catalogue.Tensor E) (B : Pairing K E)
    (θ : L → J → Target K) (label : P → L) (τ : P → J) (r : K →+ F) (hr : r ≠ 0) :
    ∃ l : (P → Target K) → P → E ≃ₗ[F] E, ∀ x y : Word P E,
      gateEntry A B θ label τ x y = (Fintype.card (P → J):ℝ)⁻¹ *
        ∑ a, weights r (fun i => (θ (label i) (τ i)).val) a *
          (sign (phase (ofTensor A).d (l a) (chart ((ofTensor A).pattern label τ) x)
            (chart ((ofTensor A).pattern label τ) y)) / volume P E ^ 2) := by
  choose l hl using fun a : P → Target K => phase_trace (ofTensor A).d B r hr
    (fun i => (a i).val) (fun i => (a i).prop)
  refine ⟨l,fun x y => ?_⟩
  simp only [gateEntry,Pairing.gate,Matrix.of_apply,Pairing.hit]
  rw [prod_div_distrib,prod_div_distrib,gate_norm,prod_const,card_univ]
  simp only [hl,ofTensor_chart,← mul_div_assoc,← sum_div,← center_product r hr,
    Fintype.card_fun,Nat.cast_pow]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

omit [Fintype J] [FiniteDimensional F E] [Fintype E] [DecidableEq P] in
theorem phase_rect [DecidableEq (Word P E)] (B : Word P E →ₗ[F] Word P E →ₗ[F] F)
    (q : Shifts P E) (U V : Finset (Word P E)) :
    rect B (U.image (chart q)) (V.image (chart q)) / volume P E ^ 2 =
      ∑ x ∈ U, ∑ y ∈ V, sign (B (chart q x) (chart q y)) / volume P E ^ 2 := by
  have hi := (chart_involutive q).injective
  simp only [rect,sum_image hi.injOn,sum_div]
  rw [sum_comm]

theorem dominant {Z : Type} [Fintype Z] [Nonempty Z] (w f : Z → ℝ) (hw : ∑ z, |w z| ≤ 1) :
    ∃ z, |∑ i, w i * f i| ≤ |f z| := by
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun i => |f i|) univ_nonempty
  refine ⟨z,(abs_sum_le_sum_abs _ _).trans ?_⟩
  calc
    _ ≤ ∑ i, |w i| * |f z| := sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hw

set_option maxHeartbeats 750000 in
/-- A rectangle in the centered tensor is controlled by one phase on
that same rectangle, with all frequencies nonzero and no label loss. -/
theorem gate_phase [Module F K] [DecidableEq (Word P E)]
    (A : Index L J → K2.Catalogue.Tensor E) (B : Pairing K E)
    (θ : L → J → Target K) (label : P → L) (τ : P → J) (U V : Finset (Word P E)) :
    ∃ l : P → E ≃ₗ[F] E, |∑ x ∈ U, ∑ y ∈ V, gateEntry A B θ label τ x y| ≤
      (Fintype.card (P → J):ℝ)⁻¹ *
      |rect (phase (ofTensor A).d l) (U.image (chart ((ofTensor A).pattern label τ)))
        (V.image (chart ((ofTensor A).pattern label τ))) / volume P E ^ 2| := by
  obtain ⟨r,hr⟩ := field_character K
  obtain ⟨l,hl⟩ := gate_expansion A B θ label τ r hr
  let q := (ofTensor A).pattern label τ
  let f := fun a => rect (phase (ofTensor A).d (l a)) (U.image (chart q))
      (V.image (chart q)) / volume P E ^ 2
  let t := fun i => (θ (label i) (τ i)).val
  have : Nonempty (P → Target K) := ⟨fun _ => ⟨1,one_ne_zero⟩⟩
  obtain ⟨a,ha⟩ := dominant (weights r t) f (weight_bound r t)
  have he : (∑ x ∈ U, ∑ y ∈ V, gateEntry A B θ label τ x y) =
      (Fintype.card (P → J):ℝ)⁻¹ * ∑ a, weights r t a * f a := by
    simp only [hl,← mul_sum]
    congr 1
    simp only [f,phase_rect,mul_sum]
    rw [sum_comm (s := univ) (t := U)]
    exact sum_congr rfl fun x _ => sum_comm
  refine ⟨l a,?_⟩
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (P → J):ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem gate_loud [Module F K] [DecidableEq (Word P E)]
    (A : Index L J → K2.Catalogue.Tensor E) (B : Pairing K E)
    (θ : L → J → Target K) (label : P → L) (τ : P → J) (U V : Finset (Word P E)) {ε : ℝ}
    (h : (Fintype.card (P → J):ℝ)⁻¹ * ε < |∑ x ∈ U, ∑ y ∈ V, gateEntry A B θ label τ x y|) :
    ∃ l : P → E ≃ₗ[F] E, ε <
      |rect (phase (ofTensor A).d l) (U.image (chart ((ofTensor A).pattern label τ)))
        (V.image (chart ((ofTensor A).pattern label τ))) / volume P E ^ 2| := by
  obtain ⟨l,hl⟩ := gate_phase A B θ label τ U V
  exact ⟨l,lt_of_mul_lt_mul_left (h.trans_le hl) (by positivity)⟩

end Characters
end K2.FourierPFR

#print axioms K2.FourierPFR.ofTensor
#print axioms K2.FourierPFR.ofTensor_chart
#print axioms K2.FourierPFR.phase_trace
#print axioms K2.FourierPFR.gate_expansion
#print axioms K2.FourierPFR.gate_phase
#print axioms K2.FourierPFR.gate_loud
