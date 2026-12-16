module

public import K2.Catalogue.Source

@[expose] public section

/-! A finite certificate for catalogue search: compare counts of distinct
binary rows and traces of rational matrices, without computing real norms. -/

open Finset Matrix Module
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

section Rows

variable {I E : Type} [AddCommGroup E] [Module F E] [Fintype E]

def rowCount (B : Form E) := (univ.image fun x => B x).card

def rankTests (A : I → Tensor E) (e : ℕ) : Prop :=
  (∀ (t : Kind I) (v : E), v ≠ 0 → Fintype.card E ≤ rowCount (pencil A t v) * 2^e) ∧
  ∀ i j : Kind I, i ≠ j → ∀ T : E ≃ₗ[F] E,
    (univ.filter fun v => ∃ w,
      rowCount (pencil A i v + pull (pencil A j w) T.toLinearMap)^10 ≤ Fintype.card E).card ^ 2 ≤
        Fintype.card E

variable [FiniteDimensional F E]

theorem rowCount_eq (B : Form E) : rowCount B = 2^rk B := by
  have h : (univ.image fun x => B x) = (LinearMap.range B : Set (Dual F E)).toFinset := by
    ext v
    simp [LinearMap.mem_range]
  rw [rowCount, h, Set.toFinset_card]
  exact (congrArg (fun i : Fintype (LinearMap.range B) => @Fintype.card _ i)
    (Subsingleton.elim _ _)).trans (binary_card (E := LinearMap.range B))

theorem rankTests_iff (A : I → Tensor E) (e : ℕ) :
    rankTests A e ↔ Property1 A e ∧ Property2 A := by
  have h (B : Form E) : rowCount B ^ 10 ≤ Fintype.card E ↔ 10 * rk B ≤ finrank F E := by
    rw [rowCount_eq, ← pow_mul, mul_comm _ 10, binary_card (E := E),
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  have h' (B : Form E) : Fintype.card E ≤ rowCount B * 2^e ↔ finrank F E ≤ rk B + e := by
    rw [rowCount_eq, ← pow_add, binary_card (E := E), Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  simp only [rankTests, h, h']
  simp only [Property1, Property2, witnesses, binary_card (E := E)]

end Rows

section Trace

variable {V : Type} [Fintype V] [DecidableEq V]

theorem cast_trace_pow (M : Matrix V V ℚ) (n : ℕ) :
    (((M^n).trace : ℚ) : ℝ) = (((Rat.castHom ℝ).mapMatrix M)^n).trace := by
  change (Rat.castHom ℝ) _ = _
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow]

theorem trace_slack [Nonempty V] (A : Matrix V V ℝ) {d : ℕ} (hd : 0 < d)
    (hV : Fintype.card V = 2^(4*d)) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖A‖ ≤ (8 * d + 1 : ℝ) * c) :
    (A^(2*d)).trace ≤ (100 * (d:ℝ)^2 * c)^(2*d) := by
  have hv : (Fintype.card V : ℝ) = 4^(2*d) := by
    rw [hV, Nat.cast_pow, Nat.cast_ofNat, show 4*d = 2*(2*d) by ring, pow_mul]
    norm_num
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (trace_upper _).trans
  apply (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (Nat.cast_nonneg _)).trans
  rw [hv, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hc

end Trace

variable {K H J L : Type} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [Fintype H] [Fintype J] [Nonempty J]

def PortTest.ratKernel (M : PortTest L H) (p : ℕ) (l : L) : Matrix (H × H) (H × H) ℚ :=
  Matrix.of fun x y => (M.pay l x y - (p:ℚ)⁻¹) / Fintype.card H

variable [DecidableEq H]

def PortTest.traceTest (M : PortTest L H) (p t d : ℕ) (l : L) : Prop :=
  ((M.ratKernel p l)^(2*d)).trace ≤ (100 * (d:ℚ)^2 * ((t:ℚ)^2)⁻¹)^(2*d)

namespace Pairing

variable (B : Pairing K (H × H)) (U : L → J → Equiv.Perm (H × H)) (θ : L → J → Target K)

theorem kernel_cast (l : L) :
    (Rat.castHom ℝ).mapMatrix ((B.scalar U θ).ratKernel (Fintype.card K) l) =
      (Fintype.card J : ℝ)⁻¹ • ∑ j, B.gate (U l j) (θ l j).val := by
  ext x y
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  change (((B.scalar U θ).ratKernel (Fintype.card K) l x y : ℚ) : ℝ) = _
  rw [PortTest.ratKernel, Matrix.of_apply, Rat.cast_div, Rat.cast_sub, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_natCast, scalar_entry, add_sub_cancel_left,
    Fintype.card_prod, Nat.cast_mul, ← sq, Real.sqrt_sq (by positivity)]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem traceTest_iff (hp : Fintype.card K = Fintype.card J ^ 3) (l : L) (d : ℕ) :
    (B.scalar U θ).traceTest (Fintype.card K) (Fintype.card J) d l ↔
      (((Fintype.card J : ℝ)⁻¹ • ∑ j, B.gate (U l j) (θ l j).val) ^ (2*d)).trace ≤
        (100 * (d:ℝ)^2 * price K J)^(2*d) := by
  rw [PortTest.traceTest, ← Rat.cast_le (K := ℝ), cast_trace_pow, kernel_cast, price_cube hp]
  push_cast
  rfl

theorem norm_of_traceTest (hp : Fintype.card K = Fintype.card J ^ 3) (l : L)
    {d : ℕ} (hd : 0 < d) (h : (B.scalar U θ).traceTest (Fintype.card K) (Fintype.card J) d l) :
    ‖(Fintype.card J : ℝ)⁻¹ • ∑ j, B.gate (U l j) (θ l j).val‖ ≤
      100 * (d:ℝ)^2 * price K J := by
  have hh := hermitian_sum (fun j => B.gate (U l j) (θ l j).val) (fun _ => B.hermitian _ _)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold price; positivity)
    (by positivity : 2*d ≠ 0)).mp
  exact (norm_pow_le_trace _ (hh.smul (by simp [IsSelfAdjoint])) d).trans
    ((B.traceTest_iff U θ hp l d).mp h)

end Pairing

section Certificates

variable {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [Fintype E] [Module K E] (B : Pairing K E) (A : Index L J → Tensor E)

def Certificate (θ : L → J → Target K) (e d : ℕ) : Prop :=
  rankTests A e ∧ ∀ l, ((physical B).scalar (chart A) θ).traceTest
    (Fintype.card K) (Fintype.card J) d l

theorem Certificate.good {θ : L → J → Target K} {e d : ℕ}
    (hp : Fintype.card K = Fintype.card J^3) (hd : 0 < d) (he : finrank F E = d)
    (h : Certificate B A θ e d) : Good B A θ e := by
  subst d
  obtain ⟨h₁,h₂⟩ := (rankTests_iff A e).mp h.1
  exact ⟨h₁,h₂,fun _ _ => (physical B).individual_norm _ _,
    fun l => (physical B).norm_of_traceTest (chart A) θ hp l hd (h.2 l)⟩

theorem exists_certificate {e d : ℕ} (h₁ : Property1 A e) (h₂ : Property2 A)
    (hp : Fintype.card K = Fintype.card J^3) (ht : 2 ≤ Fintype.card J)
    (hd : 0 < d) (he : finrank F E = d) : ∃ θ, Certificate B A θ e d := by
  have hV : Fintype.card (Port E) = 2^(4*d) := by rw [port_card, he]
  choose θ hθ using fun l => (physical B).choose_targets_sharp (chart A l) hp ht hd hV
  refine ⟨θ,(rankTests_iff A e).mpr ⟨h₁,h₂⟩, fun l => ?_⟩
  exact ((physical B).traceTest_iff (chart A) θ hp l d).mpr
    (trace_slack _ hd hV (by unfold price; positivity) (hθ l))

end Certificates

theorem source_certified (T : SubgroupTestValue.SubgroupTestData) (η : ℕ) :
    ∃ C : SourceBook T η, Certificate (blockDot (scale (width T η))) C.A C.θ
      ((3*scale (width T η))^3) ((3*scale (width T η))^4) := by
  obtain ⟨C⟩ := source_exists T η
  have hr := scale_large (width_min T η)
  have hd : 0 < (3*scale (width T η))^4 := by positivity
  obtain ⟨θ,hθ⟩ := exists_certificate (blockDot _) C.A C.good.one C.good.two (field_cube hr)
    (secret_large hr) hd (block_rank hr)
  exact ⟨⟨C.A,θ,hθ.good _ _ (field_cube hr) hd (block_rank hr)⟩,hθ⟩

#print axioms rankTests_iff
#print axioms Pairing.traceTest_iff
#print axioms Certificate.good
#print axioms source_certified

end K2.Catalogue
