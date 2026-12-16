module

public import K2.Catalogue.Quadratics
public import K2.Catalogue.Norm

@[expose] public section

/-! Physical coordinates `((u₀,w₀),(u₁,w₁))`. The shear at each slot reads
only the opposite U-coordinate, and does not change either U-coordinate. -/

open Module Matrix
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 1024

abbrev Half (E : Type) := E × E
abbrev Port (E : Type) := Half E × Half E
abbrev Index (L J : Type) := L × J × Bool

variable {E K L J : Type} [Field K] [AddCommGroup E]

def shear (Q : Bool → E → E) : Equiv.Perm (Port E) where
  toFun x := ((x.1.1, x.1.2 + Q true x.2.1), (x.2.1, x.2.2 + Q false x.1.1))
  invFun x := ((x.1.1, x.1.2 - Q true x.2.1), (x.2.1, x.2.2 - Q false x.1.1))
  left_inv x := by simp
  right_inv x := by simp

def dot (K : Type) [Field K] (m : ℕ) : Pairing K (Fin m → K) where
  form := dotProductBilin K K
  symm := dotProduct_comm
  full y hy := by
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
    refine ⟨Pi.single i 1, ?_⟩
    change Pi.single i (1:K) ⬝ᵥ y ≠ 0
    rw [single_dotProduct, one_mul]
    exact hi

section Physical
variable [Module K E] (B : Pairing K E)

def physical : Pairing K (Port E) where
  form := LinearMap.mk₂ K (fun x y : Port E =>
    B.form x.1.1 y.1.2 + B.form x.1.2 y.1.1 + B.form x.2.1 y.2.2 + B.form x.2.2 y.2.1)
    (by intros; simp; ring) (by intros; simp [mul_add])
    (by intros; simp; ring) (by intros; simp [mul_add])
  symm x y := by
    simp only [LinearMap.mk₂_apply]
    rw [B.symm x.1.1, B.symm x.1.2, B.symm x.2.1, B.symm x.2.2]
    ring
  full y hy := by
    by_contra! h
    apply hy
    have null (z : E) (hz : ∀ x, B.form x z = 0) : z = 0 := by
      by_contra hn
      obtain ⟨x,hx⟩ := B.full z hn
      exact hx (hz x)
    apply Prod.ext <;> apply Prod.ext <;> apply null <;> intro x
    · simpa using h ((0,x),(0,0))
    · simpa using h ((x,0),(0,0))
    · simpa using h ((0,0),(0,x))
    · simpa using h ((0,0),(x,0))

theorem physical_apply (x y : Port E) :
    (physical B).form x y =
      B.form x.1.1 y.1.2 + B.form x.2.1 y.2.2 + (B.form x.1.2 y.1.1 + B.form x.2.2 y.2.1) := by
  simp only [physical, LinearMap.mk₂_apply]
  ring

end Physical

variable [Module F E] [FiniteDimensional F E]

def chart (A : Index L J → Tensor E) (l : L) (j : J) : Equiv.Perm (Port E) :=
  shear (fun h => quadratic (A (l,j,h)))

variable [Fintype E] [Fintype L] [Fintype J]

theorem port_card : Fintype.card (Port E) = 2^(4 * finrank F E) := by
  simp only [Port, Half, Fintype.card_prod, binary_card (E := E), ← pow_add]
  ring_nf

theorem kind_bound {a d : ℕ} (ha : Fintype.card (Index L J) ≤ 2^a) (hd : 2*a ≤ d) :
    Fintype.card (Kind (Index L J)) ≤ 2^d := by
  unfold Kind
  rw [Fintype.card_finset_len]
  apply (Nat.choose_le_pow _ _).trans
  apply (Nat.pow_le_pow_left ha 2).trans
  rw [← pow_mul, mul_comm a]
  exact Nat.pow_le_pow_right (by decide) hd

theorem error_budget {m : ℕ} (hm : 6 ≤ m) :
    4 * m^4 ≤ m^3/2 * (m^3/2) := by
  have h : 2*m^2 ≤ m^3/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (show 2 * m^2 * 2 = m^2 * 4 by ring).le.trans
      ((Nat.mul_le_mul_left _ (show 4 ≤ m by omega)).trans_eq (by ring))
  exact (show 4 * m^4 = 2*m^2 * (2*m^2) by ring).le.trans (Nat.mul_le_mul h h)

variable [Fintype K] [Module K E]

structure Good (B : Pairing K E) (A : Index L J → Tensor E) (θ : L → J → Target K) (e : ℕ) : Prop where
  one : Property1 A e
  two : Property2 A
  individual : ∀ l j, ‖(physical B).gate (chart A l j) (θ l j).val‖ ≤
    (Real.sqrt (Fintype.card K))⁻¹
  average : ∀ l, ‖(Fintype.card J : ℝ)⁻¹ •
    (∑ j, (physical B).gate (chart A l j) (θ l j).val)‖ ≤ 100 * (finrank F E : ℝ)^2 * price K J

omit [Fintype L] in
theorem Good.individual_sq {B : Pairing K E} {A : Index L J → Tensor E}
    {θ : L → J → Target K} {e : ℕ} (h : Good B A θ e) (l : L) (j : J) :
    ‖(physical B).gate (chart A l j) (θ l j).val‖ ^ 2 ≤ (Fintype.card K : ℝ)⁻¹ := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (h.individual l j) 2).trans_eq
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem exists_catalogue [Nonempty J] (B : Pairing K E) {r : ℕ} (hr : 2 ≤ r)
    (hd : finrank F E = (3*r)^4) (hp : Fintype.card K = Fintype.card J ^ 3)
    (ht : 2 ≤ Fintype.card J) (hi : Fintype.card (Index L J) ≤ 2^(2*r)) :
    ∃ (A : Index L J → Tensor E) (θ : L → J → Target K), Good B A θ ((3*r)^3) := by
  have hm : 6 ≤ 3*r := by omega
  have hlo : 256 ≤ finrank F E := by
    rw [hd]
    exact (by decide : 256 ≤ 6^4).trans (Nat.pow_le_pow_left hm _)
  have hsize : 2 * (2*r) ≤ finrank F E := by
    rw [hd]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 3*r) (by decide : 2 ≤ 4))
    nlinarith
  obtain ⟨A,h₁,h₂⟩ := exists_quadratics (e := (3*r)^3) (by rw [hd]; exact error_budget hm)
    hlo (kind_bound hi hsize)
  obtain ⟨θ,hθ⟩ := (physical B).norm_catalogue (chart A) hp ht (by omega : 0 < finrank F E) port_card
  exact ⟨A,θ,h₁,h₂,fun l => (hθ l).1, fun l => (hθ l).2⟩

#print axioms exists_catalogue

end K2.Catalogue
