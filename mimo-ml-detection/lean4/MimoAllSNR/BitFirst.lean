import MimoAllSNR.GenieBound
import MimoAllSNR.BitFirst.Scalar

/-!
Bit-first estimates and the one-bit converse. The design can be rectangular,
so the bounds also apply to the training rows. `field A v x` uses the
normalization of (3) in `paper/paper.tex`; on the physical design the field
is multiplied by the effective SNR. None of the support estimates requires
independence between a candidate and the data used to obtain it.
-/

noncomputable section

namespace MimoAllSNR.BitFirst

abbrev Design (m n : ℕ) := Fin m → Vec n

variable {m n k : ℕ}

def applyA (A : Design m n) (u : Vec n) : Vec m := fun r => ∑ j, A r j * u j

def applyAT (A : Design m n) (u : Vec m) : Vec n := fun i => ∑ r, A r i * u r

def predict (A : Design m n) (x : Word n) := applyA A (fun j => signVal (x j))

def gram (A : Design m n) (i j : Fin n) := ∑ r, A r i * A r j

def offGram (A : Design m n) (i j : Fin n) := if j = i then 0 else gram A i j

def leastSquares (A : Design m n) (v : Vec m) (x : Word n) :=
  sqNorm (v - predict A x)

def field (A : Design m n) (v : Vec m) (x : Word n) : Vec n :=
  fun i => gram A i i * signVal (x i) + applyAT A (v - predict A x) i

def parallel (A : Design m n) (v : Vec m) (x : Word n) : Word n :=
  fun i => hard (field A v x i)

def physical (ρ : ℝ) (H : Channel n) : Design n n :=
  fun r i => Real.sqrt (ρ / n) * H r i

theorem predict_physical (ρ : ℝ) (H : Channel n) (x : Word n) :
    predict (physical ρ H) x = signal ρ H x := by
  funext r
  simp [predict, applyA, physical, signal, Finset.mul_sum, mul_assoc]

theorem cost_eq_leastSquares (ρ : ℝ) (z : Observation n) (x : Word n) :
    cost ρ z x = leastSquares (physical ρ z.1) z.2 x := by
  rw [leastSquares, predict_physical]
  rfl

theorem gram_symm (A : Design m n) (i j : Fin n) : gram A i j = gram A j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem predict_smul (A : Design m n) (x : Word n) (c : ℝ) :
    predict (c • A) x = c • predict A x := by
  funext r
  simp [predict, applyA, Finset.mul_sum, mul_assoc]

theorem field_scaled (A : Design m n) (v : Vec m) (x : Word n) (c : ℝ) (i : Fin n) :
    field (c • A) (c • v) x i = c ^ 2 * field A v x i := by
  simp only [field, gram, applyAT, Pi.sub_apply, predict_smul, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem parallel_scaled (A : Design m n) (v : Vec m) (x : Word n) {c : ℝ} (hc : c ≠ 0) :
    parallel (c • A) (c • v) x = parallel A v x := by
  funext i
  simp [parallel, field_scaled, hard, mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hc)]

def unitDesign (H : Design m n) : Design m n := (Real.sqrt m)⁻¹ • H

def scaledData (s : ℝ) (y : Vec m) := (Real.sqrt s)⁻¹ • y

theorem physical_eq_smul (ρ : ℝ) (H : Channel n) :
    physical ρ H = Real.sqrt ρ • unitDesign H := by
  funext r i
  simp [physical, unitDesign, div_eq_mul_inv, mul_assoc]

theorem scaled_observe {ρ : ℝ} (hρ : 0 < ρ) (H : Channel n) (x : Word n) (w : Vec n) :
    scaledData ρ (observe ρ H x w) = predict (unitDesign H) x + scaledData ρ w := by
  rw [observe, ← predict_physical, physical_eq_smul, predict_smul, scaledData,
    smul_add, inv_smul_smul₀ (by positivity)]
  rfl

theorem cost_normalized {ρ : ℝ} (hρ : 0 < ρ) (z : Observation n) (x : Word n) :
    cost ρ z x = ρ * leastSquares (unitDesign z.1) (scaledData ρ z.2) x := by
  have h : z.2 - predict (physical ρ z.1) x =
      Real.sqrt ρ • (scaledData ρ z.2 - predict (unitDesign z.1) x) := by
    rw [smul_sub, scaledData, smul_inv_smul₀ (by positivity), physical_eq_smul, predict_smul]
  rw [cost_eq_leastSquares, leastSquares, h]
  simp only [leastSquares, sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hρ.le,
    Finset.mul_sum]

theorem field_normalized {ρ : ℝ} (hρ : 0 < ρ) (H : Channel n) (y : Vec n) (x : Word n)
    (i : Fin n) : field (physical ρ H) y x i =
      ρ * field (unitDesign H) (scaledData ρ y) x i := by
  have h := field_scaled (unitDesign H) (scaledData ρ y) x (Real.sqrt ρ) i
  rw [← physical_eq_smul, scaledData, smul_inv_smul₀ (by positivity), Real.sq_sqrt hρ.le] at h
  exact h

theorem parallel_normalized {ρ : ℝ} (hρ : 0 < ρ) (H : Channel n) (y : Vec n) :
    parallel (physical ρ H) y = parallel (unitDesign H) (scaledData ρ y) := by
  funext x i
  simp [parallel, field_normalized hρ, hard, mul_nonneg_iff_of_pos_left hρ]

theorem predict_flip (A : Design m n) (s x : Word n) :
    predict (flipColumns s A) (flipWord s x) = predict A x := by
  funext r
  simp only [predict, applyA, flipColumns, signVal_flipWord, ← mul_assoc]
  simp [mul_assoc]

theorem field_flip (A : Design m n) (v : Vec m) (s x : Word n) (i : Fin n) :
    field (flipColumns s A) v (flipWord s x) i = signVal (s i) * field A v x i := by
  have hg : gram (flipColumns s A) i i = gram A i i := by
    unfold gram flipColumns
    exact Finset.sum_congr rfl fun r _ => by rw [mul_mul_mul_comm, signVal_mul_self, mul_one]
  rw [field, field, hg, predict_flip, signVal_flipWord, mul_add, mul_left_comm]
  congr 1
  simp [applyAT, flipColumns, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem parallel_flip_of_ne_zero (A : Design m n) (v : Vec m) (s x : Word n)
    (hne : ∀ i, field A v x i ≠ 0) :
    parallel (flipColumns s A) v (flipWord s x) = flipWord s (parallel A v x) := by
  funext i
  unfold parallel
  rw [field_flip, flipWord]
  cases s i <;> rcases (hne i).lt_or_gt with h | h <;> simp [signVal, hard, h.le, h.not_ge]

theorem field_expand (A : Design m n) (v : Vec m) (x : Word n) (i : Fin n) :
    field A v x i = applyAT A v i - ∑ j, offGram A i j * signVal (x j) := by
  have hp : applyAT A (predict A x) i = ∑ j, gram A i j * signVal (x j) := by
    simp only [applyAT, predict, applyA, gram, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hs : applyAT A (v - predict A x) i = applyAT A v i - applyAT A (predict A x) i := by
    simp [applyAT, mul_sub, Finset.sum_sub_distrib]
  have hd : (∑ j, gram A i j * signVal (x j)) =
      (∑ j, offGram A i j * signVal (x j)) + gram A i i * signVal (x i) := by
    rw [← Finset.sum_erase_add _ (fun j => gram A i j * signVal (x j)) (Finset.mem_univ i),
      ← Finset.sum_erase _ (a := i) (f := fun j => offGram A i j * signVal (x j))
        (by simp [offGram])]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [offGram, Finset.ne_of_mem_erase hj]
  rw [field, hs, hp, hd]
  ring

def perturb (A : Design m n) (truth x : Word n) : Vec n :=
  fun i => 2 * ∑ j ∈ errors x truth, offGram A i j * signVal (truth j)

theorem field_decompose (A : Design m n) (v : Vec m) (truth x : Word n) (i : Fin n) :
    field A v x i = field A v truth i + perturb A truth x i := by
  have h : (∑ j, offGram A i j * signVal (truth j)) - (∑ j, offGram A i j * signVal (x j)) =
      perturb A truth x i := by
    rw [← Finset.sum_sub_distrib, perturb, errors, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases truth j <;> cases x j <;> simp [signVal] <;> ring
  rw [field_expand, field_expand, ← h]
  ring

theorem field_at_truth (A : Design m n) (η : Vec m) (truth : Word n) (i : Fin n) :
    field A (predict A truth + η) truth i =
      gram A i i * signVal (truth i) + applyAT A η i := by
  simp [field]

/-- Equation (4), with the signs absorbed and `η = w / √s`. -/
theorem field_all_plus (A : Design m n) (η : Vec m) (x : Word n) (i : Fin n) :
    field A (predict A (fun _ => true) + η) x i =
      gram A i i + applyAT A η i + 2 * ∑ j ∈ errors x (fun _ => true), offGram A i j := by
  rw [field_decompose _ _ (fun _ => true), field_at_truth]
  simp [perturb, signVal]

theorem field_toggle (A : Design m n) (v : Vec m) (x : Word n) (i j : Fin n) :
    field A v (toggle i x) j = field A v x j + 2 * offGram A j i * signVal (x i) := by
  have he : errors (toggle i x) x = {i} := by
    ext l
    by_cases hl : l = i
    · subst l
      cases hx : x i <;> simp [errors, hx]
    · simp [errors, toggle_other i x hl, hl]
  rw [field_decompose _ _ x]
  simp [perturb, he, mul_assoc]

theorem predict_toggle (A : Design m n) (x : Word n) (i : Fin n) (r : Fin m) :
    predict A (toggle i x) r = predict A x r - 2 * A r i * signVal (x i) := by
  have hs : ∑ j, (A r j * signVal (toggle i x j) - A r j * signVal (x j)) =
      A r i * (-signVal (x i)) - A r i * signVal (x i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · exact fun j _ hj => by rw [toggle_other _ _ hj, sub_self]
  rw [Finset.sum_sub_distrib] at hs
  unfold predict applyA
  linear_combination hs

theorem leastSquares_toggle (A : Design m n) (v : Vec m) (x : Word n) (i : Fin n) :
    leastSquares A v (toggle i x) - leastSquares A v x =
      4 * signVal (x i) * field A v x i := by
  unfold leastSquares sqNorm field gram applyAT
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.sub_apply, predict_toggle]
  ring

/-- The final two-neighbor comparison in `paper/paper.tex`, including the cross term. -/
theorem leastSquares_toggle_pair (A : Design m n) (v : Vec m) (x : Word n)
    {i j : Fin n} (hij : i ≠ j) :
    leastSquares A v (toggle j (toggle i x)) - leastSquares A v x =
      4 * (signVal (x i) * field A v x i + signVal (x j) * field A v x j +
        2 * signVal (x i) * signVal (x j) * gram A i j) := by
  rw [← sub_add_sub_cancel _ (leastSquares A v (toggle i x)), leastSquares_toggle,
    leastSquares_toggle, field_toggle, toggle_other _ _ hij.symm, offGram,
    ite_eq_right hij, gram_symm A j i]
  ring

theorem hard_mul_nonneg (u : ℝ) : 0 ≤ signVal (hard u) * u := by
  by_cases h : 0 ≤ u
  · simp [hard, signVal, h]
  · simp [hard, signVal, h, (le_of_not_ge h)]

theorem hard_eq_of_pos {u : ℝ} {b : Bool} (h : 0 < signVal b * u) : hard u = b := by
  cases b <;> simp [signVal] at h
  · simp [hard, h.not_ge]
  · simp [hard, h.le]

theorem signed_nonpos_of_error {u : ℝ} {b : Bool} (h : hard u ≠ b) :
    signVal b * u ≤ 0 := le_of_not_gt (fun hp => h (hard_eq_of_pos hp))

theorem genie_eq_parallel (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    genie ρ i x z = parallel (physical ρ z.1) z.2 x i := by
  have h := leastSquares_toggle (physical ρ z.1) z.2 x i
  rw [genie_formula, cost_eq_leastSquares, cost_eq_leastSquares]
  unfold parallel hard
  cases hx : x i <;> simp [hx, signVal] at h ⊢ <;> constructor <;> intro <;> linarith

theorem best_response (A : Design m n) (v : Vec m) (x : Word n)
    (h : ∀ y, leastSquares A v x ≤ leastSquares A v y) (i : Fin n) :
    0 ≤ signVal (x i) * field A v x i := by
  have ht := sub_nonneg.mpr (h (toggle i x))
  rw [leastSquares_toggle, mul_assoc] at ht
  linarith

theorem fixed_of_strict (A : Design m n) (v : Vec m) (x : Word n)
    (h : ∀ i, leastSquares A v x < leastSquares A v (toggle i x)) : parallel A v x = x := by
  funext i
  apply hard_eq_of_pos
  have ht := sub_pos.mpr (h i)
  rw [leastSquares_toggle, mul_assoc] at ht
  linarith

theorem ml_fixed_of_unique (ρ : ℝ) (z : Observation n)
    (hu : ∀ x, IsML ρ z x → x = jointML n ρ z) :
    parallel (physical ρ z.1) z.2 (jointML n ρ z) = jointML n ρ z := by
  apply fixed_of_strict
  intro i
  rw [← cost_eq_leastSquares, ← cost_eq_leastSquares]
  refine lt_of_le_of_ne (jointML_spec ρ z _) fun h => ?_
  exact toggle_ne _ _ (hu _ (fun y => h ▸ jointML_spec ρ z y))

/-! Restricted Gram control, with the diagonal removed only after restriction. -/

def centered (A : Design m n) (i j : Fin n) : ℝ :=
  gram A i j - if j = i then 1 else 0

def restrictedAction (A : Design m n) (U : Finset (Fin n)) (z : Vec n) (i : Fin n) :=
  ∑ j ∈ U, centered A i j * z j

/-- Squared Euclidean operator bound (6) on every support of size at most `2k`. -/
def RestrictedGram (A : Design m n) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ U : Finset (Fin n), U.card ≤ 2 * k → ∀ z : Vec n,
    ∑ i ∈ U, (restrictedAction A U z i) ^ 2 ≤ δ ^ 2 * ∑ i ∈ U, (z i) ^ 2

variable {A : Design m n} {δ : ℝ}

theorem RestrictedGram.diagonal (hR : RestrictedGram A k δ) (hk : 0 < k) (i : Fin n) :
    centered A i i ^ 2 ≤ δ ^ 2 := by
  simpa [restrictedAction] using hR {i} (by simp; omega) (fun _ => 1)

def errorVector (truth x : Word n) : Vec n :=
  fun j => if j ∈ errors x truth then signVal (truth j) else 0

theorem errorVector_norm (truth x : Word n) {U : Finset (Fin n)} (hU : errors x truth ⊆ U) :
    (∑ j ∈ U, (errorVector truth x j) ^ 2) = (errors x truth).card := by
  simp only [errorVector, ite_pow, signVal_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hU]
  simp

theorem restrictedAction_error (A : Design m n) (truth x : Word n) {U : Finset (Fin n)}
    (hU : errors x truth ⊆ U) (i : Fin n) :
    perturb A truth x i = 2 * (restrictedAction A U (errorVector truth x) i -
      centered A i i * errorVector truth x i) := by
  have h : restrictedAction A U (errorVector truth x) i =
      ∑ j ∈ errors x truth, centered A i j * signVal (truth j) := by
    simp only [restrictedAction, errorVector, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hU]
  rw [h, perturb]
  congr 1
  apply eq_sub_iff_add_eq.mpr
  have hd : centered A i i * errorVector truth x i =
      ∑ j ∈ errors x truth, if j = i then centered A i j * signVal (truth j) else 0 := by
    simp [errorVector, mul_ite]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i <;> simp [offGram, hj, centered]

/-- On `U = S ∪ J` use `(u-v)² ≤ 2u² + 2v²` for the restricted action
and the diagonal action. The factor 2 in the update gives `16δ² |S|`. -/
theorem RestrictedGram.perturb_energy (hR : RestrictedGram A k δ) (hk : 0 < k)
    (truth x : Word n) (hs : (errors x truth).card ≤ k)
    (J : Finset (Fin n)) (hJ : J.card ≤ k) :
    ∑ i ∈ J, (perturb A truth x i) ^ 2 ≤ 16 * δ ^ 2 * (errors x truth).card := by
  let U := errors x truth ∪ J
  have hU : U.card ≤ 2 * k := (Finset.card_union_le _ _).trans (by omega)
  have hu : errors x truth ⊆ U := Finset.subset_union_left
  let z := errorVector truth x
  have ha := hR U hU z
  have hd : (∑ i ∈ U, (centered A i i * z i) ^ 2) ≤ δ ^ 2 * ∑ i ∈ U, (z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hR.diagonal hk i) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ U, (perturb A truth x i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg _
    _ ≤ ∑ i ∈ U, (8 * (restrictedAction A U z i) ^ 2 + 8 * (centered A i i * z i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [restrictedAction_error _ _ _ hu]
      dsimp only [z]
      nlinarith [sq_nonneg (restrictedAction A U (errorVector truth x) i +
        centered A i i * errorVector truth x i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hz : (∑ j ∈ U, z j ^ 2) = (errors x truth).card := errorVector_norm _ _ hu
      rw [hz] at ha hd
      linarith

theorem RestrictedGram.perturb_site (hR : RestrictedGram A k δ) (hk : 0 < k)
    (truth x : Word n) (hs : (errors x truth).card ≤ k) (i : Fin n) :
    (perturb A truth x i) ^ 2 ≤ 16 * δ ^ 2 * (errors x truth).card := by
  simpa using hR.perturb_energy hk truth x hs {i} (by simp; omega)

/-- It suffices to test *small* subsets, even when `T` is data dependent. -/
theorem threshold_count {T : Finset (Fin n)} {u : Vec n} {a E : ℝ}
    (ha : 0 ≤ a) (hm : ∀ i ∈ T, a ≤ |u i|)
    (he : ∀ J : Finset (Fin n), J.card ≤ k → ∑ i ∈ J, (u i) ^ 2 ≤ E)
    (hsmall : E < k * a ^ 2) : (T.card : ℝ) * a ^ 2 ≤ E := by
  have aux (J : Finset (Fin n)) (hj : J ⊆ T) (hc : J.card ≤ k) : (J.card : ℝ) * a ^ 2 ≤ E := by
    refine le_trans ?_ (he J hc)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => by
      simpa using pow_le_pow_left₀ ha (hm i (hj hi)) 2
  apply aux T (Finset.Subset.refl _)
  by_contra! h
  obtain ⟨J, hj, hcard⟩ := Finset.exists_subset_card_eq h.le
  have he' := aux J hj hcard.le
  rw [hcard] at he'
  exact hsmall.not_ge he'

def StrongOutside (A : Design m n) (v : Vec m) (truth : Word n)
    (E : Finset (Fin n)) (a : ℝ) : Prop :=
  ∀ i, i ∉ E → a ≤ signVal (truth i) * field A v truth i

theorem strong_of_noise (A : Design m n) (η : Vec m) (truth : Word n)
    (E : Finset (Fin n)) (hdiag : ∀ i, 0.99 ≤ gram A i i)
    (hnoise : ∀ i, i ∉ E → -0.98 ≤ signVal (truth i) * applyAT A η i) :
    StrongOutside A (predict A truth + η) truth E 0.01 := by
  intro i hi
  rw [field_at_truth, mul_add, mul_left_comm, signVal_mul_self, mul_one]
  linarith [hdiag i, hnoise i hi]

variable {v : Vec m} {truth x : Word n} {E : Finset (Fin n)} {a : ℝ}

theorem StrongOutside.error_requires (hm : StrongOutside A v truth E a)
    (x : Word n) {i : Fin n} (hi : i ∈ errors (parallel A v x) truth \ E) :
    a ≤ |perturb A truth x i| := by
  obtain ⟨he, hE⟩ := Finset.mem_sdiff.mp hi
  have hw := signed_nonpos_of_error (u := field A v x i) (Finset.mem_filter.mp he).2
  rw [field_decompose _ _ truth, mul_add] at hw
  have hs := hm i hE
  cases hb : truth i <;> simp [hb, signVal] at hs hw <;>
    linarith [le_abs_self (perturb A truth x i), neg_le_abs (perturb A truth x i)]

theorem RestrictedGram.strong_errors (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ k) (ha : 0 ≤ a) (hm : StrongOutside A v truth E a)
    (hsmall : 16 * δ ^ 2 * (errors x truth).card < k * a ^ 2) :
    ((errors (parallel A v x) truth \ E).card : ℝ) * a ^ 2 ≤
      16 * δ ^ 2 * (errors x truth).card :=
  threshold_count ha (fun _ hi => hm.error_requires x hi) (hR.perturb_energy hk _ _ hs) hsmall

theorem RestrictedGram.next_count (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ k) (ha : 0 < a) (hm : StrongOutside A v truth E a)
    (hsmall : 16 * δ ^ 2 < a ^ 2) :
    ((errors (parallel A v x) truth).card : ℝ) ≤
      E.card + (16 * δ ^ 2 / a ^ 2) * (errors x truth).card := by
  have hm' : 16 * δ ^ 2 * (errors x truth).card < k * a ^ 2 := by
    calc
      _ ≤ 16 * δ ^ 2 * k := by gcongr
      _ < _ := by rw [mul_comm (k : ℝ)]; gcongr
  have ht := hR.strong_errors hk hs ha.le hm hm'
  have hc : ((errors (parallel A v x) truth).card : ℝ) ≤
      (errors (parallel A v x) truth \ E).card + (E.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  rw [add_comm (E.card : ℝ), div_mul_eq_mul_div]
  exact hc.trans (add_le_add_left ((le_div_iff₀ (sq_pos_of_pos ha)).mpr ht) _)

theorem hard_change_requires {b d : ℝ} (h : hard (b + d) ≠ hard b) : |b| ≤ |d| := by
  simpa using hard_mismatch_bound h

theorem change_requires (A : Design m n) (v : Vec m) (truth x : Word n) {i : Fin n}
    (h : parallel A v x i ≠ parallel A v truth i) :
    |field A v truth i| ≤ |perturb A truth x i| := by
  unfold parallel at h
  rw [field_decompose _ _ truth] at h
  exact hard_change_requires h

def near (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => |field A v x i| ≤ a

@[simp] theorem mem_near {i : Fin n} : i ∈ near A v x a ↔ |field A v x i| ≤ a := by
  simp [near]

/-- Number of disagreements with the genie *outside* a decision margin. -/
theorem RestrictedGram.away_count (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ k) (ha : 0 ≤ a)
    (hsmall : 16 * δ ^ 2 * (errors x truth).card < k * a ^ 2) :
    ((errors (parallel A v x) (parallel A v truth) \ near A v truth a).card : ℝ) * a ^ 2 ≤
      16 * δ ^ 2 * (errors x truth).card := by
  refine threshold_count ha ?_ (hR.perturb_energy hk truth x hs) hsmall
  intro i hi
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hi
  exact (le_of_not_ge (mt mem_near.mpr hn)).trans
    (change_requires _ _ _ _ (Finset.mem_filter.mp he).2)

theorem RestrictedGram.uniform_perturb (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ k) (ha : 0 ≤ a) (he : 16 * δ ^ 2 * k ≤ a ^ 2)
    (i : Fin n) : |perturb A truth x i| ≤ a := by
  apply abs_le_of_sq_le_sq _ ha
  exact (hR.perturb_site hk truth x hs i).trans ((by gcongr :
    16 * δ ^ 2 * (errors x truth).card ≤ 16 * δ ^ 2 * k).trans he)

/-! Rare-error branch: geometric decay down to one error, then two exact steps. -/

theorem RestrictedGram.next_subset (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ 1) (ha : 0 ≤ a) (hm : StrongOutside A v truth E a)
    (hsmall : 16 * δ ^ 2 < a ^ 2) : errors (parallel A v x) truth ⊆ E := by
  intro i hi
  by_contra he
  have hp := hm.error_requires x (Finset.mem_sdiff.mpr ⟨hi, he⟩)
  have ht : a ^ 2 ≤ (perturb A truth x i) ^ 2 := by
    simpa using pow_le_pow_left₀ ha hp 2
  have h1 : ((errors x truth).card : ℝ) ≤ 1 := by exact_mod_cast hs
  apply hsmall.not_ge
  exact (ht.trans (hR.perturb_site hk _ _ (by omega) i)).trans
    (mul_le_of_le_one_right (by positivity) h1)

theorem RestrictedGram.eq_genie_of_subset (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : errors x truth ⊆ E) (hE : E.card ≤ 1) (ha : 0 < a)
    (hm : StrongOutside A v truth E a) (hsmall : 16 * δ ^ 2 < a ^ 2) :
    parallel A v x = parallel A v truth := by
  funext i
  by_cases hi : i ∈ E
  · have hp : perturb A truth x i = 0 := by
      unfold perturb
      rw [Finset.sum_eq_zero, mul_zero]
      intro j hj
      have he := Finset.card_le_one_iff.mp hE (hs hj) hi
      simp [offGram, he]
    unfold parallel
    rw [field_decompose _ _ truth, hp, add_zero]
  · have hsub := hR.next_subset hk ((Finset.card_le_card hs).trans hE) ha.le hm hsmall
    have he : parallel A v x i = truth i := by
      by_contra hn
      exact hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    exact he.trans (hard_eq_of_pos (ha.trans_le (hm i hi))).symm

theorem RestrictedGram.two_more (hR : RestrictedGram A k δ) (hk : 0 < k)
    (hs : (errors x truth).card ≤ 1) (hE : E.card ≤ 1) (ha : 0 < a)
    (hm : StrongOutside A v truth E a) (hsmall : 16 * δ ^ 2 < a ^ 2) :
    parallel A v (parallel A v x) = parallel A v truth :=
  hR.eq_genie_of_subset hk (hR.next_subset hk hs ha.le hm hsmall) hE ha hm hsmall

theorem RestrictedGram.iterate_count (hR : RestrictedGram A k δ) (hk : 2 ≤ k)
    (hs : (errors x truth).card ≤ k) (hE : E.card ≤ 1) (ha : 0 < a)
    (hm : StrongOutside A v truth E a) {r : ℝ} (hr : 16 * δ ^ 2 / a ^ 2 ≤ r)
    (hr' : r ≤ 1 / 4) (t : ℕ) :
    let y := (parallel A v)^[t] x
    (errors y truth).card ≤ k ∧
      ((errors y truth).card : ℝ) ≤ 4 / 3 + r ^ t * (errors x truth).card := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (E.card : ℝ) ≤ 1 := by exact_mod_cast hE
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hsmall : 16 * δ ^ 2 < a ^ 2 :=
    (div_lt_one (sq_pos_of_pos ha)).mp (hr.trans_lt (by linarith))
  induction t with
  | zero => simpa using And.intro hs (show ((errors x truth).card : ℝ) ≤
      4 / 3 + (errors x truth).card by linarith)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let y := (parallel A v)^[t] x
    have hh : ((errors (parallel A v y) truth).card : ℝ) ≤
        1 + r * (errors y truth).card :=
      (hR.next_count (by omega) ih.1 ha hm hsmall).trans
        (add_le_add he (mul_le_mul_of_nonneg_right hr (by positivity)))
    constructor
    · have hy : ((errors y truth).card : ℝ) ≤ k := by exact_mod_cast ih.1
      have ht : ((errors (parallel A v y) truth).card : ℝ) ≤ k := by
        have hmul := mul_le_mul hr' hy (by positivity) (by norm_num)
        linarith
      exact_mod_cast ht
    · have hmul := mul_le_mul_of_nonneg_left ih.2 hr0
      change ((errors (parallel A v y) truth).card : ℝ) ≤ _
      rw [pow_succ]
      dsimp only [y] at hh ⊢
      linarith

theorem RestrictedGram.iterate_eq_genie (hR : RestrictedGram A k δ) (hk : 2 ≤ k)
    (hs : (errors x truth).card ≤ k) (hE : E.card ≤ 1) (ha : 0 < a)
    (hm : StrongOutside A v truth E a) {r : ℝ} (hr : 16 * δ ^ 2 / a ^ 2 ≤ r)
    (hr' : r ≤ 1 / 4) {t : ℕ} (ht : r ^ t * k < 2 / 3) :
    (parallel A v)^[t + 2] x = parallel A v truth := by
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hc := (hR.iterate_count hk hs hE ha hm hr hr' t).2
  have hh : r ^ t * (errors x truth).card ≤ r ^ t * k := by gcongr
  have hc' : ((errors ((parallel A v)^[t] x) truth).card : ℝ) < 2 := by linarith
  have hc'' : (errors ((parallel A v)^[t] x) truth).card < 2 := by exact_mod_cast hc'
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact hR.two_more (by omega) (by omega) hE ha hm
    ((div_lt_one (sq_pos_of_pos ha)).mp (hr.trans_lt (by linarith)))

theorem RestrictedGram.fixed_eq_genie (hR : RestrictedGram A k δ) (hk : 2 ≤ k)
    (hs : (errors x truth).card ≤ k) (hE : E.card ≤ 1) (ha : 0 < a)
    (hm : StrongOutside A v truth E a) (hr : 16 * δ ^ 2 / a ^ 2 ≤ 1 / 4)
    (hf : parallel A v x = x) : x = parallel A v truth := by
  have hsmall := (div_lt_one (sq_pos_of_pos ha)).mp (hr.trans_lt (by norm_num))
  have hc := hR.next_count (by omega) hs ha hm hsmall
  rw [hf] at hc
  have he : (E.card : ℝ) ≤ 1 := by exact_mod_cast hE
  have h1 : ((errors x truth).card : ℝ) < 2 := by
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (errors x truth).card)]
  have h2 : (errors x truth).card < 2 := by exact_mod_cast h1
  simpa only [hf] using hR.two_more (by omega) (x := x) (by omega) hE ha hm hsmall

/-! Local list repair uses only the observed score at the *last* iterate. -/

def subcube (x : Word n) (S : Finset (Fin n)) : Finset (Word n) :=
  Finset.univ.filter fun y => errors y x ⊆ S

@[simp] theorem mem_subcube {x y : Word n} {S : Finset (Fin n)} :
    y ∈ subcube x S ↔ errors y x ⊆ S := by simp [subcube]

theorem subcube_card (x : Word n) (S : Finset (Fin n)) :
    (subcube x S).card ≤ 2 ^ S.card := by
  let f : ↥(subcube x S) → (↥S → Bool) := fun y i => y.val i.val
  have hf : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun h ⟨i, hi⟩
    have e (w : ↥(subcube x S)) : w.val i = x i := by
      by_contra he
      exact hi ((mem_subcube.mp w.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    exact (e y).trans (e z).symm
  simpa [-mem_subcube] using Fintype.card_le_of_injective f hf

theorem RestrictedGram.in_local_list (hR : RestrictedGram A k δ) (hk : 0 < k)
    {prev y : Word n} (hp : (errors prev truth).card ≤ k)
    (hx : x = parallel A v prev) (hs : (errors x truth).card ≤ k)
    (hy : parallel A v y = y) (ht : (errors y truth).card ≤ k)
    (ha : 0 ≤ a) (he : 16 * δ ^ 2 * k ≤ a ^ 2) :
    y ∈ subcube x (near A v x (2 * a)) := by
  apply mem_subcube.mpr
  intro i hi
  have hd := (Finset.mem_filter.mp hi).2
  have hb : |field A v truth i| ≤ a := by
    by_cases h : parallel A v prev i = parallel A v truth i
    · have h' : parallel A v y i ≠ parallel A v truth i := by
        rw [hy, ← h, ← hx]
        exact hd
      exact (change_requires _ _ _ _ h').trans (hR.uniform_perturb hk ht ha he i)
    · exact (change_requires _ _ _ _ h).trans (hR.uniform_perturb hk hp ha he i)
  rw [mem_near, field_decompose _ _ truth, two_mul]
  exact (abs_add_le _ _).trans (add_le_add hb (hR.uniform_perturb hk hs ha he i))

theorem local_check_exact {y w : Word n} {S : Finset (Fin n)}
    (hy : y ∈ subcube x S) (hu : ∀ u, u ≠ y → leastSquares A v y < leastSquares A v u)
    (hw : ∀ u ∈ subcube x S, leastSquares A v w ≤ leastSquares A v u) : w = y := by
  by_contra h
  exact (hu w h).not_ge (hw y hy)

/-- Keep the smallest magnitudes, breaking equal scores by index. -/
def retain (u : Vec n) (S : Finset (Fin n)) (L : ℕ) : Finset (Fin n) :=
  S.filter fun i => (S.filter fun j => toLex (|u j|, j) < toLex (|u i|, i)).card < L

theorem retain_eq (u : Vec n) {S : Finset (Fin n)} {L : ℕ} (h : S.card ≤ L) :
    retain u S L = S := by
  refine Finset.filter_true_of_mem fun i hi => lt_of_lt_of_le (Finset.card_lt_card ?_) h
  exact Finset.filter_ssubset.mpr ⟨i, hi, lt_irrefl _⟩

theorem retain_card (u : Vec n) (S : Finset (Fin n)) (L : ℕ) :
    (retain u S L).card = min L S.card := by
  let T := retain u S L
  let key := fun i => toLex (|u i|, i)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hcap : T.card ≤ L := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T key h
    have hs : T.erase i ⊆ S.filter (fun j => key j < key i) := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      refine Finset.mem_filter.mpr ⟨hsub hj, lt_of_le_of_ne (hmax j hj) fun he => ?_⟩
      exact hne (congrArg (fun k : ℝ ×ₗ Fin n => (ofLex k).2) he)
    have ht := (Finset.card_le_card hs).trans_lt (Finset.mem_filter.mp hi).2
    rw [Finset.card_erase_of_mem hi] at ht
    omega
  refine le_antisymm (le_min hcap (Finset.card_le_card hsub)) ?_
  rcases (S \ T).eq_empty_or_nonempty with h | h
  · exact (min_le_right _ _).trans (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (S \ T) key h
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
  have ht : L ≤ (S.filter (fun j => key j < key i)).card :=
    le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨hi, hlt⟩)
  refine (min_le_left _ _).trans (ht.trans (Finset.card_le_card ?_))
  intro j hj
  obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp hj
  by_contra he
  exact hlt.not_ge (hmin j (Finset.mem_sdiff.mpr ⟨hj, he⟩))

theorem retain_smallest {u : Vec n} {S : Finset (Fin n)} {L : ℕ} {i j : Fin n}
    (hi : i ∈ retain u S L) (hj : j ∈ S \ retain u S L) : |u i| ≤ |u j| := by
  obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
  by_contra! h
  have he : toLex (|u j|, j) < toLex (|u i|, i) := Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  apply hn
  refine Finset.mem_filter.mpr ⟨hj, lt_of_le_of_lt (Finset.card_le_card ?_)
    (Finset.mem_filter.mp hi).2⟩
  intro k hk
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk, hlt.trans he⟩

def localList (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) (L : ℕ) :=
  subcube x (retain (field A v x) (near A v x a) L)

theorem localList_card (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) (L : ℕ) :
    (localList A v x a L).card ≤ 2 ^ L := by
  refine (subcube_card _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [retain_card]
  exact min_le_left _ _

private def localMask (A : Design m n) (v : Vec m) (S : Finset (Word n)) (x : Word n) : Bool :=
  if x ∈ S ∧ ∀ y ∈ S, leastSquares A v x ≤ leastSquares A v y then true else false

def localCheck (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) (L : ℕ) :=
  selectWord (localMask A v (localList A v x a L))

theorem localCheck_spec (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) (L : ℕ) :
    localCheck A v x a L ∈ localList A v x a L ∧
      ∀ y ∈ localList A v x a L,
        leastSquares A v (localCheck A v x a L) ≤ leastSquares A v y := by
  have hx : x ∈ localList A v x a L := by simp [localList, errors]
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (leastSquares A v) ⟨x, hx⟩
  have h : localMask A v (localList A v x a L) (localCheck A v x a L) = true :=
    selectWord_spec ⟨y, ite_eq_left ⟨hy, hmin⟩⟩
  simpa only [localMask, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] using h

theorem RestrictedGram.localCheck_exact (hR : RestrictedGram A k δ) (hk : 0 < k)
    {prev y : Word n} {L : ℕ} (hp : (errors prev truth).card ≤ k)
    (hx : x = parallel A v prev) (hs : (errors x truth).card ≤ k)
    (hu : ∀ u, u ≠ y → leastSquares A v y < leastSquares A v u)
    (ht : (errors y truth).card ≤ k) (ha : 0 ≤ a) (he : 16 * δ ^ 2 * k ≤ a ^ 2)
    (hcap : (near A v x (2 * a)).card ≤ L) : localCheck A v x (2 * a) L = y := by
  have hf := fixed_of_strict A v y fun i => hu _ (toggle_ne i y)
  have hy := hR.in_local_list hk hp hx hs hf ht ha he
  have hw := (localCheck_spec A v x (2 * a) L).2
  rw [localList, retain_eq _ hcap] at hw
  exact local_check_exact hy hu hw

end MimoAllSNR.BitFirst

namespace MimoAllSNR

open BitFirst MeasureTheory ProbabilityTheory

variable {n : ℕ}

theorem jointML_fixed_ae {ρ : ℝ} (hρ : 0 < ρ) (truth : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      let y := observe ρ H truth w
      parallel (physical ρ H) y (jointML n ρ (H, y)) = jointML n ρ (H, y) := by
  filter_upwards [jointML_unique_ae hρ truth] with H hH
  filter_upwards [hH] with w hw
  exact ml_fixed_of_unique ρ (H, observe ρ H truth w) hw

/-- Simultaneous in the input word, so the iterate may depend on the data. -/
theorem parallel_flip_ae {ρ : ℝ} (hρ : 0 < ρ) (truth s : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n, ∀ x,
      parallel (physical ρ (flipColumns s H)) (observe ρ H truth w) (flipWord s x) =
        flipWord s (parallel (physical ρ H) (observe ρ H truth w) x) := by
  filter_upwards [cost_injective_ae hρ truth] with H hH
  filter_upwards [hH] with w hw
  have he : physical ρ (flipColumns s H) = flipColumns s (physical ρ H) := by
    funext r i
    simp [physical, flipColumns, mul_assoc]
  rw [he]
  intro x
  refine parallel_flip_of_ne_zero _ _ _ _ fun i hi => ?_
  have ht := leastSquares_toggle (physical ρ H) (observe ρ H truth w) x i
  rw [hi, mul_zero] at ht
  exact toggle_ne i x (hw (sub_eq_zero.mp (by
    rw [cost_eq_leastSquares, cost_eq_leastSquares]
    exact ht) : cost ρ (H, observe ρ H truth w) (toggle i x) =
      cost ρ (H, observe ρ H truth w) x))

/-! A fixed tie convention is not pointwise sign-equivariant at zero. For
positive SNR a posterior tie has probability zero: slice in one noise
coordinate and use isolated zeros of a nonzero analytic function. -/

private theorem ae_normal_slice (i : Fin n) {p : Vec n → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ w, ∀ᵐ t ∂gaussianReal 0 1, p (Function.update w i t)) :
    ∀ᵐ w ∂normalVec n, p w := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    have he : MeasurePreserving e ((gaussianReal 0 1).prod (normalVec n))
        (normalVec (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
    have hm : MeasurableSet {z | p (e z)} := hp.preimage he.measurable
    rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable hp, Measure.ae_prod_iff_ae_ae hm]
    refine (Measure.ae_ae_comm (p := fun t w => p (e (t, w))) hm).mpr (ae_of_all _ fun w => ?_)
    filter_upwards [h (e (0, w))] with t ht
    have hu : Function.update (e (0, w)) i t = e (t, w) :=
      Fin.update_insertNth (α := fun _ => ℝ) i 0 t w
    rwa [hu] at ht

private def bitNumerator (ρ : ℝ) (z : Observation n) (i : Fin n) :=
  ∑ x, likelihood ρ z x * signVal (x i)

private theorem numerator_pos_of_field (ρ : ℝ) (z : Observation n) (i : Fin n)
    (hf : ∀ x, 0 < field (physical ρ z.1) z.2 x i) : 0 < bitNumerator ρ z i := by
  let u := fun x => likelihood ρ z x * signVal (x i)
  have hh (x : Word n) : 0 < u x + u (toggle i x) := by
    have he : cost ρ z (toggle i x) - cost ρ z x =
        4 * signVal (x i) * field (physical ρ z.1) z.2 x i := by
      rw [cost_eq_leastSquares, cost_eq_leastSquares, leastSquares_toggle]
    simp only [u, toggle_same, signVal_not]
    cases hx : x i
    · have hs : likelihood ρ z x < likelihood ρ z (toggle i x) := by
        rw [← not_le, likelihood_le_iff]
        norm_num [hx, signVal] at he
        linarith [hf x]
      simp only [signVal, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hs : likelihood ρ z (toggle i x) < likelihood ρ z x := by
        rw [← not_le, likelihood_le_iff]
        norm_num [hx, signVal] at he
        linarith [hf x]
      simp only [signVal, ↓reduceIte]
      linarith
  have h := Finset.sum_pos (s := Finset.univ) (fun x _ => hh x) Finset.univ_nonempty
  rw [Finset.sum_add_distrib, sum_toggle] at h
  change 0 < ∑ x, u x
  linarith

private theorem exists_pos_slice (ρ : ℝ) (H : Channel n) (truth : Word n) (w : Vec n) (i : Fin n)
    (hi : physical ρ H i i ≠ 0) :
    ∃ t, 0 < bitNumerator ρ (H, observe ρ H truth (Function.update w i t)) i := by
  let u := fun t => observe ρ H truth (Function.update w i t)
  let A := physical ρ H
  let f := fun x => field A (u 0) x i
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let t := (1 - f x) / A i i
  refine ⟨t, numerator_pos_of_field _ _ _ fun y => ?_⟩
  have he : applyAT A (u t) i - applyAT A (u 0) i = A i i * t := by
    unfold applyAT
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [u, observe, mul_add]
    · exact fun j _ hj => by simp [u, observe, hj]
  have ht : A i i * t = 1 - f x := mul_div_cancel₀ _ hi
  change 0 < field A (u t) y i
  have hf : field A (u t) y i = f y + A i i * t := by
    unfold f
    rw [field_expand, field_expand]
    linarith
  rw [hf, ht]
  linarith [hx y (Finset.mem_univ _)]

private theorem numerator_slice_analytic (ρ : ℝ) (H : Channel n) (truth : Word n)
    (w : Vec n) (i : Fin n) :
    AnalyticOnNhd ℝ (fun t => bitNumerator ρ (H, observe ρ H truth (Function.update w i t)) i)
      Set.univ := by
  intro t _
  have hu (r : Fin n) : AnalyticAt ℝ (fun u => Function.update w i u r) t := by
    by_cases h : r = i
    · subst r
      simp only [Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne h]
      exact analyticAt_const
  unfold bitNumerator
  simp_rw [likelihood_eq]
  simp only [cost, observe, Pi.add_apply]
  fun_prop

theorem posteriorMean_ne_zero_ae {ρ : ℝ} (hρ : 0 < ρ) (truth : Word n) (i : Fin n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n, posteriorMean ρ (H, observe ρ H truth w) i ≠ 0 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hH : ∀ᵐ H ∂channelLaw n, H i i ≠ 0 := by
    have h := Measure.ae_eval_ne (fun _ : Fin n => gaussianReal 0 1) i 0
    exact ae_of_ae_map (p := fun a => a i ≠ 0) (column_law i).measurable.aemeasurable
      (by rw [(column_law i).map_eq]; exact h)
  filter_upwards [hH] with H hi
  have hn : 0 < n := i.pos
  have hp : physical ρ H i i ≠ 0 := mul_ne_zero (by positivity) hi
  let F := fun w => bitNumerator ρ (H, observe ρ H truth w) i
  have hm : Measurable F := by
    unfold F bitNumerator
    apply Finset.measurable_sum
    intro x _
    exact ((measurable_likelihood ρ x).comp (show Measurable (fun w => (H, observe ρ H truth w))
      by unfold observe; fun_prop)).mul measurable_const
  have hF : ∀ᵐ w ∂normalVec n, F w ≠ 0 := by
    refine ae_normal_slice i (measurableSet_eq_fun hm measurable_const).compl fun w => ?_
    have ha := numerator_slice_analytic ρ H truth w i
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · obtain ⟨t, ht⟩ := exists_pos_slice ρ H truth w i hp
      exact (ht.ne' (h (Set.mem_univ t))).elim
    · rw [← Measure.restrict_univ (μ := gaussianReal 0 1)]
      exact ae_restrict_le_codiscreteWithin MeasurableSet.univ h
  filter_upwards [hF] with w hw
  simp only [posteriorMean, posterior, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_ne_zero hw (evidence_pos _ _).ne'

theorem bitMAP_flip_ae {ρ : ℝ} (hρ : 0 < ρ) (truth s : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      bitMAP n ρ (flipColumns s H, observe ρ H truth w) =
        flipWord s (bitMAP n ρ (H, observe ρ H truth w)) := by
  have he := ae_all_iff.mpr (fun i => posteriorMean_ne_zero_ae hρ truth i)
  filter_upwards [he] with H hH
  filter_upwards [ae_all_iff.mpr hH] with w hw
  exact funext fun i => bitMAP_flip_of_ne_zero ρ (H, observe ρ H truth w) s i (hw i)

theorem bitRisk_all_plus (ρ : ℝ) {D : Detector n} (hD : Measurable D)
    (he : ∀ x, ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      D (flipColumns x H, observe ρ H x w) = flipWord x (D (H, observe ρ H x w))) (i : Fin n) :
    risk ρ (bitLoss D i) = ∫ H, ∫ w, miss (D (H, observe ρ H (fun _ => true) w) i) true
      ∂normalVec n ∂channelLaw n := by
  refine risk_all_plus ρ (isLoss_bit hD i) ?_
  intro x
  filter_upwards [he x] with H hH
  filter_upwards [hH] with w hw
  unfold bitLoss
  rw [hw]
  cases hx : x i <;> cases hd : D (H, observe ρ H x w) i <;> simp [flipWord, hx, hd, miss]

theorem P_ML_all_plus {ρ : ℝ} (hρ : 0 < ρ) :
    P_ML n ρ = ∫ H, ∫ w,
      miss (jointML n ρ (H, observe ρ H (fun _ => true) w)) (fun _ => true)
      ∂normalVec n ∂channelLaw n := by
  refine risk_all_plus ρ (isLoss_block (measurable_jointML n ρ)) ?_
  intro x
  filter_upwards [jointML_flip_ae hρ x x] with H hH
  filter_upwards [hH] with w hw
  unfold blockLoss
  rw [hw]
  have he (y : Word n) : flipWord x y = (fun _ => true) ↔ y = x := by
    rw [← flipWord_self x]
    exact (flipEquiv x).injective.eq_iff
  simp only [miss, he]

/-! One-bit converse. Condition on the noise, *not* on the column norms.
The norm exceptions are paid for separately by a union bound. -/

section Converse
open Real Filter
open scoped Topology

private theorem log_one_add_quadratic {d : ℝ} (hd : -1 < d) (hd' : d ≤ 1) :
    log (1 + d) ≤ d - d ^ 2 / 4 := by
  let F := fun t : ℝ => t * d - (t * d) ^ 2 / 4 - log (1 + t * d)
  let G := fun t : ℝ => d - 2 * (t * d) * d / 4 - d / (1 + t * d)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + t * d := by
    rcases ht.1.eq_or_lt with he | he
    · simp [← he]
    · nlinarith [ht.2, mul_pos he (show 0 < 1 + d by linarith)]
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    have h := (hasDerivAt_id' t).mul_const d
    simpa [F, G, Pi.sub_def] using
      (h.sub ((h.pow 2).div_const 4)).sub ((h.const_add 1).log (hpos t ht).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t ⟨ht.1.le, ht.2.le⟩)
  have hg : 0 ≤ G t := by
    have htd : t * d ≤ 1 := (mul_le_mul_of_nonneg_left hd' ht.1.le).trans (by simpa using ht.2.le)
    unfold G
    rw [sub_nonneg, div_le_iff₀ (hpos t ⟨ht.1.le, ht.2.le⟩)]
    nlinarith only [mul_nonneg (mul_nonneg ht.1.le (sq_nonneg d)) (sub_nonneg.mpr htd)]
  rw [he] at hg
  simpa [F] using hg

private theorem chi_chernoff (n : ℕ) {d : ℝ} (hd : -1 < d) (hd' : d ≤ 1) :
    let t := d / (2 * (1 + d))
    0 < mgf sqNorm (normalVec n) t ∧
    exp (-t * (n * (1 + d))) * mgf sqNorm (normalVec n) t ≤ exp (-(d ^ 2 / 8) * n) := by
  let t := d / (2 * (1 + d))
  have h : 0 < 1 + d := by linarith
  have ht : 1 - 2 * t = (1 + d)⁻¹ := by unfold t; field_simp; ring
  have hm : mgf sqNorm (normalVec n) t = exp (n * (log (1 + d) / 2)) := by
    rw [sqNorm_mgf n (by linarith [inv_pos.mpr h] : 2 * t < 1), ht, Real.sqrt_inv,
      inv_inv, Real.exp_nat_mul, Real.exp_half, Real.exp_log h]
  dsimp only
  rw [hm, ← Real.exp_add, Real.exp_le_exp]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [show -t * (n * (1 + d)) = -(n * d / 2) by unfold t; field_simp]
  linarith [mul_le_mul_of_nonneg_left (log_one_add_quadratic hd hd') (Nat.cast_nonneg (α := ℝ) n)]

theorem sqNorm_upper (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (normalVec n).real {w | n * (1 + d) ≤ sqNorm w} ≤ exp (-(d ^ 2 / 8) * n) := by
  obtain ⟨hp, hb⟩ := chi_chernoff n (by linarith : -1 < d) hd'
  exact (measure_ge_le_exp_mul_mgf _ (by positivity) (mgf_pos_iff.mp hp)).trans hb

theorem sqNorm_lower (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) :
    (normalVec n).real {w | sqNorm w ≤ n * (1 - d)} ≤ exp (-(d ^ 2 / 8) * n) := by
  obtain ⟨hp, hb⟩ := chi_chernoff n (by linarith : -1 < -d) (by linarith)
  have ht : -d / (2 * (1 + -d)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd) (by linarith)
  rw [neg_sq] at hb
  rw [sub_eq_add_neg]
  exact (measure_le_le_exp_mul_mgf _ ht (mgf_pos_iff.mp hp)).trans hb

theorem prob_le_by_noise {U : Set (Channel n × Vec n)} (hU : MeasurableSet U)
    {W : Set (Vec n)} (hW : MeasurableSet W) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w, w ∉ W → (channelLaw n).real {H | (H, w) ∈ U} ≤ b) :
    ((channelLaw n).prod (normalVec n)).real U ≤ (normalVec n).real W + b := by
  have hi := (integrable_const (μ := (channelLaw n).prod (normalVec n)) (1 : ℝ)).indicator hU
  have hj := (integrable_const (μ := normalVec n) (1 : ℝ)).indicator hW
  rw [← integral_indicator_one hU]
  change (∫ s, U.indicator (fun _ => (1 : ℝ)) s ∂(channelLaw n).prod (normalVec n)) ≤ _
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (hj.add (integrable_const b)) ?_).trans_eq ?_
  · intro w
    have hm : MeasurableSet {H | (H, w) ∈ U} := hU.preimage (by fun_prop)
    change (∫ H, {A | (A, w) ∈ U}.indicator (fun _ => (1 : ℝ)) H ∂channelLaw n) ≤
      W.indicator (fun _ => (1 : ℝ)) w + b
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    by_cases hw : w ∈ W
    · rw [Set.indicator_of_mem hw]
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
        (le_add_of_nonneg_right hb)
    · rw [Set.indicator_of_notMem hw, zero_add]
      exact h w hw
  · simp only [Pi.add_apply, integral_add hj (integrable_const _),
      integral_indicator_const _ hW, integral_const, probReal_univ, one_mul, smul_eq_mul, mul_one]

theorem column_norm_upper (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (channelLaw n).real {H | ∃ i, n * (1 + d) ≤ sqNorm (column i H)} ≤
      n * exp (-(d ^ 2 / 8) * n) := by
  let E := {a : Vec n | n * (1 + d) ≤ sqNorm a}
  have hm : MeasurableSet E := measurableSet_le measurable_const (measurable_sqNorm _)
  have he (i : Fin n) : (channelLaw n).real (column i ⁻¹' E) ≤ exp (-(d ^ 2 / 8) * n) :=
    ((column_law i).measureReal_preimage hm.nullMeasurableSet).trans_le (sqNorm_upper n hd hd')
  rw [Set.ofPred_exists]
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp))

private theorem ml_test {ρ : ℝ} (hρ : 0 < ρ) {H : Channel n} {w : Vec n}
    (hm : IsML ρ (H, observe ρ H (fun _ => true) w) (fun _ => true))
    (hw : n * (1 - 0.005) ≤ sqNorm w) (i : Fin n)
    (hc : sqNorm (column i H) ≤ n * (1 + 0.005)) :
    projection (-w) (column i H) ≤ √(sqNorm (-w)) * (1.01 * √ρ) := by
  let o : Word n := fun _ => true
  have hn : 0 < n := i.pos
  have he : projection (oneStep ρ H o i) w = √(ρ / n) * projection (-w) (column i H) := by
    simp [projection, oneStep, o, column, signVal, Finset.mul_sum, mul_assoc, mul_comm,
      mul_left_comm]
  have hg := sub_nonneg.mpr (hm (toggle i o))
  rw [cost_gap ρ H o (toggle i o) w _ (signal_toggle ρ H o i), he, sqNorm_oneStep hρ.le] at hg
  calc
    _ ≤ √(ρ / n) * sqNorm (column i H) := by
      apply (mul_le_mul_iff_right₀ (show 0 < √(ρ / n) by positivity)).mp
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity), div_mul_eq_mul_div]
      linarith
    _ ≤ √(ρ / n) * (n * (1 + 0.005)) := by gcongr
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ρ / n),
        Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt hρ.le, show sqNorm (-w) = sqNorm w by
          simp [sqNorm]]
      field_simp
      linarith

/-- A finite bound from the `n` one-bit competitors alone. The last term
is a conditional no-hit probability, not a product of unconditional marginals. -/
theorem P_ML_success_le (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    1 - P_ML n ρ ≤ (1 + n) * exp (-(0.005 ^ 2 / 8) * n) +
      exp (-(n * Q (1.01 * √ρ))) := by
  let o : Word n := fun _ => true
  let U := {s : Channel n × Vec n | jointML n ρ (s.1, observe ρ s.1 o s.2) = o}
  let W := {w : Vec n | sqNorm w ≤ n * (1 - 0.005)}
  let C := {H : Channel n | ∃ i, n * (1 + 0.005) ≤ sqNorm (column i H)}
  let t := 1.01 * √ρ
  let e := exp (-(0.005 ^ 2 / 8) * n)
  have hU : MeasurableSet U := (measurable_jointML n ρ).comp
    (show Measurable (fun s : Channel n × Vec n => (s.1, observe ρ s.1 o s.2))
      by unfold observe signal; fun_prop) (measurableSet_singleton _)
  have hW : MeasurableSet W := measurableSet_le (measurable_sqNorm n) measurable_const
  have heq : 1 - P_ML n ρ = ((channelLaw n).prod (normalVec n)).real U := by
    have hi := (integrable_const (μ := (channelLaw n).prod (normalVec n)) (1 : ℝ)).indicator hU
    have hi' : Integrable (fun s => 1 - U.indicator (fun _ => (1 : ℝ)) s)
        ((channelLaw n).prod (normalVec n)) := (integrable_const _).sub hi
    have h : P_ML n ρ = ∫ s, 1 - U.indicator (fun _ => (1 : ℝ)) s
        ∂(channelLaw n).prod (normalVec n) := by
      rw [P_ML_all_plus hρ, integral_prod _ hi']
      refine integral_congr_ae (ae_of_all _ fun H => integral_congr_ae (ae_of_all _ fun w => ?_))
      simp only [U, o, Set.indicator, Set.mem_ofPred_eq, miss]
      split <;> norm_num
    rw [h, integral_sub (integrable_const _) hi, integral_indicator_const _ hU]
    simp
  rw [heq]
  refine (prob_le_by_noise hU hW (b := n * e + exp (-(n * Q t))) (by unfold e; positivity)
    ?_).trans ?_
  · intro w hw
    have hw' : n * (1 - 0.005) < sqNorm w := lt_of_not_ge hw
    have hp : 0 < sqNorm (-w) := by
      rw [show sqNorm (-w) = sqNorm w by simp [sqNorm]]
      exact lt_trans (by positivity) hw'
    let E := {a : Vec n | projection (-w) a ≤ √(sqNorm (-w)) * t}
    have hE : MeasurableSet E := measurableSet_le (measurable_projection _) measurable_const
    have he : (normalVec n).real E = 1 - Q t := by
      rw [← projection_gt _ hp, ← probReal_compl_eq_one_sub
        (measurableSet_lt measurable_const (measurable_projection (-w)))]
      congr 1
      ext a
      simp [E]
    let V := {H | ∀ i ∈ (Finset.univ : Finset (Fin n)), column i (flipColumns o H) ∈ E}
    have hv : (channelLaw n).real V ≤ exp (-(n * Q t)) := by
      rw [show (channelLaw n).real V = _ from column_tests o Finset.univ hE,
        he, Finset.card_univ, Fintype.card_fin, ← mul_neg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Q_le_one t))
        (by linarith [Real.add_one_le_exp (-Q t)]) _
    have hc : (channelLaw n).real C ≤ n * e :=
      column_norm_upper n (by norm_num : (0 : ℝ) ≤ 0.005) (by norm_num)
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le C V).trans (add_le_add hc hv))
    intro H hH
    by_cases h : H ∈ C
    · exact Or.inl h
    have hm : IsML ρ (H, observe ρ H o w) o := by
      have hml := jointML_spec ρ (H, observe ρ H o w)
      rwa [show jointML n ρ (H, observe ρ H o w) = o from hH] at hml
    refine Or.inr fun i _ => ?_
    rw [show flipColumns o H = H by funext r j; simp [flipColumns, o, signVal]]
    exact ml_test hρ hm hw'.le i (le_of_not_ge fun he => h ⟨i, he⟩)
  · have hw : (normalVec n).real W ≤ e := sqNorm_lower n
      (by norm_num : (0 : ℝ) ≤ 0.005) (by norm_num)
    change _ ≤ (1 + n) * e + exp (-(n * Q t))
    linarith

private theorem edge_hits :
    Tendsto (fun n : ℕ => n * Q (1.01 * √(4 * (Nat.clog 2 n : ℝ) / 3))) atTop atTop := by
  let c := 0.1 * ((√(2 * π))⁻¹ * exp (-1))
  have hc : 0 < c := by unfold c; positivity
  have hl : Tendsto (fun n => (Nat.clog 2 n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun k => ?_)
    filter_upwards [eventually_gt_atTop (2 ^ k)] with n hn
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le
  have hlim : Tendsto (fun n => c / 2 * exp ((log 2 - 0.69) * (Nat.clog 2 n : ℝ)))
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hl.const_mul_atTop
      (show 0 < log 2 - 0.69 by linarith [Real.log_two_gt_d9]))).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_gt_atTop 1] with n hn
  let L := Nat.clog 2 n
  have hL : (2 : ℝ) ^ L / 2 ≤ n := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h : 2 ^ L ≤ n * 2 := by
      rw [← Nat.succ_pred_eq_of_pos (show 0 < L from Nat.clog_pos (by decide) hn), pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self (by decide) hn).le
    exact_mod_cast h
  have hq : c * exp (-0.69 * L) ≤ Q (1.01 * √(4 * (L : ℝ) / 3)) := by
    let t := 1.01 * √(4 * (L : ℝ) / 3)
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ^ 2 = 1.01 ^ 2 * (4 * (L : ℝ) / 3) := by
      rw [show t = _ from rfl, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 0.1 * gaussianPDFReal 0 1 (t + 0.1) := by
        simp only [c, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith only [ht', sq_nonneg (0.1 * t - 1), Nat.cast_nonneg (α := ℝ) L]
      _ ≤ Q t := by linarith [Q_tangent (u := t + 0.1) (by positivity) ht, Q_pos (t + 0.1)]
  calc
    _ = (2 : ℝ) ^ L / 2 * (c * exp (-0.69 * L)) := by
      rw [show (log 2 - 0.69) * L = L * log 2 + -0.69 * L by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul hL hq (by positivity) (by positivity)

/-- Uniform one-bit converse, including the manuscript's lower search boundary. -/
theorem block_converse {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 4 * (Nat.clog 2 n : ℝ) / 3 →
      1 - ε ≤ P_ML n ρ := by
  let a : ℝ := 0.005 ^ 2 / 8
  have ha : 0 < a := by unfold a; norm_num
  have h0 : Tendsto (fun n : ℕ => exp (-a * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))
  have h1 : Tendsto (fun n : ℕ => n * exp (-a * n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp tendsto_natCast_atTop_atTop
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp edge_hits
  have hu := ((h0.add h1).add h2).eventually (gt_mem_nhds (by simpa using hε : 0 + 0 + 0 < ε))
  filter_upwards [eventually_gt_atTop 1, hu] with n hn he
  intro ρ hρ hr
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have ht := P_ML_success_le (n := n) (by omega)
    (ρ := 4 * (Nat.clog 2 n : ℝ) / 3) (by positivity)
  refine le_trans ?_ (P_ML_antitoneOn n hρ (hρ.trans hr) hr)
  change exp (-a * n) + n * exp (-a * n) +
    exp (-(n * Q (1.01 * √(4 * (Nat.clog 2 n : ℝ) / 3)))) < ε at he
  unfold a at he
  linarith

theorem block_ratio_below {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 4 * (Nat.clog 2 n : ℝ) / 3 →
      ∀ D : Detector n, Measurable D →
        0 ≤ P ρ D / P_ML n ρ - 1 ∧ P ρ D / P_ML n ρ - 1 ≤ ε := by
  have hp : 0 < 1 + ε := by positivity
  have h : 0 < 1 - (1 + ε)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  filter_upwards [block_converse h] with n hn
  intro ρ hρ hr D hD
  have hl := hn ρ hρ hr
  rw [sub_sub_cancel] at hl
  have hb := (inv_pos.mpr hp).trans_le hl
  rw [sub_nonneg, le_div_iff₀ hb, one_mul, sub_le_iff_le_add, div_le_iff₀ hb, add_comm ε]
  exact ⟨P_ML_le ρ hD, (P_le_one ρ hD).trans
    (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hp).mp hl)⟩

end Converse

/-! Exact excess-risk accounting, including decisions on the tie boundary. -/

def confidence (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :=
  |likelihood ρ z x - likelihood ρ z (toggle i x)| /
    (likelihood ρ z x + likelihood ρ z (toggle i x))

@[simp] theorem confidence_toggle (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    confidence ρ i (toggle i x) z = confidence ρ i x z := by
  unfold confidence
  rw [toggle_toggle, abs_sub_comm, add_comm]

theorem confidence_eq_tanh (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    confidence ρ i x z = |Real.tanh (field (physical ρ z.1) z.2 x i)| := by
  let t := signVal (x i) * field (physical ρ z.1) z.2 x i
  let b := (-cost ρ z x - cost ρ z (toggle i x)) / 4
  let c := (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp b
  have hc : 0 < c := by unfold c; positivity
  have hgap : cost ρ z (toggle i x) - cost ρ z x = 4 * t := by
    rw [cost_eq_leastSquares, cost_eq_leastSquares, leastSquares_toggle, mul_assoc]
  have h1 : likelihood ρ z x = c * Real.exp t := by
    unfold c
    rw [likelihood_eq, mul_assoc, ← Real.exp_add]
    congr 2
    unfold b
    linarith
  have h2 : likelihood ρ z (toggle i x) = c * Real.exp (-t) := by
    unfold c
    rw [likelihood_eq, mul_assoc, ← Real.exp_add]
    congr 2
    unfold b
    linarith
  calc
    _ = |Real.tanh t| := by
      rw [confidence, h1, h2, ← mul_sub, ← mul_add, abs_mul, abs_of_pos hc,
        mul_div_mul_left _ _ hc.ne', Real.tanh_eq, abs_div,
        abs_of_pos (add_pos (Real.exp_pos t) (Real.exp_pos (-t)))]
    _ = _ := by cases hx : x i <;> simp [t, hx, signVal]

def excessLoss (ρ : ℝ) (D : Detector n) (i : Fin n) (x : Word n) (z : Observation n) :=
  confidence ρ i x z * miss (D z i) (genie ρ i x z)

theorem isLoss_excess (ρ : ℝ) {D : Detector n} (hD : Measurable D) (i : Fin n) :
    IsLoss (excessLoss ρ D i) := by
  constructor
  · intro x
    have hm : Measurable (confidence ρ i x) := by unfold confidence; fun_prop
    exact hm.mul ((measurable_of_finite (fun b : Bool × Bool => miss b.1 b.2)).comp
      (((measurable_pi_apply i).comp hD).prodMk (measurable_genie ρ i x)))
  · intro x z
    rw [excessLoss, norm_mul, confidence_eq_tanh, Real.norm_eq_abs, abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_miss_le _ _)).trans
      (Real.abs_tanh_lt_one _).le

private theorem binary_excess (a b : ℝ) (d u : Bool) :
    a * miss d u + b * miss d (!u) =
      min a b + |a - b| * miss d
        (if u then (if b ≤ a then true else false) else (if a ≤ b then true else false)) := by
  rcases lt_trichotomy a b with h | h | h
  · cases d <;> cases u <;> simp [miss, h.le, h.not_ge, abs_of_neg (sub_neg.mpr h)]
  · subst b
    cases d <;> cases u <;> simp [miss]
  · cases d <;> cases u <;> simp [miss, h.le, h.not_ge, abs_of_pos (sub_pos.mpr h)]

theorem weighted_genie_excess (ρ : ℝ) (D : Detector n) (i : Fin n) (z : Observation n) :
    (∑ x, likelihood ρ z x * bitLoss D i x z) =
      (∑ x, likelihood ρ z x * genieLoss ρ i x z) +
      (∑ x, likelihood ρ z x * excessLoss ρ D i x z) := by
  let f := fun x => likelihood ρ z x * bitLoss D i x z
  let u := fun x => likelihood ρ z x * genieLoss ρ i x z
  let v := fun x => likelihood ρ z x * excessLoss ρ D i x z
  have pair (x : Word n) :
      f x + f (toggle i x) = (u x + u (toggle i x)) + (v x + v (toggle i x)) := by
    unfold f u v
    rw [genie_pair_min]
    simp only [bitLoss, toggle_same, excessLoss, confidence_toggle, genie_toggle]
    rw [← add_mul, ← mul_assoc, confidence, mul_div_cancel₀ _
      (add_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _)).ne', genie_formula]
    simp only [hard, sub_nonneg, ← likelihood_le_iff]
    exact binary_excess _ _ _ _
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  simp only [Finset.sum_add_distrib, sum_toggle] at hs
  change (∑ x, f x) = (∑ x, u x) + ∑ x, v x
  linarith

theorem bitRisk_eq_genie_add {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n} (hD : Measurable D)
    (i : Fin n) : risk ρ (bitLoss D i) = g n ρ + risk ρ (excessLoss ρ D i) := by
  rw [← genie_risk_eq_g hρ i]
  exact risk_add_of_weighted ρ (isLoss_bit hD i) (isLoss_genie ρ i)
    (isLoss_excess ρ hD i) (weighted_genie_excess ρ D i)

theorem B_sub_g_eq_excess (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n}
    (hD : Measurable D) :
    B ρ D - g n ρ = (n : ℝ)⁻¹ * ∑ i, risk ρ (excessLoss ρ D i) := by
  unfold B
  simp_rw [bitRisk_eq_genie_add hρ hD]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (by positivity), add_sub_cancel_left]

theorem B_sub_g (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n} (hD : Measurable D) :
    B ρ D - g n ρ = (n : ℝ)⁻¹ * ∑ i, risk ρ (fun x z =>
      |Real.tanh (field (physical ρ z.1) z.2 x i)| *
        miss (D z i) (parallel (physical ρ z.1) z.2 x i)) := by
  rw [B_sub_g_eq_excess hn hρ hD]
  unfold excessLoss
  simp_rw [confidence_eq_tanh, genie_eq_parallel]

theorem B_sub_g_normalized (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) {D : Detector n}
    (hD : Measurable D) :
    B ρ D - g n ρ = (n : ℝ)⁻¹ * ∑ i, risk ρ (fun x z =>
      |Real.tanh (ρ * field (unitDesign z.1) (scaledData ρ z.2) x i)| *
        miss (D z i) (parallel (unitDesign z.1) (scaledData ρ z.2) x i)) := by
  simpa only [field_normalized hρ, parallel_normalized hρ] using B_sub_g hn hρ.le hD

theorem abs_tanh_le_abs (t : ℝ) : |Real.tanh t| ≤ |t| := by
  have aux (x : ℝ) (hx : 0 ≤ x) : |Real.tanh x| ≤ x := by
    by_cases h1 : 1 ≤ x
    · exact (Real.abs_tanh_lt_one x).le.trans h1
    have he := Real.exp_le_two_add_div_two_sub (x := 2 * x) (by linarith) (by linarith)
    have hp := (le_div_iff₀ (by linarith : 0 < 2 - 2 * x)).mp he
    have h := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-x)).le
    rw [mul_right_comm, ← Real.exp_add, show 2 * x + -x = x by ring] at h
    rw [Real.tanh_eq, abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)),
      div_le_iff₀ (by positivity)]
    linarith
  rcases le_total 0 t with h | h
  · simpa [abs_of_nonneg h] using aux t h
  · simpa [abs_of_nonpos h] using aux (-t) (neg_nonneg.mpr h)

namespace BitFirst

variable {m : ℕ}

/-- Near-boundary changes cost `s a` each, not a full unit. The remaining
count for `d = parallel A v x` is bounded by `RestrictedGram.away_count`. -/
theorem margin_excess (A : Design m n) (v : Vec m) (truth d : Word n)
    {s : ℝ} (a : ℝ) (hs : 0 ≤ s) :
    (∑ i, |Real.tanh (s * field A v truth i)| * miss (d i) (parallel A v truth i)) ≤
      s * a * (near A v truth a).card +
      ((errors d (parallel A v truth) \ near A v truth a).card : ℝ) := by
  let S := near A v truth a
  let T := errors d (parallel A v truth) \ S
  calc
    _ ≤ ∑ i, ((if i ∈ S then s * a else 0) + (if i ∈ T then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : i ∈ S
      · have hn : i ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 h
        rw [ite_eq_left h, ite_eq_right hn, add_zero]
        have hc := abs_tanh_le_abs (s * field A v truth i)
        rw [abs_mul, abs_of_nonneg hs] at hc
        refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) ?_
        · unfold miss; split <;> norm_num
        · exact hc.trans (mul_le_mul_of_nonneg_left (mem_near.mp h) hs)
      · rw [ite_eq_right h, zero_add]
        by_cases he : d i = parallel A v truth i
        · simp [miss, he]
          split <;> norm_num
        · have ht : i ∈ T := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, h⟩
          simpa [miss, he, ht] using (Real.abs_tanh_lt_one (s * field A v truth i)).le
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_ite_mem S (fun _ => s * a),
        Fintype.sum_ite_mem T (fun _ => (1 : ℝ))]
      simp [S, T, mul_comm]

theorem RestrictedGram.excess_bound {k : ℕ} {δ s a : ℝ} {A : Design m n}
    (hR : RestrictedGram A k δ) (hk : 0 < k) (v : Vec m) {truth x : Word n}
    (hx : (errors x truth).card ≤ k) (hs : 0 ≤ s) (ha : 0 < a)
    (hsmall : 16 * δ ^ 2 * (errors x truth).card < k * a ^ 2) :
    (∑ i, |Real.tanh (s * field A v truth i)| *
      miss (parallel A v x i) (parallel A v truth i)) ≤
        s * a * (near A v truth a).card + 16 * δ ^ 2 * (errors x truth).card / a ^ 2 :=
  (margin_excess _ _ _ _ _ hs).trans (add_le_add le_rfl
    ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (hR.away_count hk hx ha.le hsmall)))

/-- Cover the *observable* list by noise tests which do not use the column norms.
This inclusion, unlike conditioning on the good event, preserves the possibility
of using independent columns conditional on the noise vector. -/
theorem RestrictedGram.near_noise {k : ℕ} {δ a : ℝ} {A : Design m n}
    (hR : RestrictedGram A k δ) (hk : 0 < k) (η : Vec m) {truth x : Word n}
    (hx : (errors x truth).card ≤ k) (ha : 0 ≤ a) (he : 16 * δ ^ 2 * k ≤ a ^ 2)
    (hd : ∀ i, |gram A i i - 1| ≤ a) :
    near A (predict A truth + η) x (2 * a) ⊆
      Finset.univ.filter fun i => |1 + signVal (truth i) * applyAT A η i| ≤ 4 * a := by
  intro i hi
  have hf := mem_near.mp hi
  rw [field_decompose _ _ truth, field_at_truth] at hf
  have hp := hR.uniform_perturb hk hx ha he i
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hg := hd i
  cases hb : truth i <;> simp only [hb, signVal, Bool.false_eq_true, ↓reduceIte, abs_le] at * <;>
    constructor <;> linarith

/-! Dyadic contraction levels. The only inputs at a level are the
restricted Gram inequality, the exceptional-site bound, and `k ≥ 1`. -/

def fraction (l : ℕ) : ℝ := 1 / (2 : ℝ) ^ l

def budget (n l : ℕ) := ⌊n * fraction l⌋₊

def tolerance (l : ℕ) := 32 * Real.sqrt (l * fraction l)

def advance (b l : ℕ) := min (3 * l / 2) b

theorem fraction_pos (l : ℕ) : 0 < fraction l := by unfold fraction; positivity

theorem fraction_antitone : Antitone fraction := fun _ _ h =>
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem budget_antitone (n : ℕ) : Antitone (budget n) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left (fraction_antitone h) (by positivity))

theorem budget_le (n l : ℕ) : (budget n l : ℝ) ≤ n * fraction l :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (fraction_pos _).le)

theorem budget_le_n (n l : ℕ) : budget n l ≤ n := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

private theorem level_arithmetic {l l' : ℕ} (hl : 128 ≤ l) (hl' : 2 * l' ≤ 3 * l) :
    655360000 * (l : ℝ) * (2 : ℝ) ^ l' < (2 : ℝ) ^ l * (2 : ℝ) ^ l := by
  have h (j : ℕ) (hj : 64 ≤ j) : 655360000 * (2 * (j : ℝ) + 1) < (2 : ℝ) ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have hj' : (64 : ℝ) ≤ j := by exact_mod_cast hj
      rw [pow_succ, Nat.cast_succ]
      linarith
  have hu : (l : ℝ) ≤ 2 * (↑(l / 2) : ℝ) + 1 := by
    exact_mod_cast (show l ≤ 2 * (l / 2) + 1 by omega)
  calc
    _ < (2 : ℝ) ^ (l / 2) * 2 ^ l' := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 655360000)).trans_lt
        (h _ (by omega))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem level_rate {l l' : ℕ} (hl : 128 ≤ l) (hl' : 2 * l' ≤ 3 * l) :
    (16 * tolerance l ^ 2 / (0.01 : ℝ) ^ 2) * fraction l < fraction l' / 4 := by
  rw [tolerance, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (fraction_pos l).le)]
  unfold fraction
  field_simp
  nlinarith [level_arithmetic hl hl']

theorem rate_lt_quarter {l : ℕ} (hl : 128 ≤ l) :
    16 * tolerance l ^ 2 / (0.01 : ℝ) ^ 2 < 1 / 4 := by
  apply (mul_lt_mul_iff_left₀ (fraction_pos l)).mp
  simpa only [div_eq_inv_mul, mul_one] using level_rate hl (l' := l) (by omega)

variable {A : Design m n} {v : Vec m} {truth x : Word n} {b l l' : ℕ}

def GoodLevel (A : Design m n) (v : Vec m) (truth : Word n) (l l' : ℕ) : Prop :=
  0 < budget n l ∧ RestrictedGram A (budget n l) (tolerance l) ∧
    ∃ E : Finset (Fin n), (E.card : ℝ) ≤ n * fraction l' / 2 ∧ StrongOutside A v truth E 0.01

theorem strong_of_level (hl : 128 ≤ l) (hk : 0 < budget n l)
    (hR : RestrictedGram A (budget n l) (tolerance l)) (η : Vec m)
    (E : Finset (Fin n))
    (hnoise : ∀ i, i ∉ E → -0.98 ≤ signVal (truth i) * applyAT A η i) :
    StrongOutside A (predict A truth + η) truth E 0.01 := by
  refine strong_of_noise A η truth E ?_ hnoise
  intro i
  have ht := hR.diagonal hk i
  simp only [centered, ↓reduceIte] at ht
  have hd := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp (rate_lt_quarter hl)
  nlinarith

theorem goodLevel_of_noise (hl : 128 ≤ l) (hk : 0 < budget n l)
    (hR : RestrictedGram A (budget n l) (tolerance l)) (η : Vec m)
    (E : Finset (Fin n)) (he : (E.card : ℝ) ≤ n * fraction l' / 2)
    (hnoise : ∀ i, i ∉ E → -0.98 ≤ signVal (truth i) * applyAT A η i) :
    GoodLevel A (predict A truth + η) truth l l' :=
  ⟨hk, hR, E, he, strong_of_level hl hk hR η E hnoise⟩

theorem GoodLevel.step (h : GoodLevel A v truth l l') (hl : 128 ≤ l) (hl' : 2 * l' ≤ 3 * l)
    (hs : (errors x truth).card ≤ budget n l) :
    (errors (parallel A v x) truth).card ≤ budget n l' := by
  obtain ⟨hk, hR, E, he, hm⟩ := h
  have hsmall := (div_lt_one (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp
    ((rate_lt_quarter hl).trans (by norm_num))
  have hc := hR.next_count hk hs (by norm_num) hm hsmall
  have hs' : ((errors x truth).card : ℝ) ≤ n * fraction l :=
    le_trans (by exact_mod_cast hs) (budget_le n l)
  have hh := mul_le_mul_of_nonneg_left hs' (by positivity :
    0 ≤ 16 * tolerance l ^ 2 / (0.01 : ℝ) ^ 2)
  have hb := mul_le_mul_of_nonneg_left (level_rate hl hl').le (Nat.cast_nonneg (α := ℝ) n)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (fraction_pos l').le
  apply Nat.le_floor
  linarith

theorem advance_bounds (hb : 128 ≤ b) (t : ℕ) :
    128 ≤ (advance b)^[t] 128 ∧ (advance b)^[t] 128 ≤ b := by
  induction t with
  | zero => exact ⟨le_rfl, hb⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    unfold advance at *
    omega

theorem advance_reaches (hb : 128 ≤ b) {J : ℕ} (hJ : b ≤ 2 ^ J) {t : ℕ} (ht : 2 * J ≤ t) :
    (advance b)^[t] 128 = b := by
  have hh (j : ℕ) : min (2 ^ j) b ≤ (advance b)^[2 * j] 128 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := advance_bounds hb (2 * j)
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      unfold advance at *
      omega
  have hj := hh J
  rw [min_eq_right hJ] at hj
  have he := le_antisymm (advance_bounds hb (2 * J)).2 hj
  have hf : advance b b = b := by unfold advance; omega
  rw [← Nat.sub_add_cancel ht, Function.iterate_add_apply, he, Function.iterate_fixed hf]

theorem iterate_levels (hb : 128 ≤ b)
    (hg : ∀ j, 128 ≤ j → j ≤ b → GoodLevel A v truth j (advance b j))
    (hs : (errors x truth).card ≤ budget n 128) (t : ℕ) :
    (errors ((parallel A v)^[t] x) truth).card ≤ budget n ((advance b)^[t] 128) := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    obtain ⟨hl, hu⟩ := advance_bounds hb t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hg _ hl hu).step hl (by unfold advance; omega) ih

theorem last_ball (hb : 128 ≤ b) {J : ℕ} (hJ : b ≤ 2 ^ J)
    (hg : ∀ j, 128 ≤ j → j ≤ b → GoodLevel A v truth j (advance b j))
    (hs : (errors x truth).card ≤ budget n 128) {t : ℕ} (ht : 2 * J ≤ t) :
    (errors ((parallel A v)^[t] x) truth).card ≤ budget n b := by
  simpa only [advance_reaches hb hJ ht] using iterate_levels hb hg hs t

theorem fixed_last_ball (hb : 128 ≤ b) {J : ℕ} (hJ : b ≤ 2 ^ J)
    (hg : ∀ j, 128 ≤ j → j ≤ b → GoodLevel A v truth j (advance b j))
    (hs : (errors x truth).card ≤ budget n 128) (hx : parallel A v x = x) :
    (errors x truth).card ≤ budget n b := by
  simpa only [Function.iterate_fixed hx] using last_ball hb hJ hg hs (le_refl (2 * J))

theorem bounded_mode_exact {L : ℕ} (hL : n ≤ 2 ^ L) (hk : 2 ≤ budget n 128)
    (hR : RestrictedGram A (budget n 128) (tolerance 128))
    (hs : (errors x truth).card ≤ budget n 128) {E : Finset (Fin n)} (hE : E.card ≤ 1)
    (hm : StrongOutside A v truth E 0.01) :
    (parallel A v)^[2 * L + 4] x = parallel A v truth := by
  refine hR.iterate_eq_genie hk hs hE (by norm_num) hm (rate_lt_quarter le_rfl).le le_rfl
    (t := 2 * L + 2) ?_
  have h : (budget n 128 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (budget_le_n n 128).trans hL
  calc
    _ ≤ (1 / 4 : ℝ) ^ (2 * L + 2) * 2 ^ L := by gcongr
    _ = ((1 / 4 : ℝ) ^ 2 * 2) ^ L * (1 / 4) ^ 2 := by rw [pow_add, pow_mul, mul_pow]; ring
    _ < 2 / 3 := by
      have hu : ((1 / 4 : ℝ) ^ 2 * 2) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith

theorem forty_then_two {k : ℕ} {δ r : ℝ} (hk : 2 ≤ k) (hR : RestrictedGram A k δ)
    (hs : (errors x truth).card ≤ k) {E : Finset (Fin n)} (hE : E.card ≤ 1)
    (hm : StrongOutside A v truth E 0.01) (hr : 16 * δ ^ 2 / (0.01 : ℝ) ^ 2 ≤ r)
    (hr' : r ≤ 1 / 4) (hrk : r ^ 20 * k ≤ 1) :
    (parallel A v)^[42] x = parallel A v truth := by
  refine hR.iterate_eq_genie hk hs hE (by norm_num) hm hr hr' (t := 40) ?_
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ 16 * δ ^ 2 / (0.01 : ℝ) ^ 2).trans hr
  have ht : r ^ 20 ≤ r := pow_le_of_le_one hr0 (by linarith) (by norm_num)
  rw [show 40 = 20 + 20 by norm_num, pow_add, mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) hrk).trans_lt (by linarith)

/-! Linear initialization and entry into the first ball. The gain events
are stated as squared Euclidean inequalities; the norm on `Fin n → ℝ`
itself would be the sup norm. -/

def symbols (x : Word n) : Vec n := fun i => signVal (x i)

def rounded (z : Vec n) : Word n := fun i => hard (z i)

def linearStep (A : Design m n) (v : Vec m) (z : Vec n) : Vec n :=
  z + (1 / 16 : ℝ) • applyAT A (v - applyA A z)

def linearStart (A : Design m n) (v : Vec m) (T : ℕ) : Vec n :=
  (linearStep A v)^[T] 0

def better (A : Design m n) (v : Vec m) (x y : Word n) : Word n :=
  if leastSquares A v x ≤ leastSquares A v y then x else y

def candidate (A : Design m n) (v : Vec m) (warm : Word n) (T K : ℕ) :=
  (parallel A v)^[K] (better A v (rounded (linearStart A v T)) warm)

@[fun_prop] theorem measurable_signVal : Measurable signVal := measurable_of_finite _

theorem measurable_field {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {x : Ω → Word n}
    (hA : Measurable A) (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun z => field (A z) (v z) (x z)) := by
  unfold field gram applyAT predict applyA
  fun_prop

theorem measurable_candidate {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {warm : Ω → Word n}
    (hA : Measurable A) (hv : Measurable v) (hw : Measurable warm) (T K : ℕ) :
    Measurable (fun z => candidate (A z) (v z) (warm z) T K) := by
  have hl (t : ℕ) : Measurable (fun z => (linearStep (A z) (v z))^[t] 0) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      unfold linearStep applyAT applyA
      fun_prop
  have hr : Measurable (fun z => rounded (linearStart (A z) (v z) T)) := by
    have ht := hl T
    unfold rounded linearStart
    fun_prop
  have hi : Measurable (fun z => better (A z) (v z) (rounded (linearStart (A z) (v z) T))
      (warm z)) := by
    refine Measurable.ite (measurableSet_le ?_ ?_) hr hw
    all_goals unfold leastSquares predict applyA; fun_prop
  unfold candidate
  induction K with
  | zero => exact hi
  | succ K ih =>
    simp only [Function.iterate_succ_apply']
    exact measurable_pi_iff.mpr fun i =>
      measurable_hard.comp ((measurable_pi_apply i).comp (measurable_field hA hv ih))

/-- Full-row parallel candidate, before any local list or acceptance tests. -/
def parallelDetector (ρ : ℝ) (warm : Detector n) (bounded : Bool) : Detector n :=
  let L := Nat.clog 2 n
  let J := 1 + Nat.clog 2 L
  let T := min J ⌈ρ ^ (1 / 4 : ℝ)⌉₊
  let K := 4 * J + 80 + (if bounded ∧ (n : ℝ) ^ (9 / 10 : ℝ) < ρ then 2 * L + 4 else 0)
  fun z => candidate (unitDesign z.1) (scaledData ρ z.2) (warm z) T K

theorem measurable_parallelDetector (ρ : ℝ) {warm : Detector n} (hw : Measurable warm)
    (bounded : Bool) : Measurable (parallelDetector ρ warm bounded) := by
  have ha : Measurable (fun z : Observation n => unitDesign z.1) := by
    unfold unitDesign
    fun_prop
  have hv : Measurable (fun z : Observation n => scaledData ρ z.2) := by
    unfold scaledData
    fun_prop
  dsimp only [parallelDetector]
  exact measurable_candidate ha hv hw _ _

theorem measurable_retain {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Vec n}
    {S : Ω → Finset (Fin n)} (hu : Measurable u) (hS : Measurable S) (L : ℕ) :
    Measurable (fun z => retain (u z) (S z) L) := by
  refine measurable_finset_iff.mpr fun i => ?_
  let T := fun z => (S z).filter fun j => toLex (|u z j|, j) < toLex (|u z i|, i)
  have hT : Measurable T := by
    refine measurable_finset_iff.mpr fun j => ?_
    simp only [T, Finset.mem_filter, Prod.Lex.toLex_lt_toLex]
    fun_prop
  simp only [retain, Finset.mem_filter]
  exact ((measurable_finset_mem i).comp hS).and
    ((measurable_of_finite (fun s : Finset (Fin n) => s.card < L)).comp hT)

private theorem measurable_localMask {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {S : Ω → Finset (Word n)}
    (hA : Measurable A) (hv : Measurable v) (hS : Measurable S) :
    Measurable (fun z => localMask (A z) (v z) (S z)) := by
  have hc (y : Word n) : Measurable (fun z => leastSquares (A z) (v z) y) := by
    unfold leastSquares predict applyA
    fun_prop
  refine measurable_pi_iff.mpr fun y => ?_
  unfold localMask
  refine Measurable.ite ?_ measurable_const measurable_const
  exact Measurable.setOf (((measurable_finset_mem y).comp hS).and
    (Measurable.forall fun p => ((measurable_finset_mem p).comp hS).imp
      (measurableSet_setOfPred.mp (measurableSet_le (hc y) (hc p)))))

theorem measurable_near {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {x : Ω → Word n}
    (hf : Measurable (fun z => field (A z) (v z) (x z))) (a : ℝ) :
    Measurable (fun z => near (A z) (v z) (x z) a) := by
  refine measurable_finset_iff.mpr fun i => ?_
  simp only [mem_near]
  exact measurableSet_setOfPred.mp (measurableSet_le
    (((measurable_pi_apply i).comp hf).abs) measurable_const)

private theorem measurable_subcube {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → Word n} {S : Ω → Finset (Fin n)} (hx : Measurable x) (hS : Measurable S) :
    Measurable (fun z => subcube (x z) (S z)) := by
  refine measurable_finset_iff.mpr fun y => ?_
  simp only [mem_subcube, Finset.subset_iff, errors, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Measurable.forall fun i =>
    ((measurable_of_finite (fun b => y i ≠ b)).comp ((measurable_pi_apply i).comp hx)).imp
      ((measurable_finset_mem i).comp hS)

theorem measurable_localList {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {x : Ω → Word n}
    (hA : Measurable A) (hv : Measurable v) (hx : Measurable x) (a : ℝ) (L : ℕ) :
    Measurable (fun z => localList (A z) (v z) (x z) a L) := by
  have hf := measurable_field hA hv hx
  exact measurable_subcube hx (measurable_retain hf (measurable_near hf a) L)

theorem measurable_localCheck {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Design m n} {v : Ω → Vec m} {x : Ω → Word n}
    (hA : Measurable A) (hv : Measurable v) (hx : Measurable x) (a : ℝ) (L : ℕ) :
    Measurable (fun z => localCheck (A z) (v z) (x z) a L) := by
  unfold localCheck
  exact (measurable_of_finite selectWord).comp
    (measurable_localMask hA hv (measurable_localList hA hv hx a L))

/-- The full-row local search used in the transition band, including the hard cap. -/
def localDetector (ρ : ℝ) (warm : Detector n) : Detector n := fun z =>
  localCheck (unitDesign z.1) (scaledData ρ z.2) (parallelDetector ρ warm false z)
    (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (Nat.clog 2 n)

theorem measurable_localDetector (ρ : ℝ) {warm : Detector n} (hw : Measurable warm) :
    Measurable (localDetector ρ warm) := by
  unfold localDetector
  refine measurable_localCheck ?_ ?_ (measurable_parallelDetector _ hw false) _ _
  · unfold unitDesign; fun_prop
  · unfold scaledData; fun_prop

def damping (A : Design m n) (z : Vec n) : Vec n :=
  z - (1 / 16 : ℝ) • applyAT A (applyA A z)

theorem applyA_sub (A : Design m n) (u z : Vec n) :
    applyA A (u - z) = applyA A u - applyA A z := by
  funext r
  simp [applyA, mul_sub, Finset.sum_sub_distrib]

theorem applyAT_sub (A : Design m n) (u z : Vec m) :
    applyAT A (u - z) = applyAT A u - applyAT A z := by
  funext r
  simp [applyAT, mul_sub, Finset.sum_sub_distrib]

theorem projection_adjoint (A : Design m n) (z : Vec n) (w : Vec m) :
    projection z (applyAT A w) = projection (applyA A z) w := by
  simp only [projection, applyA, applyAT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem damping_nonexpansive (hAT : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u) (z : Vec n) :
    sqNorm (damping A z) ≤ sqNorm z := by
  have h : sqNorm (damping A z) = sqNorm z - (1 / 8) * projection z (applyAT A (applyA A z)) +
      (1 / 256) * sqNorm (applyAT A (applyA A z)) := by
    simp only [sqNorm, damping, projection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, projection_adjoint, show projection (applyA A z) (applyA A z) = sqNorm (applyA A z)
    by simp [projection, sqNorm, sq]]
  linarith [hAT (applyA A z), sqNorm_nonneg (applyA A z)]

theorem linearStep_sub (A : Design m n) (v w : Vec m) (z y : Vec n) :
    linearStep A v z - linearStep A w y =
      damping A (z - y) + (1 / 16 : ℝ) • applyAT A (v - w) := by
  simp only [linearStep, damping, applyA_sub, applyAT_sub, smul_sub]
  abel

theorem bias_decreases (hAT : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u) (truth : Word n)
    (T : ℕ) :
    sqNorm (linearStart A (predict A truth) (T + 1) - symbols truth) ≤
      sqNorm (linearStart A (predict A truth) T - symbols truth) := by
  have hf : linearStep A (predict A truth) (symbols truth) = symbols truth := by
    rw [linearStep, show predict A truth = applyA A (symbols truth) by rfl, sub_self,
      show applyAT A 0 = 0 by funext i; simp [applyAT], smul_zero, add_zero]
  let z := linearStart A (predict A truth) T
  have h := linearStep_sub A (predict A truth) (predict A truth) z (symbols truth)
  rw [hf, sub_self, show applyAT A 0 = 0 by funext i; simp [applyAT], smul_zero, add_zero] at h
  rw [linearStart, Function.iterate_succ_apply']
  exact (congrArg sqNorm h).le.trans (damping_nonexpansive hAT _)

def length₂ (z : Vec n) := ‖WithLp.toLp 2 z‖

theorem length₂_nonneg (z : Vec n) : 0 ≤ length₂ z := norm_nonneg _

theorem length₂_sq (z : Vec n) : length₂ z ^ 2 = sqNorm z :=
  EuclideanSpace.real_norm_sq_eq _

theorem length₂_add (z u : Vec n) : length₂ (z + u) ≤ length₂ z + length₂ u :=
  norm_add_le (WithLp.toLp 2 z) (WithLp.toLp 2 u)

/-- Noise accumulates at most linearly in the number of damped linear steps. -/
theorem linearStart_stability (hAT : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u)
    (v w : Vec m) (T : ℕ) :
    length₂ (linearStart A v T - linearStart A w T) ≤ 3 * T * length₂ (v - w) / 16 := by
  induction T with
  | zero => simp [linearStart, length₂]
  | succ T ih =>
    let z := linearStart A v T - linearStart A w T
    have hd : length₂ (damping A z) ≤ length₂ z := by
      apply le_of_sq_le_sq _ (length₂_nonneg _)
      rw [length₂_sq, length₂_sq]
      exact damping_nonexpansive hAT z
    have hu : length₂ (applyAT A (v - w)) ≤ 3 * length₂ (v - w) := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (length₂_nonneg _))
      rw [length₂_sq, mul_pow, length₂_sq]
      norm_num
      exact hAT _
    have hmul (y : Vec n) : length₂ ((1 / 16 : ℝ) • y) = (1 / 16) * length₂ y := by
      unfold length₂
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    unfold linearStart
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', linearStep_sub]
    refine (length₂_add _ _).trans ?_
    rw [hmul, Nat.cast_succ]
    change length₂ (damping A z) + _ ≤ _
    change length₂ z ≤ _ at ih
    linarith

theorem linearStart_error (hAT : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u)
    (truth : Word n) (η : Vec m) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    length₂ (linearStart A (predict A truth + η) T - symbols truth) ≤
      length₂ (linearStart A (predict A truth) T₀ - symbols truth) + 3 * T * length₂ η / 16 := by
  have hm : Antitone (fun t => sqNorm (linearStart A (predict A truth) t - symbols truth)) :=
    antitone_nat_of_succ_le (bias_decreases hAT truth)
  have hb : length₂ (linearStart A (predict A truth) T - symbols truth) ≤
      length₂ (linearStart A (predict A truth) T₀ - symbols truth) := by
    apply le_of_sq_le_sq _ (length₂_nonneg _)
    rw [length₂_sq, length₂_sq]
    exact hm hT
  have hn := linearStart_stability hAT (predict A truth + η) (predict A truth) T
  rw [add_sub_cancel_left] at hn
  rw [← sub_add_sub_cancel _ (linearStart A (predict A truth) T)]
  exact (length₂_add _ _).trans ((add_le_add hn hb).trans_eq (add_comm _ _))

theorem rounded_errors (z : Vec n) (truth : Word n) :
    ((errors (rounded z) truth).card : ℝ) ≤ sqNorm (z - symbols truth) := by
  rw [hamming_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [rounded, Pi.sub_apply, symbols]
  by_cases h : hard (z i) = truth i
  · simpa [miss, h] using sq_nonneg (z i - signVal (truth i))
  · have hp := signed_nonpos_of_error h
    rw [miss, ite_eq_right h]
    nlinarith [sq_nonneg (z i), signVal_sq (truth i)]

theorem predict_error (A : Design m n) (truth y : Word n) :
    predict A truth - predict A y = (2 : ℝ) • applyA A (errorVector truth y) := by
  funext i
  simp only [predict, applyA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hx : truth j <;> cases hy : y j <;> simp [errorVector, errors, hx, hy, signVal] <;> ring

theorem residual_sandwich (A : Design m n) (v : Vec m) (truth y : Word n) :
    let d := sqNorm (applyA A (errorVector truth y))
    2 * d ≤ leastSquares A v y + leastSquares A v truth ∧
      leastSquares A v y ≤ 2 * leastSquares A v truth + 8 * d := by
  dsimp only
  have h (r : Fin m) := congrFun (predict_error A truth y) r
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [leastSquares, sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_le_sum fun r _ => ?_
  · have he := h r
    rw [show predict A truth r = predict A y r + 2 * applyA A (errorVector truth y) r
      by linarith]
    nlinarith [sq_nonneg (v r - predict A y r - applyA A (errorVector truth y) r)]
  · have he := h r
    rw [show predict A y r = predict A truth r - 2 * applyA A (errorVector truth y) r
      by linarith]
    nlinarith [sq_nonneg (v r - predict A truth r - 2 * applyA A (errorVector truth y) r)]

/-- The lower gain is required only on large signed error supports.
Any warm estimate beating the rounded word, including ML, enters the ball. -/
theorem entry_of_residual {z : Vec n} {r : ℝ} {k : ℕ}
    (hgain : ∀ u, sqNorm (applyA A u) ≤ 9 * sqNorm u)
    (hsep : ∀ y, k < (errors y truth).card → r ^ 2 ≤ sqNorm (applyA A (errorVector truth y)))
    (hsmall : 3 * leastSquares A v truth + 72 * sqNorm (z - symbols truth) < 2 * r ^ 2)
    (hbetter : leastSquares A v x ≤ leastSquares A v (rounded z)) :
    (errors x truth).card ≤ k := by
  by_contra! hc
  have hg := hgain (errorVector truth (rounded z))
  have he : sqNorm (errorVector truth (rounded z)) = (errors (rounded z) truth).card :=
    errorVector_norm _ _ (Finset.subset_univ _)
  rw [he] at hg
  linarith [(residual_sandwich A v truth x).1, (residual_sandwich A v truth (rounded z)).2,
    rounded_errors z truth, hsep x hc]

theorem candidate_last_ball {T K J : ℕ} {r : ℝ} (warm : Word n)
    (hgain : ∀ u, sqNorm (applyA A u) ≤ 9 * sqNorm u)
    (hsep : ∀ y, budget n 128 < (errors y truth).card →
      r ^ 2 ≤ sqNorm (applyA A (errorVector truth y)))
    (hsmall : 3 * leastSquares A v truth +
      72 * sqNorm (linearStart A v T - symbols truth) < 2 * r ^ 2)
    (hb : 128 ≤ b) (hJ : b ≤ 2 ^ J) (ht : 2 * J ≤ K)
    (hg : ∀ j, 128 ≤ j → j ≤ b → GoodLevel A v truth j (advance b j)) :
    (errors (candidate A v warm T K) truth).card ≤ budget n b := by
  refine last_ball hb hJ hg (entry_of_residual hgain hsep hsmall ?_) ht
  unfold better
  split
  · exact le_rfl
  · exact le_of_not_ge (by assumption)

/-- The same first-ball hypothesis suffices for data-dependent starts and for
a fixed point. The extra updates before the last 42 stay in the last ball. -/
theorem rare_exact {J : ℕ} (hb : 128 ≤ b) (hJ : b ≤ 2 ^ J)
    (hg : ∀ j, 128 ≤ j → j ≤ b → GoodLevel A v truth j (advance b j))
    (hs : (errors x truth).card ≤ budget n 128) (hk : 2 ≤ budget n b)
    {E : Finset (Fin n)} (hE : E.card ≤ 1) (hm : StrongOutside A v truth E 0.01)
    {r : ℝ} (hr : 16 * tolerance b ^ 2 / (0.01 : ℝ) ^ 2 ≤ r)
    (hr' : r ≤ 1 / 4) (hrk : r ^ 20 * budget n b ≤ 1) :
    (parallel A v)^[4 * J + 80] x = parallel A v truth := by
  rw [show 4 * J + 80 = 42 + (4 * J + 38) by omega, Function.iterate_add_apply]
  exact forty_then_two hk (hg b hb le_rfl).2.1 (last_ball hb hJ hg hs (by omega)) hE hm hr hr' hrk

theorem bounded_exact {L : ℕ} (hL : n ≤ 2 ^ L) (hk : 2 ≤ budget n 128)
    (hR : RestrictedGram A (budget n 128) (tolerance 128))
    (hs : (errors x truth).card ≤ budget n 128) {E : Finset (Fin n)} (hE : E.card ≤ 1)
    (hm : StrongOutside A v truth E 0.01) (J : ℕ) :
    (parallel A v)^[4 * J + 80 + (2 * L + 4)] x = parallel A v truth := by
  rw [add_comm, Function.iterate_add_apply]
  exact bounded_mode_exact hL hk hR
    (hR.iterate_count hk hs hE (by norm_num) hm (rate_lt_quarter le_rfl).le le_rfl _).1 hE hm

/-! Conditional site counts. The test uses one signed column and the noise
only. In particular, neither the column-norm event nor the support of an
iterate is included in the conditioning. -/

open Real

variable {ρ : ℝ} {H : Channel n} {w : Vec n}

def noiseTest (ρ : ℝ) (w u : Vec n) := projection (-w) u / (√n * √ρ)

def noiseSites (ρ : ℝ) (truth : Word n) (H : Channel n) (w : Vec n) (S : Set ℝ) :=
  open Classical in Finset.univ.filter fun i => noiseTest ρ w (column i (flipColumns truth H)) ∈ S

theorem noiseTest_eq (ρ : ℝ) (truth : Word n) (H : Channel n) (w : Vec n) (i : Fin n) :
    noiseTest ρ w (column i (flipColumns truth H)) =
      -(signVal (truth i) * applyAT (unitDesign H) (scaledData ρ w) i) := by
  simp only [noiseTest, projection, column, flipColumns, Pi.neg_apply, applyAT, unitDesign,
    scaledData, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv, mul_inv]; ring

@[simp] theorem mem_noiseSites {S : Set ℝ} {i : Fin n} :
    i ∈ noiseSites ρ truth H w S ↔
      -(signVal (truth i) * applyAT (unitDesign H) (scaledData ρ w) i) ∈ S := by
  simp [noiseSites, noiseTest_eq]

theorem noiseTest_law (ρ : ℝ) (w : Vec n) :
    (normalVec n).map (noiseTest ρ w) =
      (gaussianReal 0 1).map (fun t => √(sqNorm w) * t / (√n * √ρ)) := by
  have h := congrArg (Measure.map (fun x : ℝ => x / (√n * √ρ))) (projection_law (-w))
  rw [Measure.map_map (by fun_prop) (measurable_projection _),
    Measure.map_map (by fun_prop) (by fun_prop), show sqNorm (-w) = sqNorm w by simp [sqNorm]] at h
  exact h

theorem noiseSites_tail (truth : Word n) (k : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    {W : Set (Vec n)} (hW : MeasurableSet W) {p : ℝ} (hp : 0 ≤ p)
    (ht : ∀ w ∉ W, (normalVec n).real (noiseTest ρ w ⁻¹' S) ≤ p) :
    ((channelLaw n).prod (normalVec n)).real
      {s | k ≤ (noiseSites ρ truth s.1 s.2 S).card} ≤
        (normalVec n).real W + n.choose k * p ^ k := by
  classical
  have hm : Measurable (fun s : Channel n × Vec n => noiseSites ρ truth s.1 s.2 S) := by
    refine measurable_finset_iff.mpr fun i => ?_
    simp only [noiseSites, Finset.mem_filter, Finset.mem_univ, true_and]
    apply measurableSet_setOfPred.mp
    exact hS.preimage (show Measurable (fun s : Channel n × Vec n =>
      noiseTest ρ s.2 (column i (flipColumns truth s.1))) by
        unfold noiseTest projection column flipColumns; fun_prop)
  refine prob_le_by_noise
    (((measurable_of_finite (fun U : Finset (Fin n) => k ≤ U.card)).comp hm).setOf)
    hW (by positivity) fun w hw => ?_
  let E := noiseTest ρ w ⁻¹' S
  let F := (Finset.univ : Finset (Fin n)).powersetCard k
  let U := fun T : Finset (Fin n) => {H | ∀ i ∈ T, column i (flipColumns truth H) ∈ E}
  have hE : MeasurableSet E := hS.preimage (by unfold noiseTest; fun_prop)
  have hb (T) (hT : T ∈ F) : (channelLaw n).real (U T) ≤ p ^ k := by
    rw [show (channelLaw n).real (U T) = _ from column_tests truth T hE,
      (Finset.mem_powersetCard.mp hT).2]
    exact pow_le_pow_left₀ measureReal_nonneg (ht w hw) _
  refine (measureReal_mono (s₂ := ⋃ T ∈ F, U T) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le F U).trans ((Finset.sum_le_sum hb).trans_eq ?_))
  · intro H hH
    obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq
      (show k ≤ (noiseSites ρ truth H w S).card from hH)
    exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      fun i hi => (Finset.mem_filter.mp (hsub hi)).2⟩
  · simp [F, Finset.card_powersetCard]

private theorem gaussian_upper {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real (Set.Ici t) ≤ exp (-(t ^ 2) / 2) := by
  refine (measure_ge_le_exp_mul_mgf (X := id) t ht (integrable_exp_mul_gaussianReal t)).trans ?_
  rw [mgf_id_gaussianReal, ← Real.exp_add, Real.exp_le_exp]
  simp only [NNReal.coe_one]
  linarith

private theorem noise_threshold (hρ : 0 < ρ) (hw : sqNorm w ≤ n * (1 + 0.01)) :
    √(sqNorm w) * (0.97 * √ρ) ≤ 0.98 * (√n * √ρ) := by
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt hρ.le,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right hw hρ.le, mul_nonneg (Nat.cast_nonneg n) hρ.le]

theorem weakSites_tail (hn : 0 < n) (hρ : 0 < ρ) (truth : Word n) (k : ℕ) :
    ((channelLaw n).prod (normalVec n)).real
      {s | k ≤ (noiseSites ρ truth s.1 s.2 (Set.Ioi 0.98)).card} ≤
        exp (-(0.01 ^ 2 / 8) * n) + n.choose k * exp (-0.47 * ρ) ^ k := by
  have hu := sqNorm_upper n (by norm_num : (0 : ℝ) ≤ 0.01) (by norm_num)
  refine le_trans ?_ (add_le_add hu le_rfl)
  refine noiseSites_tail truth k measurableSet_Ioi (measurableSet_le measurable_const
    (measurable_sqNorm n)) (by positivity) fun w hw => ?_
  rw [← map_measureReal_apply (by unfold noiseTest; fun_prop) measurableSet_Ioi, noiseTest_law,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  refine (measureReal_mono ?_).trans ((gaussian_upper (by positivity : 0 ≤ 0.97 * √ρ)).trans ?_)
  · intro t ht
    change 0.98 < √(sqNorm w) * t / (√n * √ρ) at ht
    exact le_of_not_gt fun h => ((lt_div_iff₀ (by positivity : 0 < √n * √ρ)).mp ht).not_ge
      ((mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _)).trans
        (noise_threshold hρ (le_of_not_ge hw)))
  · rw [Real.exp_le_exp, mul_pow, Real.sq_sqrt hρ.le]
    linarith

theorem two_weakSites (hn : 0 < n) (hρ : 0 < ρ) (truth : Word n) :
    ((channelLaw n).prod (normalVec n)).real
      {s | 2 ≤ (noiseSites ρ truth s.1 s.2 (Set.Ioi 0.98)).card} ≤
        exp (-(0.01 ^ 2 / 8) * n) + (n : ℝ) ^ 2 * exp (-0.94 * ρ) := by
  refine (weakSites_tail hn hρ truth 2).trans (add_le_add le_rfl ?_)
  rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (-0.47 * ρ) = -0.94 * ρ by norm_num; ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 2) (by positivity)

private theorem choose_tail {k : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 16 * p ≤ q)
    (hk : n * q / 2 ≤ k) :
    (n.choose k : ℝ) * p ^ k ≤ exp (-(n * q / 2)) := by
  have h8 : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (2 * k))
  calc
    _ ≤ ((n : ℝ) ^ k / k.factorial) * p ^ k * 8 ^ k := by
      rw [mul_comm (2 : ℝ) (k : ℝ), Real.exp_nat_mul]
      gcongr
      exact Nat.choose_le_pow_div k n
    _ = (8 * n * p) ^ k / k.factorial := by rw [mul_pow, mul_pow]; ring
    _ ≤ exp (8 * n * p) := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]

/-- A single count suffices simultaneously for every level up to `b`. -/
theorem weakSites_levels (hn : 0 < n) (hρ : 400 ≤ ρ) (hb : 3 * (b : ℝ) ≤ 2 * ρ)
    (truth : Word n) :
    ((channelLaw n).prod (normalVec n)).real
      {s | n * fraction b / 2 < ((noiseSites ρ truth s.1 s.2 (Set.Ioi 0.98)).card : ℝ)} ≤
        exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2)) := by
  let k := ⌈n * fraction b / 2⌉₊
  have hq : 16 * exp (-0.47 * ρ) ≤ fraction b := by
    rw [fraction, le_div_iff₀ (by positivity), show (16 : ℝ) = 2 ^ 4 by norm_num,
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    norm_num
    linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) b)]
  refine (measureReal_mono ?_).trans ((weakSites_tail hn (by linarith : 0 < ρ) truth k).trans
    (add_le_add le_rfl (choose_tail (by positivity) hq (Nat.le_ceil _))))
  exact fun _ hs => Nat.ceil_le.mpr (le_of_lt hs)

theorem goodLevels_of_sites (hk : 0 < budget n b)
    (hg : ∀ j, 128 ≤ j → j ≤ b → RestrictedGram (unitDesign H) (budget n j) (tolerance j))
    (he : ((noiseSites ρ truth H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction b / 2)
    (j : ℕ) (hj : 128 ≤ j) (hj' : j ≤ b) :
    GoodLevel (unitDesign H) (predict (unitDesign H) truth + scaledData ρ w)
      truth j (advance b j) := by
  have ht := budget_antitone n hj'
  refine goodLevel_of_noise hj (hk.trans_le ht) (hg _ hj hj') _ _ (he.trans ?_) ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fraction_antitone (min_le_right _ _)) (by positivity)) (by norm_num)
  · intro i hi
    rw [mem_noiseSites, Set.mem_Ioi] at hi
    linarith

/-! The observable transition-band list. A narrow interval costs its width
times the density at the lower endpoint, not the whole one-sided tail. -/

private theorem gaussian_window {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (gaussianReal 0 1).real (Set.Icc u v) ≤ gaussianPDFReal 0 1 u * (v - u) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← measureReal_congr Ioc_ae_eq_Icc, ← Set.Ioi_sdiff_Ioi,
    measureReal_sdiff (Set.Ioi_subset_Ioi hv) measurableSet_Ioi]
  exact sub_le_comm.mp (Q_tangent hu (hu.trans hv))

private theorem window_test (hn : 0 < n) (hρ : 0 < ρ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.005)
    (hl : n * (1 - 0.01) ≤ sqNorm w) (hu : sqNorm w ≤ n * (1 + 0.01)) :
    (normalVec n).real (noiseTest ρ w ⁻¹' Set.Icc (1 - 4 * a) (1 + 4 * a)) ≤
      16 * a * √ρ * exp (-0.47 * ρ) := by
  have hw : 0 < sqNorm w := lt_of_lt_of_le (by positivity) hl
  let c := √n * √ρ / √(sqNorm w)
  have hc : 0 < c := by unfold c; positivity
  have hl' : 0.97 * √ρ ≤ (1 - 4 * a) * c := by
    unfold c
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm _ (√(sqNorm w))]
    exact (noise_threshold hρ hu).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hu' : c ≤ 2 * √ρ := by
    rw [show c = _ from rfl, div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt hρ.le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_right hl hρ.le, mul_nonneg (Nat.cast_nonneg n) hρ.le]
  have hd : gaussianPDFReal 0 1 ((1 - 4 * a) * c) ≤ exp (-0.47 * ρ) := by
    refine (normal_pdf_antitone (Set.mem_Ici.mpr (by positivity : 0 ≤ 0.97 * √ρ))
      (Set.mem_Ici.mpr (by linarith [Real.sqrt_nonneg ρ])) hl').trans ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow, Real.sq_sqrt hρ.le]
    have hπ : (√(2 * π))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
    exact (mul_le_of_le_one_left (by positivity) hπ).trans (Real.exp_le_exp.mpr (by linarith))
  rw [← map_measureReal_apply (by unfold noiseTest; fun_prop) measurableSet_Icc, noiseTest_law,
    map_measureReal_apply (by fun_prop) measurableSet_Icc]
  have hle : (1 - 4 * a) * c ≤ (1 + 4 * a) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc.le
  refine (measureReal_mono ?_).trans
    ((gaussian_window ((by positivity : 0 ≤ 0.97 * √ρ).trans hl') hle).trans ?_)
  · intro t ht
    change 1 - 4 * a ≤ √(sqNorm w) * t / (√n * √ρ) ∧
      √(sqNorm w) * t / (√n * √ρ) ≤ 1 + 4 * a at ht
    rw [mul_comm (√(sqNorm w)), le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at ht
    simpa only [Set.mem_Icc, c, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < √(sqNorm w)),
      le_div_iff₀ (by positivity : 0 < √(sqNorm w))] using ht
  · rw [mul_comm]
    exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hu' ha]) hd
      (gaussianPDFReal_nonneg _ _ _) (by positivity)

theorem windowSites_tail (hn : 0 < n) (hρ : 0 < ρ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.005)
    (truth : Word n) (k : ℕ) :
    ((channelLaw n).prod (normalVec n)).real
      {s | k ≤ (noiseSites ρ truth s.1 s.2 (Set.Icc (1 - 4 * a) (1 + 4 * a))).card} ≤
        2 * exp (-(0.01 ^ 2 / 8) * n) + (n * (16 * a * √ρ * exp (-0.47 * ρ))) ^ k := by
  let W := {w : Vec n | n * (1 + 0.01) ≤ sqNorm w} ∪ {w | sqNorm w ≤ n * (1 - 0.01)}
  have hW : MeasurableSet W := (measurableSet_le measurable_const (measurable_sqNorm n)).union
    (measurableSet_le (measurable_sqNorm n) measurable_const)
  refine (noiseSites_tail truth k measurableSet_Icc hW
    (by positivity : 0 ≤ 16 * a * √ρ * exp (-0.47 * ρ)) (fun w hw => window_test hn hρ ha ha'
      (le_of_not_ge fun h => hw (Or.inr h)) (le_of_not_ge fun h => hw (Or.inl h)))).trans
      (add_le_add ?_ ?_)
  · rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (sqNorm_upper n (by norm_num) (by norm_num)) (sqNorm_lower n (by norm_num) (by norm_num)))
  · rw [mul_pow (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)

theorem diagonal_tail (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (channelLaw n).real {H | ¬∀ i, |gram (unitDesign H) i i - 1| ≤ a} ≤
      n * (2 * exp (-(a ^ 2 / 8) * n)) := by
  let E := {u : Vec n | n * (1 + a) ≤ sqNorm u} ∪ {u | sqNorm u ≤ n * (1 - a)}
  have hm : MeasurableSet E := (measurableSet_le measurable_const (measurable_sqNorm n)).union
    (measurableSet_le (measurable_sqNorm n) measurable_const)
  have hi (i : Fin n) : (channelLaw n).real (column i ⁻¹' E) ≤ 2 * exp (-(a ^ 2 / 8) * n) := by
    rw [(column_law i).measureReal_preimage hm.nullMeasurableSet, two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (sqNorm_upper n ha ha'.le)
      (sqNorm_lower n ha ha'))
  refine (measureReal_mono (s₂ := ⋃ i, column i ⁻¹' E) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans_eq
      (by simp)))
  intro H hH
  by_contra h
  apply hH
  intro i
  have hl : n * (1 - a) < sqNorm (column i H) :=
    lt_of_not_ge fun e => h (Set.mem_iUnion.mpr ⟨i, Or.inr e⟩)
  have hu : sqNorm (column i H) < n * (1 + a) :=
    lt_of_not_ge fun e => h (Set.mem_iUnion.mpr ⟨i, Or.inl e⟩)
  have he : gram (unitDesign H) i i = sqNorm (column i H) / n := by
    simp only [gram, unitDesign, Pi.smul_apply, smul_eq_mul, ← sq, inv_mul_eq_div, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.sum_div, sqNorm, column]
  rw [he, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith

/-- `Entry` applies to *every* word beating the rounded residual. In particular
the winning warm start and the global minimizer use the same event. -/
def Entry (A : Design m n) (v : Vec m) (truth : Word n) (T : ℕ) : Prop :=
  ∀ y, leastSquares A v y ≤ leastSquares A v (rounded (linearStart A v T)) →
    (errors y truth).card ≤ budget n 128

theorem entry_of_geometry {r : ℝ} {T : ℕ}
    (hgain : ∀ u, sqNorm (applyA A u) ≤ 9 * sqNorm u)
    (hsep : ∀ y, budget n 128 < (errors y truth).card →
      r ^ 2 ≤ sqNorm (applyA A (errorVector truth y)))
    (hsmall : 3 * leastSquares A v truth +
      72 * sqNorm (linearStart A v T - symbols truth) < 2 * r ^ 2) :
    Entry A v truth T := fun _ => entry_of_residual hgain hsep hsmall

theorem Entry.start {T : ℕ} (h : Entry A v truth T) (warm : Word n) :
    (errors (better A v (rounded (linearStart A v T)) warm) truth).card ≤ budget n 128 := by
  apply h
  unfold better
  split
  · exact le_rfl
  · exact le_of_not_ge (by assumption)

theorem entry_iff_starts {T : ℕ} (hi : Function.Injective (leastSquares A v)) :
    Entry A v truth T ↔ ∀ warm,
      (errors (better A v (rounded (linearStart A v T)) warm) truth).card ≤ budget n 128 := by
  refine ⟨Entry.start, fun hs y hy => ?_⟩
  have he : better A v (rounded (linearStart A v T)) y = y := by
    unfold better
    split
    · exact hi (le_antisymm (by assumption) hy)
    · rfl
  simpa only [he] using hs y

theorem Entry.minimizer {T : ℕ} {y : Word n} (h : Entry A v truth T)
    (hu : ∀ u, u ≠ y → leastSquares A v y < leastSquares A v u) :
    (errors y truth).card ≤ budget n 128 := by
  apply h
  exact le_of_not_gt fun e => (hu _ (fun he => e.ne (congrArg (leastSquares A v) he))).not_ge e.le

theorem Entry.local_exact {a : ℝ} {T J L : ℕ} {y : Word n}
    (h : Entry A (predict A truth + v) truth T) (warm : Word n)
    (hb : 128 ≤ b) (hJ : b ≤ 2 ^ J)
    (hg : ∀ j, 128 ≤ j → j ≤ b →
      GoodLevel A (predict A truth + v) truth j (advance b j))
    (ha : 0 ≤ a) (he : 16 * tolerance b ^ 2 * budget n b ≤ a ^ 2)
    (hd : ∀ i, |gram A i i - 1| ≤ a)
    (hc : (Finset.univ.filter fun i => |1 + signVal (truth i) * applyAT A v i| ≤ 4 * a).card ≤ L)
    (hu : ∀ u, u ≠ y → leastSquares A (predict A truth + v) y <
      leastSquares A (predict A truth + v) u) :
    let z := predict A truth + v
    localCheck A z (candidate A z warm T (4 * J + 80)) (2 * a) L = y := by
  intro z
  have hs := h.start warm
  have hy := fixed_of_strict A z y fun i => hu _ (toggle_ne i y)
  have ht := fixed_last_ball hb hJ hg (h.minimizer hu) hy
  have hx := last_ball hb hJ hg hs (show 2 * J ≤ 4 * J + 80 by omega)
  have hp := last_ball hb hJ hg hs (show 2 * J ≤ 4 * J + 79 by omega)
  obtain ⟨hk, hR, _⟩ := hg b hb le_rfl
  refine hR.localCheck_exact hk hp ?_ hx hu ht ha he
    ((Finset.card_le_card (hR.near_noise hk v hx ha he hd)).trans hc)
  exact Function.iterate_succ_apply' _ _ _

def CorrectionGeometry (ρ : ℝ) (truth : Word n) (H : Channel n) (w : Vec n) (b : ℕ) : Prop :=
  let T := min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊
  let A := unitDesign H
  Entry A (predict A truth + scaledData ρ w) truth T ∧
    ∀ j, 128 ≤ j → j ≤ b → RestrictedGram A (budget n j) (tolerance j)

def localRadius (n : ℕ) := (n : ℝ) ^ (-(1 / 4 : ℝ))

private theorem normalized_ml_strict (hρ : 0 < ρ)
    (hi : Function.Injective (cost ρ (H, observe ρ H truth w))) :
    let z : Observation n := (H, observe ρ H truth w)
    let A := unitDesign H
    let v := predict A truth + scaledData ρ w
    ∀ u, u ≠ jointML n ρ z → leastSquares A v (jointML n ρ z) < leastSquares A v u := by
  intro z A v u hne
  have hlt := lt_of_le_of_ne (jointML_spec ρ z u) (fun h => hne (hi h.symm))
  rw [cost_normalized hρ, cost_normalized hρ, mul_lt_mul_iff_right₀ hρ] at hlt
  simpa only [z, scaled_observe hρ] using hlt

theorem localDetector_eq_ML (hρ : 0 < ρ) (warm : Detector n)
    (hb : 128 ≤ b) (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n))) (hk : 0 < budget n b)
    (he : 16 * tolerance b ^ 2 * budget n b ≤ localRadius n ^ 2)
    (hg : CorrectionGeometry ρ truth H w b)
    (hw : ((noiseSites ρ truth H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction b / 2)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ localRadius n)
    (hc : (noiseSites ρ truth H w
      (Set.Icc (1 - 4 * localRadius n) (1 + 4 * localRadius n))).card ≤ Nat.clog 2 n)
    (hi : Function.Injective (cost ρ (H, observe ρ H truth w))) :
    localDetector ρ warm (H, observe ρ H truth w) = jointML n ρ (H, observe ρ H truth w) := by
  let z : Observation n := (H, observe ρ H truth w)
  let A := unitDesign H
  let η := scaledData ρ w
  have hu := normalized_ml_strict hρ hi
  have hcap : (Finset.univ.filter fun i =>
      |1 + signVal (truth i) * applyAT A η i| ≤ 4 * localRadius n).card ≤ Nat.clog 2 n := by
    refine le_trans (Finset.card_le_card ?_) hc
    intro i hi
    have h := abs_le.mp (Finset.mem_filter.mp hi).2
    rw [mem_noiseSites, Set.mem_Icc]
    change 1 - 4 * localRadius n ≤ -(signVal (truth i) * applyAT A η i) ∧
      -(signVal (truth i) * applyAT A η i) ≤ 1 + 4 * localRadius n
    constructor <;> linarith
  have ha : 0 ≤ localRadius n := by unfold localRadius; positivity
  have h := hg.1.local_exact (warm z) hb hJ (goodLevels_of_sites hk hg.2 hw) ha he hd hcap hu
  simp only [localDetector, parallelDetector, Bool.false_eq_true, false_and, ↓reduceIte,
    add_zero, scaled_observe hρ]
  exact h

private theorem unique_cost_sample (hρ : 0 < ρ) (truth : Word n) :
    ∀ᵐ s ∂(channelLaw n).prod (normalVec n),
      Function.Injective (cost ρ (s.1, observe ρ s.1 truth s.2)) := by
  let f := fun (s : Channel n × Vec n) => cost ρ (s.1, observe ρ s.1 truth s.2)
  have hm (x : Word n) : Measurable (fun s => f s x) :=
    (measurable_cost ρ x).comp (show Measurable (fun s : Channel n × Vec n =>
      (s.1, observe ρ s.1 truth s.2)) by unfold observe signal; fun_prop)
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (cost_injective_ae hρ truth)
  change MeasurableSet {s | ∀ x y, f s x = f s y → x = y}
  exact Measurable.setOf (Measurable.forall fun x => Measurable.forall fun y =>
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (hm x) (hm y))).imp measurable_const)

/-- Reduce the geometry exception to channel-only bounds. Entry for every
warm word suffices: distinct residuals remove the tie case almost surely. -/
theorem correctionGeometry_tail (hρ : 0 < ρ) (truth : Word n) (b : ℕ) (F : Set (Channel n))
    (hentry : ∀ H ∈ F, ∀ w, sqNorm w ≤ 3 * n / 2 → ∀ warm,
      let A := unitDesign H
      let v := predict A truth + scaledData ρ w
      let T := min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊
      (errors (better A v (rounded (linearStart A v T)) warm) truth).card ≤ budget n 128)
    (hgram : ∀ j, 128 ≤ j → j ≤ b → (channelLaw n).real
      {H | H ∈ F ∧ ¬RestrictedGram (unitDesign H) (budget n j) (tolerance j)} ≤
        2 * exp (-fraction j * n)) :
    ((channelLaw n).prod (normalVec n)).real {s | ¬CorrectionGeometry ρ truth s.1 s.2 b} ≤
      (channelLaw n).real Fᶜ + (Finset.Icc 128 b).card * (2 * exp (-fraction b * n)) +
        exp (-(0.5 ^ 2 / 8) * n) := by
  let I := Finset.Icc 128 b
  let R := fun j => {H | H ∈ F ∧ ¬RestrictedGram (unitDesign H) (budget n j) (tolerance j)}
  let U := Fᶜ ∪ ⋃ j ∈ I, R j
  let W := {w : Vec n | n * (1 + 0.5) ≤ sqNorm w}
  have hR (j : ℕ) (hj : j ∈ I) : (channelLaw n).real (R j) ≤ 2 * exp (-fraction b * n) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    refine (hgram j hl hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (fraction_antitone hu)) (Nat.cast_nonneg n)
  have hU : (channelLaw n).real U ≤ (channelLaw n).real Fᶜ +
      I.card * (2 * exp (-fraction b * n)) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (measureReal_biUnion_finset_le I R).trans ((Finset.sum_le_sum hR).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  calc
    _ ≤ ((channelLaw n).prod (normalVec n)).real
        ((U ×ˢ Set.univ) ∪ (Set.univ ×ˢ W)) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [unique_cost_sample hρ truth] with s hi
      intro h
      by_contra hh
      have hf : s.1 ∈ F := not_not.mp fun e => hh (.inl ⟨.inl e, Set.mem_univ _⟩)
      have hw : sqNorm s.2 < n * (1 + 0.5) :=
        lt_of_not_ge fun e => hh (.inr ⟨Set.mem_univ _, e⟩)
      apply h
      refine ⟨(entry_iff_starts ?_).mpr (hentry s.1 hf s.2 (by linarith only [hw])), ?_⟩
      · intro u v huv
        apply hi
        simp only [cost_normalized hρ, scaled_observe hρ, huv]
      · intro j hj hj'
        by_contra hbad
        exact hh (.inl ⟨.inr (Set.mem_iUnion₂.mpr
          ⟨j, Finset.mem_Icc.mpr ⟨hj, hj'⟩, hf, hbad⟩), Set.mem_univ _⟩)
    _ ≤ _ := by
      refine (measureReal_union_le _ _).trans ?_
      rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one, one_mul]
      exact add_le_add hU (sqNorm_upper n (by norm_num) (by norm_num))

/-- An outer-probability comparison for the actual capped local detector.
The only unevaluated probability is entry plus restricted Gram failure;
no conditional success of a data-dependent candidate is assumed. -/
theorem localDetector_disagreement (hn : 0 < n) (hρ : 400 ≤ ρ) (truth : Word n)
    (warm : Detector n) (hb : 128 ≤ b) (hr : 3 * (b : ℝ) ≤ 2 * ρ)
    (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n))) (hk : 0 < budget n b)
    (ha : localRadius n ≤ 0.005) (he : 16 * tolerance b ^ 2 * budget n b ≤ localRadius n ^ 2) :
    let μ := (channelLaw n).prod (normalVec n)
    let a := localRadius n
    μ.real {s | localDetector ρ warm (s.1, observe ρ s.1 truth s.2) ≠
      jointML n ρ (s.1, observe ρ s.1 truth s.2)} ≤
      μ.real {s | ¬CorrectionGeometry ρ truth s.1 s.2 b} +
      (exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2))) +
      n * (2 * exp (-(a ^ 2 / 8) * n)) +
      (2 * exp (-(0.01 ^ 2 / 8) * n) +
        (n * (16 * a * √ρ * exp (-0.47 * ρ))) ^ (Nat.clog 2 n + 1)) := by
  intro μ a
  let G := {s : Channel n × Vec n | ¬CorrectionGeometry ρ truth s.1 s.2 b}
  let W := {s : Channel n × Vec n |
    n * fraction b / 2 < ((noiseSites ρ truth s.1 s.2 (Set.Ioi 0.98)).card : ℝ)}
  let D := {H : Channel n | ¬∀ i, |gram (unitDesign H) i i - 1| ≤ a} ×ˢ (Set.univ : Set (Vec n))
  let C := {s : Channel n × Vec n | Nat.clog 2 n + 1 ≤
    (noiseSites ρ truth s.1 s.2 (Set.Icc (1 - 4 * a) (1 + 4 * a))).card}
  have hp : 0 < ρ := by linarith
  have ha0 : 0 ≤ a := by unfold a localRadius; positivity
  have hd : μ.real D ≤ n * (2 * exp (-(a ^ 2 / 8) * n)) := by
    rw [show D = _ from rfl, show μ = _ from rfl, measureReal_prod_prod, probReal_univ, mul_one]
    exact diagonal_tail hn ha0 (by unfold a; linarith)
  calc
    _ ≤ μ.real (G ∪ W ∪ D ∪ C) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [unique_cost_sample hp truth] with s hs
      intro h
      by_contra hh
      have hg : CorrectionGeometry ρ truth s.1 s.2 b :=
        not_not.mp fun e => hh (.inl (.inl (.inl e)))
      apply h
      exact localDetector_eq_ML hp warm hb hJ hk he hg
        (le_of_not_gt fun e => hh (.inl (.inl (.inr e))))
        (not_not.mp fun e => hh (.inl (.inr ⟨e, Set.mem_univ _⟩)))
        (Nat.le_of_not_gt fun e => hh (.inr e)) hs
    _ ≤ _ := by
      refine (measureReal_union_le _ _).trans (add_le_add ?_
        (windowSites_tail hn hp ha0 ha truth (Nat.clog 2 n + 1)))
      refine (measureReal_union_le _ _).trans (add_le_add ?_ hd)
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl (weakSites_levels hn hρ hr truth))

/-- In the rare-error branch the last 42 updates suffice. Above the
bounded-mode cutoff only level 128 and the extra `2L+4` updates are needed. -/
theorem parallelDetector_eq_ML_genie (hρ : 0 < ρ) (warm : Detector n)
    (hb : 128 ≤ b) (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n))) (hk : 2 ≤ budget n b)
    (hr : ρ ≤ (n : ℝ) ^ (9 / 10 : ℝ) →
      (16 * tolerance b ^ 2 / (0.01 : ℝ) ^ 2) ^ 20 * budget n b ≤ 1)
    (hg : CorrectionGeometry ρ truth H w b)
    (hw : (noiseSites ρ truth H w (Set.Ioi 0.98)).card ≤ 1)
    (hi : Function.Injective (cost ρ (H, observe ρ H truth w))) :
    let z : Observation n := (H, observe ρ H truth w)
    parallelDetector ρ warm true z = jointML n ρ z ∧
      jointML n ρ z = fun i => genie ρ i truth z := by
  intro z
  let A := unitDesign H
  let v := predict A truth + scaledData ρ w
  have hk' : 0 < budget n b := by omega
  have he : ((noiseSites ρ truth H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction b / 2 := by
    have h₁ : ((noiseSites ρ truth H w (Set.Ioi 0.98)).card : ℝ) ≤ 1 := by exact_mod_cast hw
    have h₂ : (2 : ℝ) ≤ budget n b := by exact_mod_cast hk
    linarith only [h₁, h₂, budget_le n b]
  have hl := goodLevels_of_sites hk' hg.2 he
  have hR := hg.2 b hb le_rfl
  have hm : StrongOutside A v truth (noiseSites ρ truth H w (Set.Ioi 0.98)) 0.01 := by
    refine strong_of_level hb hk' hR (scaledData ρ w) _ ?_
    intro i hi
    rw [mem_noiseSites, Set.mem_Ioi] at hi
    linarith
  have hu := normalized_ml_strict hρ hi
  have hf := fixed_of_strict A v (jointML n ρ z) fun i => hu _ (toggle_ne i _)
  have hy : jointML n ρ z = parallel A v truth :=
    hR.fixed_eq_genie hk (fixed_last_ball hb hJ hl (hg.1.minimizer hu) hf) hw
      (by norm_num) hm (rate_lt_quarter hb).le hf
  constructor
  · refine Eq.trans ?_ hy.symm
    have hs := hg.1.start (warm z)
    by_cases hd : (n : ℝ) ^ (9 / 10 : ℝ) < ρ
    · simp only [parallelDetector, z, hd, and_self, ↓reduceIte, scaled_observe hρ, candidate]
      exact bounded_exact (Nat.le_pow_clog (by decide : 1 < 2) n)
        (hk.trans (budget_antitone n hb)) (hg.2 128 le_rfl hb) hs hw hm _
    · simp only [parallelDetector, z, hd, and_false, ↓reduceIte, add_zero, scaled_observe hρ,
        candidate]
      exact rare_exact hb hJ hl hs hk hw hm le_rfl (rate_lt_quarter hb).le (hr (le_of_not_gt hd))
  · funext i
    simpa only [genie_eq_parallel, z, parallel_normalized hρ, scaled_observe hρ] using congrFun hy i

theorem parallelDetector_disagreement (hn : 0 < n) (hρ : 0 < ρ) (truth : Word n)
    (warm : Detector n) (hb : 128 ≤ b) (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n)))
    (hk : 2 ≤ budget n b)
    (hr : ρ ≤ (n : ℝ) ^ (9 / 10 : ℝ) →
      (16 * tolerance b ^ 2 / (0.01 : ℝ) ^ 2) ^ 20 * budget n b ≤ 1) :
    let μ := (channelLaw n).prod (normalVec n)
    μ.real {s | let z : Observation n := (s.1, observe ρ s.1 truth s.2)
                parallelDetector ρ warm true z ≠ jointML n ρ z ∨
                  jointML n ρ z ≠ fun i => genie ρ i truth z} ≤
      μ.real {s | ¬CorrectionGeometry ρ truth s.1 s.2 b} +
        (exp (-(0.01 ^ 2 / 8) * n) + (n : ℝ) ^ 2 * exp (-0.94 * ρ)) := by
  intro μ
  let G := {s : Channel n × Vec n | ¬CorrectionGeometry ρ truth s.1 s.2 b}
  let W := {s : Channel n × Vec n | 2 ≤ (noiseSites ρ truth s.1 s.2 (Set.Ioi 0.98)).card}
  calc
    _ ≤ μ.real (G ∪ W) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [unique_cost_sample hρ truth] with s hi
      intro h
      by_contra hh
      obtain ⟨hd, he⟩ := parallelDetector_eq_ML_genie hρ warm hb hJ hk hr
        (not_not.mp fun e => hh (.inl e)) (Nat.le_of_not_gt fun e => hh (.inr e)) hi
      exact h.elim (fun ne => ne hd) (fun ne => ne he)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add le_rfl (two_weakSites hn hρ truth))

/-! ### Weighted excess of the parallel and joint rules

The preceding iterate can be chosen after inspecting the entire sample.
Only the count of sites near the truth's decision boundary is averaged
using a one-column marginal. No laws conditional on successful entry or
contraction are used. -/

def MarginControl (n b : ℕ) (a e : ℝ) : Prop :=
  16 * tolerance b ^ 2 * budget n b ≤ a ^ 2 ∨
    (16 * tolerance b ^ 2 < a ^ 2 ∧ 16 * tolerance b ^ 2 * fraction b ≤ e * a ^ 2)

theorem RestrictedGram.margin_step {a e s : ℝ}
    (hR : RestrictedGram A (budget n b) (tolerance b)) (hk : 0 < budget n b)
    (v : Vec m) (hx : (errors x truth).card ≤ budget n b) (hs : 0 ≤ s)
    (ha : 0 < a) (he : 0 ≤ e) (hc : MarginControl n b a e) :
    (∑ i, |tanh (s * field A v truth i)| *
      miss (parallel A v x i) (parallel A v truth i)) ≤
        s * a * (near A v truth a).card + n * e := by
  refine (margin_excess _ _ _ _ _ hs).trans (add_le_add le_rfl ?_)
  rcases hc with hc | ⟨hd, hc⟩
  · have ht : errors (parallel A v x) (parallel A v truth) ⊆ near A v truth a := by
      intro i hi
      exact mem_near.mpr ((change_requires A v truth x (Finset.mem_filter.mp hi).2).trans
        (hR.uniform_perturb hk hx ha.le hc i))
    rw [Finset.sdiff_eq_empty_iff_subset.mpr ht, Finset.card_empty, Nat.cast_zero]
    positivity
  · have ht : 16 * tolerance b ^ 2 * (errors x truth).card < budget n b * a ^ 2 := by
      rw [mul_comm (budget n b : ℝ)]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right hd (by positivity))
    have hu := (Nat.cast_le.mpr hx).trans (budget_le n b)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp
    refine (hR.away_count hk hx ha.le ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 16 * tolerance b ^ 2),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]

def windowCount (ρ : ℝ) (x : Word n) (a : ℝ) (s : Channel n × Vec n) : ℝ :=
  (noiseSites ρ x s.1 s.2 (Set.Icc (1 - 4 * a) (1 + 4 * a))).card

private theorem near_le_window {a d : ℝ} (hd' : d ≤ 3 * a)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ a) :
    ((near (unitDesign H) (predict (unitDesign H) truth + scaledData ρ w) truth d).card : ℝ)
      ≤ windowCount ρ truth a (H, w) := by
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun i hi => ?_
  have hf := mem_near.mp hi
  rw [field_at_truth] at hf
  rw [mem_noiseSites, Set.mem_Icc]
  have hg := hd i
  cases h : truth i <;> simp only [h, signVal, Bool.false_eq_true, ↓reduceIte, abs_le] at * <;>
    constructor <;> linarith

theorem near_truth_le_window {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ a) :
    ((near (unitDesign H) (predict (unitDesign H) truth + scaledData ρ w) truth a).card : ℝ)
      ≤ windowCount ρ truth a (H, w) :=
  near_le_window (by linarith) hd

theorem window_mean (hn : 0 < n) (hρ : 0 < ρ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.005)
    (x : Word n) :
    let μ := (channelLaw n).prod (normalVec n)
    Integrable (windowCount ρ x a) μ ∧
      (∫ s, windowCount ρ x a s ∂μ) ≤
        n * (2 * exp (-(0.01 ^ 2 / 8) * n) + 16 * a * √ρ * exp (-0.47 * ρ)) := by
  intro μ
  let I := Set.Icc (1 - 4 * a) (1 + 4 * a)
  let U := fun i : Fin n => {s : Channel n × Vec n |
    noiseTest ρ s.2 (column i (flipColumns x s.1)) ∈ I}
  have hm (i) : MeasurableSet (U i) :=
    measurableSet_Icc.preimage (by unfold noiseTest projection column flipColumns; fun_prop)
  have hi (i) := (integrable_const (μ := μ) (1 : ℝ)).indicator (hm i)
  have hc : windowCount ρ x a = fun s => ∑ i, (U i).indicator (fun _ => (1 : ℝ)) s := by
    funext s
    simp [windowCount, noiseSites, U, I, Set.indicator, ← Finset.sum_boole]
  have hp (i) : μ.real (U i) ≤ 2 * exp (-(0.01 ^ 2 / 8) * n) +
      16 * a * √ρ * exp (-0.47 * ρ) := by
    let W := {w : Vec n | n * (1 + 0.01) ≤ sqNorm w} ∪ {w | sqNorm w ≤ n * (1 - 0.01)}
    have hw : MeasurableSet W := (measurableSet_le measurable_const (measurable_sqNorm n)).union
      (measurableSet_le (measurable_sqNorm n) measurable_const)
    have hw' : (normalVec n).real W ≤ 2 * exp (-(0.01 ^ 2 / 8) * n) := by
      rw [two_mul]
      exact (measureReal_union_le _ _).trans (add_le_add
        (sqNorm_upper n (by norm_num) (by norm_num)) (sqNorm_lower n (by norm_num) (by norm_num)))
    refine le_trans ?_ (add_le_add hw' le_rfl)
    refine prob_le_by_noise (hm i) hw (by positivity) fun w h => ?_
    have hI : MeasurableSet (noiseTest ρ w ⁻¹' I) :=
      measurableSet_Icc.preimage (by unfold noiseTest; fun_prop)
    exact (((column_law i).comp (flipColumns_preserving x)).measureReal_preimage
      hI.nullMeasurableSet).trans_le (window_test hn hρ ha ha'
        (le_of_not_ge fun e => h (.inr e)) (le_of_not_ge fun e => h (.inl e)))
  rw [hc]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [fun i => integral_indicator_const (μ := μ) (1 : ℝ) (hm i), smul_eq_mul, mul_one]
  exact (Finset.sum_le_sum (fun i _ => hp i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

def sampleExcess (ρ : ℝ) (D : Detector n) (x : Word n) (s : Channel n × Vec n) :=
  ∑ i, excessLoss ρ D i x (s.1, observe ρ s.1 x s.2)

/-- An exceptional sample costs at most one in normalized BER. The envelope
on the other samples is integrated over the original, unconditional law. -/
theorem B_sub_g_le_of_envelope (hn : 0 < n) (hρ : 0 ≤ ρ) {D : Detector n} (hD : Measurable D)
    (C : Word n → Channel n × Vec n → ℝ) {r c : ℝ}
    (h : ∀ x, let μ := (channelLaw n).prod (normalVec n)
      Integrable (C x) μ ∧ (∀ s, 0 ≤ C x s) ∧ (∫ s, C x s ∂μ) ≤ n * c ∧
        μ.real {s | C x s < sampleExcess ρ D x s} ≤ r) :
    B ρ D - g n ρ ≤ r + c := by
  let μ := (channelLaw n).prod (normalVec n)
  rw [B_sub_g_eq_excess hn hρ hD]
  simp_rw [fun i => risk_eq_word_average ρ (isLoss_excess ρ hD i)]
  rw [← Finset.mul_sum, Finset.sum_comm, inv_mul_le_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine le_trans (b := ∑ _ : Word n, n * (r + c)) (Finset.sum_le_sum fun x _ => ?_) (by simp)
  obtain ⟨hi, hpos, hmean, hp⟩ := h x
  let U := {s | C x s < sampleExcess ρ D x s}
  let T := toMeasurable μ U
  have hm : MeasurableSet T := measurableSet_toMeasurable _ _
  have ht := (integrable_const (μ := μ) (n : ℝ)).indicator hm
  have hb : μ.real T ≤ r := by rw [measureReal_def, measure_toMeasurable]; exact hp
  rw [← integral_finsetSum _ fun i _ => (isLoss_excess ρ hD i).integrable_sample ρ x]
  calc
    _ ≤ ∫ s, T.indicator (fun _ => (n : ℝ)) s + C x s ∂μ := by
      refine integral_mono (integrable_finsetSum _ fun i _ =>
        (isLoss_excess ρ hD i).integrable_sample ρ x) (ht.add hi) fun s => ?_
      change sampleExcess ρ D x s ≤ T.indicator (fun _ => (n : ℝ)) s + C x s
      by_cases hs : s ∈ T
      · rw [Set.indicator_of_mem hs]
        refine le_trans ?_ (le_add_of_nonneg_right (hpos s))
        exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          (Real.le_norm_self _).trans ((isLoss_excess ρ hD i).2 x
            (s.1, observe ρ s.1 x s.2))).trans_eq (by simp)
      · rw [Set.indicator_of_notMem hs, zero_add]
        exact le_of_not_gt (fun e => hs (subset_toMeasurable μ U e))
    _ ≤ _ := by
      rw [integral_add ht hi, integral_indicator_const _ hm, smul_eq_mul, mul_comm _ (n : ℝ),
        mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) hmean

private theorem last_update (hρ : 0 < ρ) {D : Detector n}
    (hD : ∀ z, D z = jointML n ρ z ∨ ∃ warm bounded, D z = parallelDetector ρ warm bounded z)
    (hb : 128 ≤ b) (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n))) (hk : 0 < budget n b)
    (hg : CorrectionGeometry ρ truth H w b)
    (hw : ((noiseSites ρ truth H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction b / 2)
    (hi : Function.Injective (cost ρ (H, observe ρ H truth w))) :
    ∃ y, (errors y truth).card ≤ budget n b ∧ D (H, observe ρ H truth w) =
      parallel (unitDesign H) (predict (unitDesign H) truth + scaledData ρ w) y := by
  let z : Observation n := (H, observe ρ H truth w)
  let A := unitDesign H
  let v := predict A truth + scaledData ρ w
  have hl := goodLevels_of_sites hk hg.2 hw
  rcases hD z with hd | ⟨warm, bounded, hd⟩
  · have hu := normalized_ml_strict hρ hi
    have hf := fixed_of_strict A v (jointML n ρ z) fun i => hu _ (toggle_ne i _)
    exact ⟨_, fixed_last_ball hb hJ hl (hg.1.minimizer hu) hf, hd.trans hf.symm⟩
  · let L := Nat.clog 2 n
    let J := 1 + Nat.clog 2 L
    let T := min J ⌈ρ ^ (1 / 4 : ℝ)⌉₊
    let K := 4 * J + 80 + (if bounded ∧ (n : ℝ) ^ (9 / 10 : ℝ) < ρ then 2 * L + 4 else 0)
    have he : D z = (parallel A v)^[K] (better A v (rounded (linearStart A v T)) (warm z)) := by
      rw [hd]
      simp only [parallelDetector, candidate, z, scaled_observe hρ]
      rfl
    refine ⟨_, last_ball hb hJ hl (hg.1.start (warm z))
      (show 2 * J ≤ K - 1 by unfold K; omega), ?_⟩
    rw [← Function.iterate_succ_apply' (parallel A v), show (K - 1).succ = K by unfold K; omega]
    exact he

/-- One finite estimate for joint ML and both parallel schedules. `e` pays
for off-margin sites, and can be zero under the uniform perturbation test. -/
theorem correction_margins (hn : 0 < n) (hρ : 400 ≤ ρ) {D : Detector n} (hD : Measurable D)
    (hout : ∀ z, D z = jointML n ρ z ∨ ∃ warm bounded, D z = parallelDetector ρ warm bounded z)
    (hb : 128 ≤ b) (hr : 3 * (b : ℝ) ≤ 2 * ρ)
    (hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n))) (hk : 0 < budget n b)
    {a e r : ℝ} (ha : 0 < a) (ha' : a ≤ 0.005) (he : 0 ≤ e) (hc : MarginControl n b a e)
    (hgeom : ∀ x, ((channelLaw n).prod (normalVec n)).real
      {s | ¬CorrectionGeometry ρ x s.1 s.2 b} ≤ r) :
    B ρ D - g n ρ ≤
      (r + (exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2))) +
        n * (2 * exp (-(a ^ 2 / 8) * n))) +
      (ρ * a * (2 * exp (-(0.01 ^ 2 / 8) * n) + 16 * a * √ρ * exp (-0.47 * ρ)) + e) := by
  have hp : 0 < ρ := by linarith
  let μ := (channelLaw n).prod (normalVec n)
  refine B_sub_g_le_of_envelope hn hp.le hD
    (fun x s => ρ * a * windowCount ρ x a s + n * e) fun x => ?_
  obtain ⟨hi, hm⟩ := window_mean hn hp ha.le ha' x
  refine ⟨(hi.const_mul _).add (integrable_const _), fun s => by unfold windowCount; positivity,
    ?_, ?_⟩
  · rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, mul_add (n : ℝ), mul_left_comm (n : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl
  let G := {s : Channel n × Vec n | ¬CorrectionGeometry ρ x s.1 s.2 b}
  let W := {s : Channel n × Vec n |
    n * fraction b / 2 < ((noiseSites ρ x s.1 s.2 (Set.Ioi 0.98)).card : ℝ)}
  let T := {H : Channel n | ¬∀ i, |gram (unitDesign H) i i - 1| ≤ a} ×ˢ (Set.univ : Set (Vec n))
  have ht : μ.real T ≤ n * (2 * exp (-(a ^ 2 / 8) * n)) := by
    rw [show T = _ from rfl, show μ = _ from rfl, measureReal_prod_prod, probReal_univ, mul_one]
    exact diagonal_tail hn ha.le (by linarith)
  refine le_trans (b := μ.real (G ∪ W ∪ T)) ?_ ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (hgeom x) (weakSites_levels hn hρ hr x))) ht))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [unique_cost_sample hp x] with s hs
  intro h
  by_contra hh
  have hg : CorrectionGeometry ρ x s.1 s.2 b := not_not.mp fun h => hh (.inl (.inl h))
  have hd : ∀ i, |gram (unitDesign s.1) i i - 1| ≤ a :=
    not_not.mp fun h => hh (.inr ⟨h, Set.mem_univ _⟩)
  obtain ⟨y, hy, hy'⟩ := last_update hp hout hb hJ hk hg
    (le_of_not_gt fun e => hh (.inl (.inr e))) hs
  have hstep := (hg.2 b hb le_rfl).margin_step hk
    (predict (unitDesign s.1) x + scaledData ρ s.2) hy hp.le ha he hc
  apply (not_lt_of_ge _ h)
  simp only [sampleExcess, excessLoss, confidence_eq_tanh, field_normalized hp,
    genie_eq_parallel, parallel_normalized hp, hy', scaled_observe hp]
  exact hstep.trans (add_le_add
    (mul_le_mul_of_nonneg_left (near_truth_le_window ha.le hd) (by positivity)) le_rfl)

section MarginRates

open Filter

private theorem clog_log_bounds (hn : 1 < n) :
    ((Nat.clog 2 n : ℝ) - 1) * log 2 ≤ log n ∧ log n ≤ (Nat.clog 2 n : ℝ) * log 2 := by
  have hl := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ (Nat.clog 2 n - 1) < n by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn)
  have hu := Real.log_le_log (by positivity) (show (n : ℝ) ≤ 2 ^ Nat.clog 2 n by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
  rw [log_pow, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one] at hl
  rw [log_pow] at hu
  exact ⟨hl.le, hu⟩

private theorem margin_slack {t : ℝ} (ht : 10 ^ 16 ≤ t) :
    100000000 * t ≤ exp (0.001 * t) := by
  have hp : 0 ≤ t := by linarith
  linarith only [hp, mul_le_mul_of_nonneg_right ht hp,
    Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.001 * t by positivity)]

private theorem margin_level {L : ℝ} (hl : 10 ^ 16 ≤ L) (hρ : 10 ^ 16 ≤ ρ) (hr : ρ ≤ 6 * L)
    (hn : exp (0.68 * L) ≤ n) (hn' : (n : ℝ) ≤ exp (0.70 * L)) :
    ∃ b : ℕ, 128 ≤ b ∧ (b : ℝ) ≤ 7 * L / 8 ∧ 3 * (b : ℝ) ≤ 2 * ρ ∧
      100000000 * L ≤ n * fraction b ∧ MarginControl n b (exp (-0.04 * ρ)) (exp (-0.7 * ρ)) := by
  let B := min (2 * ρ / 3) (7 * L / 8)
  let b := ⌊B⌋₊
  have hp : 128 ≤ B := le_min (by linarith) (by linarith)
  have hb : 128 ≤ b := Nat.le_floor (by push_cast; exact hp)
  obtain ⟨hs, ht⟩ := le_min_iff.mp (show (b : ℝ) ≤ B from Nat.floor_le (by linarith))
  have hf := fraction_pos b
  have hq : fraction b = exp (-(b : ℝ) * log 2) := by
    rw [fraction, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have hq₁ : exp (-0.70 * b) ≤ fraction b := by
    rw [hq, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) b]
  have hq₂ : fraction b ≤ exp (-0.69 * b) := by
    rw [hq, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) b]
  refine ⟨b, hb, ht, by linarith, ?_, ?_⟩
  · refine (margin_slack hl).trans (le_trans ?_ (mul_le_mul hn hq₁ (by positivity) (by positivity)))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [ht, hl]
  have hd : 16 * tolerance b ^ 2 ≤ exp (0.001 * ρ) * exp (-0.69 * b) := by
    have h : 16 * 32 ^ 2 * (b : ℝ) ≤ exp (0.001 * ρ) := by
      linarith only [margin_slack hρ, hs, hρ]
    rw [tolerance, mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [mul_assoc] using mul_le_mul h hq₂ hf.le (by positivity)
  have hmin : 2 * ρ / 3 < (b : ℝ) + 1 ∨ 7 * L / 8 < (b : ℝ) + 1 :=
    min_lt_iff.mp (Nat.lt_floor_add_one B)
  rcases hmin with h | h
  · right
    constructor
    · refine hd.trans_lt ?_
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
      linarith only [h, hρ]
    · refine (mul_le_mul hd hq₂ hf.le (by positivity)).trans ?_
      simp only [sq, ← Real.exp_add, Real.exp_le_exp]
      linarith only [h, hρ]
  · left
    have hk := (budget_le n b).trans (mul_le_mul hn' hq₂ hf.le (by positivity))
    refine (mul_le_mul hd hk (Nat.cast_nonneg _) (by positivity)).trans ?_
    simp only [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h, hr, hl]

private theorem margin_error {L : ℝ} (hl : 10 ^ 16 ≤ L) (hρ : 10 ^ 16 ≤ ρ) (hr : ρ ≤ 6 * L)
    (hn : exp (0.68 * L) ≤ n) (hn' : (n : ℝ) ≤ exp (0.70 * L))
    (hm : 100000000 * L ≤ n * fraction b) :
    let a := exp (-0.04 * ρ)
    (exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2))) +
      n * (2 * exp (-(a ^ 2 / 8) * n)) +
      (ρ * a * (2 * exp (-(0.01 ^ 2 / 8) * n) + 16 * a * √ρ * exp (-0.47 * ρ)) +
        exp (-0.7 * ρ)) ≤ 23 * exp (-0.53 * ρ) := by
  intro a
  have hp : 0 < ρ := by linarith
  have ha : 0 < a := Real.exp_pos _
  have hN : 100000000 * L ≤ (n : ℝ) :=
    (margin_slack hl).trans ((Real.exp_le_exp.mpr (by linarith)).trans hn)
  have hN' : 100000000 * L ≤ a ^ 2 * n := by
    refine (margin_slack hl).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hn (sq_nonneg a)))
    unfold a
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hr, hl]
  have ht : exp (-(0.01 ^ 2 / 8) * n) ≤ exp (-0.53 * ρ) :=
    Real.exp_le_exp.mpr (by linarith only [hN, hr, hl])
  have hw : exp (-(n * fraction b / 2)) ≤ exp (-0.53 * ρ) :=
    Real.exp_le_exp.mpr (by linarith only [hm, hr, hl])
  have hd : n * (2 * exp (-(a ^ 2 / 8) * n)) ≤ 2 * exp (-0.53 * ρ) := by
    rw [mul_left_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_)
      (by norm_num)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hN', hr, hl]
  have hs : ρ ≤ exp (0.01 * ρ) :=
    le_trans (by linarith only [hp] : ρ ≤ 100000000 * ρ)
      ((margin_slack hρ).trans (Real.exp_le_exp.mpr (by linarith)))
  have hu : ρ * a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hs ha.le).trans ?_
    unfold a
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hsq : √ρ ≤ exp (0.01 * ρ) :=
    le_trans (le_of_sq_le_sq (by rw [Real.sq_sqrt hp.le]; nlinarith) hp.le) hs
  have hwin : ρ * a * (16 * a * √ρ * exp (-0.47 * ρ)) ≤ 16 * exp (-0.53 * ρ) := by
    calc
      _ ≤ exp (0.01 * ρ) * a * (16 * a * exp (0.01 * ρ) * exp (-0.47 * ρ)) := by gcongr
      _ = _ := by
        unfold a
        rw [show -0.53 * ρ = 0.01 * ρ + -0.04 * ρ + (-0.04 * ρ + 0.01 * ρ + -0.47 * ρ) by ring,
          Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
  have hsmall := mul_le_mul hu (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (by norm_num)
  linarith only [ht, hw, hd, hsmall, hwin, Real.exp_le_exp.mpr (by linarith : -0.7 * ρ ≤ -0.53 * ρ)]

theorem g_exp_lower (hn : 0 < n) (hρ : 0 ≤ ρ) :
    0.1 * ((√(2 * π))⁻¹ * exp (-1)) * exp (-0.51 * ρ) ≤ g n ρ := by
  refine le_trans ?_ (Q_sqrt_le_g hn hρ)
  calc
    _ ≤ 0.1 * gaussianPDFReal 0 1 (√ρ + 0.1) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith only [Real.sq_sqrt hρ, sq_nonneg (√ρ - 5)]
    _ ≤ Q (√ρ) := by
      linarith [Q_tangent (u := √ρ + 0.1) (by positivity) (Real.sqrt_nonneg ρ), Q_pos (√ρ + 0.1)]

private theorem clog_limit : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_gt_atTop (2 ^ k)] with n hn
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le

private theorem margin_size (hn : 1 < n) (hl : 10 ^ 16 ≤ (Nat.clog 2 n : ℝ)) :
    let L := (Nat.clog 2 n : ℝ)
    exp (0.68 * L) ≤ n ∧ (n : ℝ) ≤ exp (0.70 * L) := by
  intro L
  obtain ⟨h₁, h₂⟩ := clog_log_bounds hn
  constructor
  · rw [← Real.le_log_iff_exp_le (by positivity)]
    linarith only [h₁, hl, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (by linarith only [hl] : 0 ≤ L - 1)]
  · rw [← Real.log_le_iff_le_exp (by positivity)]
    linarith only [h₂, hl, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by linarith only [hl] : 0 ≤ L)]

private theorem margin_relative (hn : 0 < n) (hρ : 0 < ρ) {ε C : ℝ} (hε : 0 < ε)
    (h : 50 * (C / (ε * (0.1 * ((√(2 * π))⁻¹ * exp (-1))))) ≤ ρ) :
    C * exp (-0.53 * ρ) ≤ ε * g n ρ := by
  let c := 0.1 * ((√(2 * π))⁻¹ * exp (-1))
  have hc : 0 < c := by unfold c; positivity
  have hh : C ≤ ε * c * exp (0.02 * ρ) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    change 50 * (C / (ε * c)) ≤ ρ at h
    linarith only [h, Real.add_one_le_exp (0.02 * ρ)]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos (-0.53 * ρ)).le).trans ?_
  rw [mul_assoc (ε * c), ← Real.exp_add, show 0.02 * ρ + -0.53 * ρ = -0.51 * ρ by ring,
    mul_assoc ε]
  exact mul_le_mul_of_nonneg_left (g_exp_lower hn hρ.le) hε.le

/-- The lower SNR cutoff is independent of dimension. In the validation
range, `3b ≤ 2ρ` puts the chosen full-row level inside the training geometry. -/
theorem full_margins_above {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, c ≤ ρ → ρ ≤ 6 * (Nat.clog 2 n : ℝ) →
      ∃ b : ℕ, 128 ≤ b ∧ (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8 ∧ 3 * (b : ℝ) ≤ 2 * ρ ∧
        ∀ r : ℝ,
        (∀ x, ((channelLaw n).prod (normalVec n)).real
          {s | ¬CorrectionGeometry ρ x s.1 s.2 b} ≤ r) →
        B_ML n ρ - g n ρ ≤ r + ε * g n ρ ∧
        ∀ warm : Detector n, Measurable warm → ∀ bounded,
          B ρ (parallelDetector ρ warm bounded) - g n ρ ≤ r + ε * g n ρ := by
  let c := 0.1 * ((√(2 * π))⁻¹ * exp (-1))
  have hL : Tendsto (fun n => (Nat.clog 2 n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp clog_limit
  refine ⟨max (10 ^ 16) (50 * (23 / (ε * c))), lt_max_of_lt_left (by norm_num), ?_⟩
  filter_upwards [eventually_gt_atTop 1, hL.eventually (eventually_ge_atTop (10 ^ 16))]
    with n hn hlarge
  intro ρ hr hu
  change 10 ^ 16 ≤ (Nat.clog 2 n : ℝ) at hlarge
  obtain ⟨hρ, hr'⟩ := max_le_iff.mp hr
  have hp : 0 < ρ := by linarith only [hρ]
  obtain ⟨hn₁, hn₂⟩ := margin_size hn hlarge
  obtain ⟨b, hb, hb', hs, hm, hcut⟩ := margin_level hlarge hρ hu hn₁ hn₂
  refine ⟨b, hb, hb', hs, fun r hg => ?_⟩
  have hJ : b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n)) := by
    have h : b ≤ Nat.clog 2 n := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hb', hlarge])
    exact h.trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  have hk : 0 < budget n b := Nat.le_floor (by push_cast; linarith only [hm, hlarge])
  have ha : exp (-0.04 * ρ) ≤ 0.005 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [Real.add_one_le_exp (0.04 * ρ), hρ]
  have hrel : 23 * exp (-0.53 * ρ) ≤ ε * g n ρ :=
    margin_relative (by omega) hp hε hr'
  have aux (D : Detector n) (hD : Measurable D)
      (hout : ∀ z, D z = jointML n ρ z ∨ ∃ warm bounded, D z = parallelDetector ρ warm bounded z) :
      B ρ D - g n ρ ≤ r + ε * g n ρ := by
    refine (correction_margins (by omega) (by linarith : 400 ≤ ρ) hD hout hb hs hJ hk
      (Real.exp_pos _) ha (Real.exp_pos _).le hcut hg).trans ?_
    linarith only [margin_error hlarge hρ hu hn₁ hn₂ hm, hrel]
  exact ⟨aux _ (measurable_jointML _ _) (fun _ => .inl rfl), fun warm hw bounded =>
    aux _ (measurable_parallelDetector ρ hw bounded) (fun _ => .inr ⟨warm, bounded, rfl⟩)⟩

/-- Uniform through the entire transition. The sole probabilistic input
`r` is a bound on the original channel geometry event at the chosen level.
The level is selected before the channel, truth, and warm start. -/
theorem full_margins {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, (Nat.clog 2 n : ℝ) / 8 ≤ ρ → ρ ≤ 6 * (Nat.clog 2 n : ℝ) →
      ∃ b : ℕ, (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8 ∧ ∀ r : ℝ,
        (∀ x, ((channelLaw n).prod (normalVec n)).real
          {s | ¬CorrectionGeometry ρ x s.1 s.2 b} ≤ r) →
        B_ML n ρ - g n ρ ≤ r + ε * g n ρ ∧
        ∀ warm : Detector n, Measurable warm → ∀ bounded,
          B ρ (parallelDetector ρ warm bounded) - g n ρ ≤ r + ε * g n ρ := by
  obtain ⟨c, _, hm⟩ := full_margins_above hε
  filter_upwards [hm, (tendsto_natCast_atTop_atTop.comp clog_limit).eventually
    (eventually_ge_atTop (8 * c))] with n h hn
  intro ρ hr hu
  change 8 * c ≤ (Nat.clog 2 n : ℝ) at hn
  obtain ⟨b, _, hb, _, h'⟩ := h ρ (by linarith only [hr, hn]) hu
  exact ⟨b, hb, h'⟩

end MarginRates

/-! ### Validation on the complementary rows

Use two fresh copies of the experiment and splice their rows. Fixing the
first copy fixes a *cover* of the possible outputs, not the selected word.
This allows arbitrary dependence between scores and arbitrary tie-breaking. -/

namespace Validation

def score (m : ℕ) (ρ : ℝ) (z : Observation n) (last q : Word n) :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), (z.2 i - signal ρ z.1 q i) ^ 2) /
    (n - m : ℕ) + if q = last then 0 else 2 * (1 + ρ) / √(n - m : ℕ)

def Covers (hm : m ≤ n) (D E : Detector n) (K : ℕ) : Prop :=
  ∀ z : Observation n, ∃ S : Finset (Word n), S.card ≤ K ∧
    ∀ z' : Observation n, (∀ i : Fin m, z'.1 (Fin.castLE hm i) = z.1 (Fin.castLE hm i) ∧
      z'.2 (Fin.castLE hm i) = z.2 (Fin.castLE hm i)) → D z' ∈ S ∧ E z' ∈ S

def Wins (m : ℕ) (ρ : ℝ) (D E : Detector n) : Prop :=
  ∀ z, ∃ last, score m ρ z last (D z) ≤ score m ρ z last (E z)

def errorRate (q x : Word n) : ℝ := (errors q x).card / (n : ℝ)

theorem errorRate_bounds (q x : Word n) : 0 ≤ errorRate q x ∧ errorRate q x ≤ 1 := by
  have hc : (errors q x).card ≤ n := by simpa using Finset.card_le_univ (errors q x)
  exact ⟨by unfold errorRate; positivity, div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)⟩

private theorem rate_loss {D : Detector n} (hD : Measurable D) :
    IsLoss (fun x z => errorRate (D z) x) := by
  refine ⟨fun x => (measurable_of_finite (fun q => errorRate q x)).comp hD, fun x z => ?_⟩
  rw [Real.norm_of_nonneg (errorRate_bounds _ _).1]
  exact (errorRate_bounds _ _).2

theorem B_eq_rate (ρ : ℝ) {D : Detector n} (hD : Measurable D) :
    B ρ D = risk ρ (fun x z => errorRate (D z) x) := by
  rw [B_eq_mean_hamming ρ hD, risk_eq_word_average ρ (rate_loss hD)]
  simp only [errorRate, integral_div, ← Finset.sum_div]
  ring

private theorem B_le_of_tail {D E : Detector n} (hD : Measurable D) (hE : Measurable E)
    {a b : ℝ} (ha : 0 ≤ a) (ht : ∀ x, ((channelLaw n).prod (normalVec n)).real
      {s | let z := (s.1, observe ρ s.1 x s.2)
           errorRate (E z) x + a < errorRate (D z) x} ≤ b) :
    B ρ D ≤ B ρ E + (a + b) := by
  let f := fun x z => errorRate (D z) x - errorRate (E z) x
  have hf : IsLoss f := by
    refine ⟨fun x => ((rate_loss hD).1 x).sub ((rate_loss hE).1 x), fun x z => ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    unfold f
    constructor <;> linarith [(errorRate_bounds (D z) x), (errorRate_bounds (E z) x)]
  have he : B ρ D = B ρ E + risk ρ f := by
    rw [B_eq_rate ρ hD, B_eq_rate ρ hE]
    refine risk_add_of_weighted _ (rate_loss hD) (rate_loss hE) hf fun z => ?_
    simp [f, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  refine add_le_add le_rfl (risk_le_of_word_integrals _ hf fun x => ?_)
  let μ := (channelLaw n).prod (normalVec n)
  let F := fun s : Observation n => f x (s.1, observe ρ s.1 x s.2)
  let U := {s | a < F s}
  have hm : Measurable F := (hf.1 x).comp (by unfold observe signal; fun_prop)
  have hu : MeasurableSet U := measurableSet_lt measurable_const hm
  have hi := (integrable_const (μ := μ) (1 : ℝ)).indicator hu
  calc
    _ ≤ ∫ s, a + U.indicator (fun _ => (1 : ℝ)) s ∂μ := by
      refine integral_mono (hf.integrable_sample ρ x) ((integrable_const _).add hi) fun s => ?_
      change F s ≤ a + U.indicator (fun _ => (1 : ℝ)) s
      by_cases hs : s ∈ U
      · rw [Set.indicator_of_mem hs]
        exact ((Real.le_norm_self _).trans (hf.2 _ _)).trans (le_add_of_nonneg_left ha)
      · rw [Set.indicator_of_notMem hs, add_zero]
        exact le_of_not_gt hs
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ hu, smul_eq_mul, mul_one]
      exact add_le_add le_rfl (by simpa only [U, μ, F, f, lt_sub_iff_add_lt', add_comm] using ht x)

abbrev Rows (n : ℕ) := Fin n → Vec (n + 1)

abbrev law (n : ℕ) : Measure (Rows n) := Measure.pi fun _ => normalVec (n + 1)

def unpack (u : Rows n) : Channel n × Vec n :=
  (fun i j => u i j.succ, fun i => u i 0)

theorem unpack_law (n : ℕ) :
    MeasurePreserving unpack (law n) ((channelLaw n).prod (normalVec n)) := by
  have h : MeasurePreserving (fun v : Vec (n + 1) => ((fun i : Fin n => v i.succ), v 0))
      (normalVec (n + 1)) ((normalVec n).prod (gaussianReal 0 1)) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0)
  exact (measurePreserving_arrowProdEquivProdArrow (Vec n) ℝ (Fin n)
    (fun _ => normalVec n) (fun _ => gaussianReal 0 1)).comp
      (measurePreserving_pi (fun _ : Fin n => normalVec (n + 1))
        (fun _ => (normalVec n).prod (gaussianReal 0 1))
        (f := fun _ v => (fun i : Fin n => v i.succ, v 0)) fun _ => h)

def data (ρ : ℝ) (x : Word n) (u : Rows n) : Observation n :=
  ((unpack u).1, observe ρ (unpack u).1 x (unpack u).2)

def splice (m : ℕ) (p : Rows n × Rows n) : Rows n :=
  fun i => if i.val < m then p.1 i else p.2 i

theorem splice_law (m n : ℕ) : MeasurePreserving (splice m) ((law n).prod (law n)) (law n) := by
  let ν := normalVec (n + 1)
  have h (i : Fin n) : MeasurePreserving (fun v : Vec (n + 1) × Vec (n + 1) =>
      if i.val < m then v.1 else v.2) (ν.prod ν) ν := by
    by_cases hi : i.val < m
    · simpa only [hi, ↓reduceIte] using (measurePreserving_fst (μ := ν) (ν := ν))
    · simpa only [hi, ↓reduceIte] using (measurePreserving_snd (μ := ν) (ν := ν))
  exact (measurePreserving_pi (fun _ => ν.prod ν) (fun _ => ν) h).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin n) (fun _ => ν) (fun _ => ν)).symm

private theorem by_splice {T : Set (Channel n × Vec n)} (hT : MeasurableSet T)
    {b : ℝ} (h : ∀ u : Rows n, (law n).real {v | unpack (splice m (u, v)) ∈ T} ≤ b) :
    ((channelLaw n).prod (normalVec n)).real T ≤ b := by
  have hp := (unpack_law n).comp (splice_law m n)
  let V := (unpack ∘ splice m) ⁻¹' T
  have hV : MeasurableSet V := hT.preimage hp.measurable
  have hi := (integrable_const (μ := (law n).prod (law n)) (1 : ℝ)).indicator hV
  rw [← hp.measureReal_preimage hT.nullMeasurableSet, ← integral_indicator_one hV]
  change (∫ p, V.indicator (fun _ => (1 : ℝ)) p ∂(law n).prod (law n)) ≤ b
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const b) fun u => ?_).trans_eq (by simp)
  have hv : MeasurableSet {v | (u, v) ∈ V} := hV.preimage measurable_prodMk_left
  change (∫ v, {v | (u, v) ∈ V}.indicator (fun _ => (1 : ℝ)) v ∂law n) ≤ b
  rw [integral_indicator_const _ hv, smul_eq_mul, mul_one]
  exact h u

private theorem by_training {U : Set (Observation n)} (hu : MeasurableSet U) (x : Word n)
    {b : ℝ} (h : ∀ u : Rows n, (law n).real {v | data ρ x (splice m (u, v)) ∈ U} ≤ b) :
    ((channelLaw n).prod (normalVec n)).real {s | (s.1, observe ρ s.1 x s.2) ∈ U} ≤ b :=
  by_splice (m := m) (hu.preimage (show Measurable (fun s : Channel n × Vec n =>
    (s.1, observe ρ s.1 x s.2)) by unfold observe signal; fun_prop)) h

private def offset (hm : m ≤ n) (i : Fin (n - m)) : Fin n := ⟨m + i.val, by omega⟩

private theorem offset_injective (hm : m ≤ n) : Function.Injective (offset hm) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem sum_tail (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), f i) =
      ∑ j, f (offset hm j) := by
  symm
  refine Finset.sum_bij (fun j _ => offset hm j) ?_
    (fun _ _ _ _ h => offset_injective hm h) ?_ (fun _ _ => rfl)
  · intro j _
    simp [offset]
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le h)⟩

def varianceFactor (ρ : ℝ) (x q : Word n) := 1 + 4 * ρ * errorRate q x

private theorem variance_bounds (hρ : 0 ≤ ρ) (x q : Word n) :
    0 < varianceFactor ρ x q ∧ varianceFactor ρ x q ≤ 1 + 4 * ρ := by
  obtain ⟨h₁, h₂⟩ := errorRate_bounds q x
  unfold varianceFactor
  exact ⟨by positivity, add_le_add le_rfl (mul_le_of_le_one_right (by positivity) h₂)⟩

private def direction (ρ : ℝ) (x q : Word n) : Vec (n + 1) :=
  Fin.cons 1 fun j => √(ρ / n) * (signVal (x j) - signVal (q j))

private theorem direction_sq (hρ : 0 ≤ ρ) (x q : Word n) :
    sqNorm (direction ρ x q) = varianceFactor ρ x q := by
  have h (j : Fin n) : (√(ρ / n) * (signVal (x j) - signVal (q j))) ^ 2 =
      4 * (ρ / n) * miss (q j) (x j) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    cases x j <;> cases q j <;> norm_num [signVal, miss] <;> ring
  simp only [sqNorm, Fin.sum_univ_succ, direction, Fin.cons_zero, Fin.cons_succ, h,
    ← Finset.mul_sum, varianceFactor, errorRate, hamming_eq]
  ring

def standardized (hm : m ≤ n) (ρ : ℝ) (x q : Word n) (v : Rows n) : Vec (n - m) :=
  fun i => projection (direction ρ x q) (v (offset hm i)) / √(varianceFactor ρ x q)

private theorem standardized_projection_law (hm : m ≤ n) (d : Vec (n + 1))
    {V : ℝ} (hd : sqNorm d = V) (hV : 0 < V) :
    MeasurePreserving (fun v : Rows n => fun i => projection d (v (offset hm i)) / √V)
      (law n) (normalVec (n - m)) := by
  let f := fun y => projection d y / √V
  have hf : MeasurePreserving f (normalVec (n + 1)) (gaussianReal 0 1) := by
    refine ⟨by unfold f; fun_prop, ?_⟩
    change (normalVec _).map ((fun t => t / √V) ∘ projection d) = _
    rw [← Measure.map_map (by fun_prop) (measurable_projection _), projection_law,
      hd, Measure.map_map (by fun_prop) (by fun_prop)]
    have he : (fun t => t / √V) ∘ (√V * ·) = id := by
      funext t
      simp only [Function.comp_apply, id_eq]
      field_simp
    rw [he, Measure.map_id]
  have hp : MeasurePreserving (fun v : Rows n => v ∘ offset hm) (law n)
      (Measure.pi fun _ : Fin (n - m) => normalVec (n + 1)) := by
    have h : iIndepFun (fun i (u : Rows n) => u i) (law n) :=
      iIndepFun_pi (μ := fun _ : Fin n => normalVec (n + 1)) (X := fun _ => id)
        (fun _ => aemeasurable_id)
    refine ⟨by unfold Function.comp; fun_prop, ?_⟩
    refine ((h.precomp (offset_injective hm)).map_fun_eq_pi_map
      (fun _ => (measurable_pi_apply _).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : Fin n => normalVec (n + 1)) (offset hm i)).map_eq)
  exact (measurePreserving_pi (fun _ : Fin (n - m) => normalVec (n + 1))
    (fun _ => gaussianReal 0 1) (f := fun _ => f) (fun _ => hf)).comp hp

/-- For fixed truth and a fixed candidate the held-out residual divided by
`√(1 + 4ρ d_H/n)` has independent standard Gaussian coordinates. -/
theorem standardized_law (hm : m ≤ n) (hρ : 0 ≤ ρ) (x q : Word n) :
    MeasurePreserving (standardized hm ρ x q) (law n) (normalVec (n - m)) :=
  standardized_projection_law hm _ (direction_sq hρ x q) (variance_bounds hρ x q).1

theorem score_eq (hm : m ≤ n) (hρ : 0 ≤ ρ) (x q last : Word n) (u v : Rows n) :
    score m ρ (data ρ x (splice m (u, v))) last q =
      varianceFactor ρ x q * sqNorm (standardized hm ρ x q v) / (n - m : ℕ) +
        if q = last then 0 else 2 * (1 + ρ) / √(n - m : ℕ) := by
  have hv := (variance_bounds hρ x q).1
  rw [score, sum_tail hm, sqNorm, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  let r := offset hm i
  have hi : ¬r.val < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have he : (data ρ x (splice m (u, v))).2 r -
      signal ρ (data ρ x (splice m (u, v))).1 q r = projection (direction ρ x q) (v r) := by
    simp only [data, unpack, observe, Pi.add_apply, signal, splice, hi, ↓reduceIte,
      projection, Fin.sum_univ_succ, direction, Fin.cons_zero, Fin.cons_succ, one_mul]
    rw [add_comm, add_sub_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show offset hm i = r from rfl, he, standardized, div_pow, Real.sq_sqrt hv.le,
    mul_div_cancel₀ _ hv.ne']

private def atypical (h : ℕ) (d : ℝ) :=
  {w : Vec h | sqNorm w ≤ h * (1 - d)} ∪ {w : Vec h | h * (1 + d) ≤ sqNorm w}

private theorem score_bounds (hm : m < n) (hρ : 0 ≤ ρ) (x q last : Word n) (u v : Rows n)
    {d : ℝ} (hd : 0 ≤ d) (hp : 1 ≤ d ^ 2 * (n - m : ℕ))
    (ht : standardized hm.le ρ x q v ∉ atypical (n - m) d) :
    let z := data ρ x (splice m (u, v))
    varianceFactor ρ x q - (1 + 4 * ρ) * d ≤ score m ρ z last q ∧
      score m ρ z last q ≤ varianceFactor ρ x q + (1 + 4 * ρ) * d + 2 * (1 + ρ) * d := by
  let N : ℝ := (n - m : ℕ)
  let V := varianceFactor ρ x q
  let Y := sqNorm (standardized hm.le ρ x q v)
  have hn : 0 < N := Nat.cast_pos.mpr (by omega)
  have hv : 0 < V := (variance_bounds hρ x q).1
  have he : V * d ≤ (1 + 4 * ρ) * d := mul_le_mul_of_nonneg_right (variance_bounds hρ x q).2 hd
  have hl : V * (1 - d) ≤ V * Y / N := by
    rw [le_div_iff₀ hn, mul_assoc, mul_comm (1 - d)]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h => ht (.inl h))) hv.le
  have hu : V * Y / N ≤ V * (1 + d) := by
    rw [div_le_iff₀ hn, mul_assoc, mul_comm (1 + d)]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h => ht (.inr h))) hv.le
  have hc : 2 * (1 + ρ) / √N ≤ 2 * (1 + ρ) * d := by
    rw [div_le_iff₀ (by positivity), mul_assoc (2 * (1 + ρ))]
    refine le_mul_of_one_le_right (by positivity) (le_of_sq_le_sq ?_ (by positivity))
    rw [one_pow, mul_pow, Real.sq_sqrt hn.le]
    exact hp
  dsimp only
  rw [score_eq hm.le hρ]
  change V - _ ≤ V * Y / N + (if q = last then 0 else 2 * (1 + ρ) / √N) ∧
    V * Y / N + (if q = last then 0 else 2 * (1 + ρ) / √N) ≤ V + _ + _
  have hc' : 0 ≤ 2 * (1 + ρ) / √N := by positivity
  split <;> constructor <;> linarith only [hl, hu, he, hc, hc']

theorem selection_bound {D E : Detector n} {K : ℕ} (hm : m < n) (hρ : 0 < ρ)
    (hD : Measurable D) (hE : Measurable E) (hc : Covers hm.le D E K) (hw : Wins m ρ D E)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (hp : 1 ≤ d ^ 2 * (n - m : ℕ)) :
    B ρ D ≤ B ρ E + ((5 / 2 + ρ⁻¹) * d + K * (2 * exp (-(d ^ 2 / 8) * (n - m : ℕ)))) := by
  refine B_le_of_tail hD hE (by positivity) fun x => ?_
  let U := {z | errorRate (E z) x + (5 / 2 + ρ⁻¹) * d < errorRate (D z) x}
  have hu : MeasurableSet U := measurableSet_lt (((rate_loss hE).1 x).add measurable_const)
    ((rate_loss hD).1 x)
  refine by_training (m := m) hu x fun u => ?_
  obtain ⟨S, hs, hS⟩ := hc (data ρ x u)
  let F := fun q => standardized hm.le ρ x q ⁻¹' atypical (n - m) d
  have hF (q : Word n) : (law n).real (F q) ≤ 2 * exp (-(d ^ 2 / 8) * (n - m : ℕ)) := by
    have ht : MeasurableSet (atypical (n - m) d) :=
      (measurableSet_le (measurable_sqNorm _) measurable_const).union
        (measurableSet_le measurable_const (measurable_sqNorm _))
    rw [show F q = _ from rfl,
      (standardized_law hm.le hρ.le x q).measureReal_preimage ht.nullMeasurableSet, two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (sqNorm_lower _ hd hd') (sqNorm_upper _ hd hd'.le))
  refine (measureReal_mono (s₂ := ⋃ q ∈ S, F q) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S F).trans ((Finset.sum_le_sum (fun q _ => hF q)).trans ?_))
  · intro v hv
    by_contra hh
    let z := data ρ x (splice m (u, v))
    obtain ⟨hdz, hez⟩ := hS z (by
      intro i
      simp [z, data, unpack, observe, signal, splice, i.isLt])
    obtain ⟨last, hwin⟩ := hw z
    have h (q : Word n) (hq : q ∈ S) :=
      score_bounds hm hρ.le x q last u v hd hp (fun e => hh (Set.mem_iUnion₂.mpr ⟨q, hq, e⟩))
    have h' := (h _ hdz).1.trans (hwin.trans (h _ hez).2)
    change errorRate (E z) x + (5 / 2 + ρ⁻¹) * d < errorRate (D z) x at hv
    apply hv.not_ge
    apply (mul_le_mul_iff_right₀ hρ).mp
    rw [mul_add, ← mul_assoc ρ (5 / 2 + ρ⁻¹), mul_add ρ, mul_inv_cancel₀ hρ.ne']
    unfold varianceFactor at h'
    linarith only [h']
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

open Filter
open scoped Topology

theorem genie_floor (hn : 2 ^ 20 < n) (hρ : 0 ≤ ρ) (hr : ρ ≤ (Nat.clog 2 n : ℝ) / 8) :
    (√(2 * π))⁻¹ * exp (-1) ≤ g n ρ * (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hl : 20 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn
  have hL : (20 : ℝ) < Nat.clog 2 n := by exact_mod_cast hl
  have he : exp ρ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hlog := (clog_log_bounds (by omega : 1 < n)).1
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    nlinarith only [hr, hL, hlog, Real.log_two_gt_d9]
  have hg : (√(2 * π))⁻¹ * exp (-1) * exp (-ρ) ≤ g n ρ := by
    refine le_trans ?_ (Q_sqrt_le_g (by omega) hρ)
    calc
      _ ≤ gaussianPDFReal 0 1 (√ρ + 1) := by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith only [Real.sq_sqrt hρ, sq_nonneg (√ρ - 1)]
      _ ≤ Q (√ρ) := by
        linarith [Q_tangent (u := √ρ + 1) (by positivity) (Real.sqrt_nonneg ρ), Q_pos (√ρ + 1)]
  rw [Real.exp_neg ρ, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos ρ)] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left he (g_pos n ρ).le)

private theorem validation_rate (a : ℝ) :
    Tendsto (fun n : ℕ => ((5 / 2 + a⁻¹) * localRadius n +
      54 * n * (2 * exp (-(1 / 8) * (n : ℝ) ^ (1 / 6 : ℝ)))) * (n : ℝ) ^ (1 / 5 : ℝ))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hn).const_mul
    (5 / 2 + a⁻¹)
  have h₂ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (36 / 5) (1 / 8)
    (by norm_num)).comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn)).const_mul 108
  have h := h₁.add h₂
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [Function.comp_apply, localRadius]
  rw [← Real.rpow_mul (by positivity), show (1 / 6 : ℝ) * (36 / 5) = 1 / 5 + 1 by norm_num,
    Real.rpow_add_one (by positivity), show -(1 / 20 : ℝ) = -(1 / 4) + 1 / 5 by norm_num,
    Real.rpow_add (by positivity)]
  ring

/-- The actual menu size including the fallback. The estimate is relative
to the full-data genie, uniformly up to the last SNR using held-out rows. -/
theorem selection {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, a ≤ ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      ∀ D E : Detector n, Measurable D → Measurable E →
        Covers (Nat.sub_le n ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊) D E
          (14 * (1 + Nat.clog 2 (Nat.clog 2 n)) + 26) →
        Wins (n - ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊) ρ D E →
        B ρ D ≤ B ρ E + ε * g n ρ := by
  have hp : 0 < ε * ((√(2 * π))⁻¹ * exp (-1)) := by positivity
  filter_upwards [eventually_gt_atTop (2 ^ 20),
    (validation_rate a).eventually (gt_mem_nhds hp)] with n hn ht
  intro ρ hρ hr D E hD hE hc hw
  let k := ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let m := n - k
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hk : k ≤ n := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hn'.le (by norm_num))
  have hk' : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hm : m < n := by unfold m; omega
  have hd : 0 ≤ localRadius n := by unfold localRadius; positivity
  have hd' : localRadius n < 1 := by
    rw [localRadius, Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hn' (by norm_num))
  have hs : (n : ℝ) ^ (1 / 6 : ℝ) ≤ localRadius n ^ 2 * (n - m : ℕ) := by
    have he : (n : ℝ) ^ (1 / 6 : ℝ) = localRadius n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [localRadius, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    rw [he, show n - m = k by unfold m; omega]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hK : ((14 * (1 + Nat.clog 2 (Nat.clog 2 n)) + 26 : ℕ) : ℝ) ≤ 54 * n := by
    have aux (j : ℕ) : Nat.clog 2 j ≤ j := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
    have := (aux (Nat.clog 2 n)).trans (aux n)
    exact_mod_cast (by omega : 14 * (1 + Nat.clog 2 (Nat.clog 2 n)) + 26 ≤ 54 * n)
  have hρ' := ha.trans_le hρ
  refine (selection_bound hm hρ' hD hE hc hw hd hd'
    ((Real.one_le_rpow hn'.le (by norm_num)).trans hs)).trans (add_le_add le_rfl ?_)
  apply (mul_le_mul_iff_left₀ (show 0 < (n : ℝ) ^ (1 / 5 : ℝ) by positivity)).mp
  rw [mul_assoc ε]
  refine le_trans ?_ (ht.le.trans (mul_le_mul_of_nonneg_left (genie_floor hn hρ'.le hr) hε.le))
  refine mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (inv_anti₀ ha hρ)) hd)
    (mul_le_mul hK (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      (by positivity) (by positivity))) (by positivity)
  linarith only [hs]

end Validation

/-! ### Training on a row prefix

Use square-channel geometry, but test the omitted rows only against the
actual training iterates. After splicing, these are fixed vectors. The
resulting energy bounds do not assert a lower gain after deleting rows. -/

open Filter

structure TrainingGeometry (H : Channel n) (x : Word n) (T : ℕ) (a : ℝ) : Prop where
  gain : ∀ v, sqNorm (applyA (unitDesign H) v) ≤ 9 * sqNorm v
  dual_gain : ∀ v, sqNorm (applyAT (unitDesign H) v) ≤ 9 * sqNorm v
  bias : length₂ (linearStart (unitDesign H) (predict (unitDesign H) x) T - symbols x) ≤
    a * √n / 16
  separation : ∀ y, budget n 128 < (errors y x).card →
    (a * √n) ^ 2 ≤ sqNorm (applyA (unitDesign H) (errorVector x y))
  restricted : ∀ j, 128 ≤ j → j ≤ Nat.clog 2 n / 8 →
    RestrictedGram (unitDesign H) (budget n j) (tolerance j)

def TrainingGeometryTail : Prop :=
  ∃ T : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ x : Word n,
    (channelLaw n).real {H | ¬TrainingGeometry H x T a} ≤ (n : ℝ)⁻¹

/-- The warm word must work for every completion of the same training rows.
No equivariance or independence from the training channel is required. -/
def Trained (ρ : ℝ) (D : Detector n) : Prop :=
  let m := n - ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let hm : m ≤ n := Nat.sub_le _ _
  let s := ρ * m / n
  let J := 1 + Nat.clog 2 (Nat.clog 2 n)
  ∀ z : Observation n, ∃ warm : Word n, ∀ z' : Observation n,
    (∀ i : Fin m, z'.1 (Fin.castLE hm i) = z.1 (Fin.castLE hm i) ∧
      z'.2 (Fin.castLE hm i) = z.2 (Fin.castLE hm i)) →
    D z' = candidate (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i)))
      (scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))) warm
      (min J ⌈s ^ (1 / 4 : ℝ)⌉₊) (4 * J + 80)

namespace Prefix

def takeRows {α : Type} [SMul ℝ α] (hm : m ≤ n) (v : Fin n → α) : Fin m → α :=
  fun i => (√n / √m) • v (Fin.castLE hm i)

def omitted (m : ℕ) (v : Vec n) : Vec n := fun i => if m ≤ i.val then v i else 0

private theorem take_design (hm : m ≤ n) (hn : 0 < n) (H : Channel n) :
    unitDesign (fun i : Fin m => H (Fin.castLE hm i)) = takeRows hm (unitDesign H) := by
  funext i j
  simp only [unitDesign, takeRows, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity), one_div]

private theorem take_data (hm : m ≤ n) (hρ : 0 < ρ) (v : Vec n) :
    scaledData (ρ * m / n) (fun i : Fin m => v (Fin.castLE hm i)) =
      takeRows hm (scaledData ρ v) := by
  funext i
  simp only [scaledData, takeRows, Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hρ.le, inv_div, div_eq_mul_inv, mul_inv,
    div_eq_mul_inv]
  ring

private theorem sum_split (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin m, f (Fin.castLE hm i)) =
      (∑ i, f i) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), f i := by
  have e : (∑ i : Fin m, f (Fin.castLE hm i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬m ≤ i.val), f i := by
    refine Finset.sum_bij (fun i _ => Fin.castLE hm i) ?_
      (fun _ _ _ _ h => Fin.castLE_injective hm h) ?_ (fun _ _ => rfl)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr i.isLt⟩
    · intro i hi
      exact ⟨⟨i.val, Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  rw [e, eq_sub_iff_add_eq, add_comm, Finset.sum_filter_add_sum_filter_not]

private theorem omitted_sq (m : ℕ) (v : Vec n) :
    sqNorm (omitted m v) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), v i ^ 2 := by
  simp [sqNorm, omitted, Finset.sum_filter, ite_pow]

private theorem take_sq (hm : m ≤ n) (v : Vec n) :
    sqNorm (takeRows hm v) = (n / (m : ℝ)) * (sqNorm v - sqNorm (omitted m v)) := by
  rw [omitted_sq]
  simp only [sqNorm, takeRows, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum]
  rw [sum_split hm (fun i => v i ^ 2)]

private theorem take_residual (hm : m ≤ n) (A : Channel n) (v z : Vec n) :
    takeRows hm v - applyA (takeRows hm A) z = takeRows hm (v - applyA A z) := by
  funext i
  simp [takeRows, applyA, mul_sub, Finset.mul_sum, mul_assoc]

private theorem take_grad (hm : m ≤ n) (A : Channel n) (r : Vec n) :
    applyAT (takeRows hm A) (takeRows hm r) =
      (n / (m : ℝ)) • (applyAT A r - applyAT A (omitted m r)) := by
  funext i
  simp only [applyAT, takeRows, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, omitted, mul_ite,
    mul_zero, ← Finset.sum_filter]
  rw [← sum_split hm (fun j => A j i * r j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem take_cost (hm : m ≤ n) (A : Channel n) (v : Vec n) (x : Word n) :
    leastSquares (takeRows hm A) (takeRows hm v) x =
      (n / (m : ℝ)) * (leastSquares A v x - sqNorm (omitted m (v - predict A x))) := by
  unfold leastSquares predict
  rw [take_residual, take_sq]

def lostField (m : ℕ) (A : Channel n) (v : Vec n) (q : Word n) : Vec n :=
  fun i => sqNorm (omitted m (column i A)) * signVal (q i) +
    applyAT A (omitted m (v - predict A q)) i

theorem take_field (hm : m ≤ n) (A : Channel n) (v : Vec n) (q : Word n) (i : Fin n) :
    field (takeRows hm A) (takeRows hm v) q i =
      (n / (m : ℝ)) * (field A v q i - lostField m A v q i) := by
  have h : gram (takeRows hm A) i i = (n / (m : ℝ)) *
      (gram A i i - sqNorm (omitted m (column i A))) := by
    simpa only [sqNorm, takeRows, column, Pi.smul_apply, smul_eq_mul, sq, gram] using
      take_sq hm (column i A)
  simp only [field, h, predict, take_residual, take_grad, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, lostField]
  ring

variable {T₀ T K J : ℕ} {a e r R : ℝ} {warm : Word n}

open Classical in
def path (A : Design m n) (v : Vec m) (warm : Word n) (T K : ℕ) : Finset (Vec n) :=
  ((Finset.range T).image (linearStart A v)) ∪
    ((Finset.range K).image fun j => symbols (candidate A v warm T j))

private theorem path_card (A : Design m n) (v : Vec m) (warm : Word n) (T K : ℕ) :
    (path A v warm T K).card ≤ T + K := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact Finset.card_image_le.trans_eq (Finset.card_range _)

def Tested (m : ℕ) (A : Channel n) (v : Vec n) (x : Word n) (z : Vec n) : Prop :=
  sqNorm (z - symbols x) ≤ 4 * n →
    sqNorm (omitted m (v - applyA A z)) ≤ 10 * (n - m : ℕ)

private theorem word_test {A : Channel n} {v : Vec n} {q : Word n}
    (h : Tested m A v x (symbols q)) :
    sqNorm (omitted m (v - predict A q)) ≤ 10 * (n - m : ℕ) := by
  apply h
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i => ((symbols q - symbols x) i) ^ 2)
    (g := fun _ => (4 : ℝ)) fun i _ => ?_).trans_eq (by simp [mul_comm])
  cases hq : q i <;> cases hx : x i <;> norm_num [symbols, signVal, hq, hx]

private theorem length_smul (u : Vec n) {c : ℝ} (hc : 0 ≤ c) :
    length₂ (c • u) = c * length₂ u := by
  unfold length₂
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc]

private theorem length_sub (u v : Vec n) : length₂ (u - v) ≤ length₂ u + length₂ v := by
  unfold length₂
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem gain_length {f : Vec n → Vec n} (hf : ∀ u, sqNorm (f u) ≤ 9 * sqNorm u)
    (u : Vec n) : length₂ (f u) ≤ 3 * length₂ u := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (length₂_nonneg _))
  rw [length₂_sq, mul_pow, length₂_sq]
  norm_num
  exact hf _

private theorem scale_bounds (hm : m ≤ n) (hp : 0 < m) (hm' : n ≤ 2 * m)
    (hR : 0 ≤ R) (hr : (↑(n - m) : ℝ) ≤ R ^ 2) :
    let t := n / (m : ℝ)
    1 ≤ t ∧ t ≤ 2 ∧ (t - 1) * √n ≤ 2 * R := by
  intro t
  have hn : 0 < n := hp.trans_le hm
  have ht : t ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hm')
  have hk : (↑(n - m) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
  have hh : (↑(n - m) : ℝ) ≤ R * √n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq]
    exact mul_le_mul hr hk (by positivity) (by positivity)
  refine ⟨(one_le_div (by positivity)).mpr (by exact_mod_cast hm), ht, ?_⟩
  apply (mul_le_mul_iff_left₀ (show 0 < √(n : ℝ) by positivity)).mp
  rw [mul_assoc, Real.mul_self_sqrt (by positivity),
    show (t - 1) * (n : ℝ) = t * ↑(n - m) by
      rw [Nat.cast_sub hm, mul_sub, sub_mul, one_mul, show t * m = n by
        exact div_mul_cancel₀ _ (by positivity)]]
  exact (mul_le_mul ht hh (by positivity) (by norm_num)).trans_eq (mul_assoc _ _ _).symm

private theorem step_diff (hm : m ≤ n) (A : Channel n) (u η y z : Vec n) :
    let t := n / (m : ℝ)
    linearStep (takeRows hm A) (takeRows hm (u + η)) y - linearStep A u z =
      damping A (y - z) + (1 / 16 : ℝ) •
        ((t - 1) • applyAT A (u - applyA A y) + t • applyAT A η -
          t • applyAT A (omitted m (u + η - applyA A y))) := by
  intro t
  have he : applyAT A (u + η - applyA A y) = applyAT A (u - applyA A y) + applyAT A η := by
    funext i
    simp only [applyAT, Pi.add_apply, Pi.sub_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel
  rw [← sub_add_sub_cancel _ (linearStep A u y), add_comm, linearStep_sub A, sub_self,
    show applyAT A 0 = 0 by funext i; simp [applyAT], smul_zero, add_zero]
  congr 1
  simp only [linearStep, take_residual, take_grad, he, smul_sub, smul_add, sub_smul, one_smul, t]
  abel

private theorem step_bound (hm : m ≤ n) {A : Channel n}
    (hg : ∀ u, sqNorm (applyA A u) ≤ 9 * sqNorm u)
    (hd : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u)
    {η y : Vec n} (hη : length₂ η ≤ 2 * R) (hR : 0 ≤ R)
    (hr : (↑(n - m) : ℝ) ≤ R ^ 2)
    (ht : 1 ≤ n / (m : ℝ)) (ht' : n / (m : ℝ) ≤ 2)
    (hs : (n / (m : ℝ) - 1) * √n ≤ 2 * R)
    (hy : length₂ (y - symbols x) ≤ 2 * √n)
    (htest : Tested m A (predict A x + η) x y) (z : Vec n) :
    length₂ (linearStep (takeRows hm A) (takeRows hm (predict A x + η)) y -
      linearStep A (predict A x) z) ≤ length₂ (y - z) + 5 * R := by
  let t := n / (m : ℝ)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hu : length₂ (applyAT A (predict A x - applyA A y)) ≤ 18 * √n := by
    rw [show predict A x = applyA A (symbols x) by rfl, ← applyA_sub]
    have hy' : length₂ (symbols x - y) ≤ 2 * √n := by
      unfold length₂ at *
      rwa [WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub]
    linarith only [gain_length hd (applyA A (symbols x - y)), gain_length hg (symbols x - y), hy']
  have hm' : length₂ (omitted m (predict A x + η - applyA A y)) ≤ 4 * R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [length₂_sq]
    have h := pow_le_pow_left₀ (length₂_nonneg _) hy 2
    rw [length₂_sq, mul_pow, Real.sq_sqrt (by positivity)] at h
    linarith only [htest (by linarith only [h]), hr, sq_nonneg R]
  have h₁ : length₂ ((t - 1) • applyAT A (predict A x - applyA A y)) ≤ 36 * R := by
    rw [length_smul _ (sub_nonneg.mpr ht)]
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht), hs]
  have h₂ : length₂ (t • applyAT A η) ≤ 12 * R := by
    rw [length_smul _ ht0]
    exact (mul_le_mul ht' (gain_length hd _) (length₂_nonneg _) (by norm_num)).trans
      (by linarith only [hη])
  have h₃ : length₂ (t • applyAT A (omitted m (predict A x + η - applyA A y))) ≤ 24 * R := by
    rw [length_smul _ ht0]
    exact (mul_le_mul ht' (gain_length hd _) (length₂_nonneg _) (by norm_num)).trans
      (by linarith only [hm'])
  have hd' : length₂ (damping A (y - z)) ≤ length₂ (y - z) := by
    apply le_of_sq_le_sq _ (length₂_nonneg _)
    rw [length₂_sq, length₂_sq]
    exact damping_nonexpansive hd _
  rw [step_diff]
  refine (length₂_add _ _).trans ?_
  rw [length_smul _ (by norm_num)]
  have hu' := (length_sub _ _).trans (add_le_add ((length₂_add _ _).trans
    (add_le_add h₁ h₂)) h₃)
  exact (add_le_add hd' (mul_le_mul_of_nonneg_left hu' (by norm_num :
    (0 : ℝ) ≤ 1 / 16))).trans (by linarith)

private theorem bias_bound {A : Channel n} (hd : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u)
    (x : Word n) {i j : ℕ} (hij : i ≤ j) :
    length₂ (linearStart A (predict A x) j - symbols x) ≤
      length₂ (linearStart A (predict A x) i - symbols x) := by
  apply le_of_sq_le_sq _ (length₂_nonneg _)
  rw [length₂_sq, length₂_sq]
  have h : Antitone (fun j => sqNorm (linearStart A (predict A x) j - symbols x)) :=
    antitone_nat_of_succ_le (bias_decreases hd x)
  exact h hij

/-- Track the training iterate against the *noiseless square* iteration.
Only its own omitted residual is tested, never a supremum over input vectors. -/
private theorem start_error (hm : m ≤ n) (hp : 0 < m) (hm' : n ≤ 2 * m)
    (hg : TrainingGeometry H x T₀ r) {η : Vec n} (hη : length₂ η ≤ 2 * R)
    (hR : 0 ≤ R) (hr : (↑(n - m) : ℝ) ≤ R ^ 2) (ht : T₀ ≤ T)
    (hsmall : T * (5 * R) ≤ √n) (hsmall' : ((T : ℝ) * 5 + 1) * R ≤ r * √n / 32)
    (htest : ∀ i, i < T → Tested m (unitDesign H) (predict (unitDesign H) x + η) x
      (linearStart (takeRows hm (unitDesign H)) (takeRows hm (predict (unitDesign H) x + η)) i)) :
    length₂ (linearStart (takeRows hm (unitDesign H))
      (takeRows hm (predict (unitDesign H) x + η)) T - symbols x) ≤ r * √n / 8 := by
  let A := unitDesign H
  let y := linearStart (takeRows hm A) (takeRows hm (predict A x + η))
  let z := linearStart A (predict A x)
  obtain ⟨ht₁, ht₂, hs⟩ := scale_bounds hm hp hm' hR hr
  have he (i : ℕ) (hi : i ≤ T) : length₂ (y i - z i) ≤ i * (5 * R) := by
    induction i with
    | zero => simp [y, z, linearStart, length₂]
    | succ i ih =>
      have hii : i ≤ T := by omega
      have hz : length₂ (z i - symbols x) ≤ √n := by
        refine (bias_bound hg.dual_gain x (Nat.zero_le i)).trans ?_
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [length₂_sq, Real.sq_sqrt (by positivity)]
        simp [linearStart, sqNorm, symbols]
      have hy : length₂ (y i - symbols x) ≤ 2 * √n := by
        rw [← sub_add_sub_cancel _ (z i)]
        refine (length₂_add _ _).trans ((add_le_add (ih hii) hz).trans ?_)
        linarith only [hsmall, mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hii)
          (show 0 ≤ 5 * R by positivity)]
      have hstep := step_bound hm hg.gain hg.dual_gain hη hR hr ht₁ ht₂ hs hy
        (htest i hi) (z i)
      rw [Nat.cast_succ, add_mul, one_mul]
      simp only [y, z, linearStart, Function.iterate_succ_apply']
      exact hstep.trans (add_le_add (ih hii) le_rfl)
  change length₂ (y T - symbols x) ≤ _
  rw [← sub_add_sub_cancel _ (z T)]
  refine (length₂_add _ _).trans ((add_le_add (he T le_rfl)
    ((bias_bound hg.dual_gain x ht).trans hg.bias)).trans ?_)
  linarith only [hsmall', hR, mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hR]

private theorem entry (hm : m ≤ n) (hp : 0 < m) (hm' : n ≤ 2 * m)
    (hg : TrainingGeometry H x T₀ r) (hr₀ : 0 < r) {η : Vec n} (hη : length₂ η ≤ 2 * R)
    (hR : 0 ≤ R) (hr : (↑(n - m) : ℝ) ≤ R ^ 2) (ht : T₀ ≤ T)
    (hsmall : T * (5 * R) ≤ √n) (hsmall' : ((T : ℝ) * 5 + 1) * R ≤ r * √n / 32) (hK : 0 < K)
    (htest : ∀ z ∈ path (takeRows hm (unitDesign H))
      (takeRows hm (predict (unitDesign H) x + η)) warm T K,
        Tested m (unitDesign H) (predict (unitDesign H) x + η) x z) :
    (errors (candidate (takeRows hm (unitDesign H))
      (takeRows hm (predict (unitDesign H) x + η)) warm T 0) x).card ≤ budget n 128 := by
  let A := unitDesign H
  let v := predict A x + η
  let z := linearStart (takeRows hm A) (takeRows hm v) T
  let q := candidate (takeRows hm A) (takeRows hm v) warm T 0
  have hz : length₂ (z - symbols x) ≤ r * √n / 8 :=
    start_error hm hp hm' hg hη hR hr ht hsmall hsmall' fun i hi =>
      htest _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  have hq : sqNorm (omitted m (v - predict A q)) ≤ 10 * (n - m : ℕ) :=
    word_test (htest _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr hK))))
  have hn : 0 < n := hp.trans_le hm
  have hbetter : leastSquares (takeRows hm A) (takeRows hm v) q ≤
      leastSquares (takeRows hm A) (takeRows hm v) (rounded z) := by
    change leastSquares _ _ (better _ _ (rounded z) warm) ≤ _
    unfold better
    split
    · exact le_rfl
    · exact le_of_not_ge (by assumption)
  rw [take_cost, take_cost, mul_le_mul_iff_right₀ (by positivity)] at hbetter
  have hb := hg.gain (errorVector x (rounded z))
  rw [show sqNorm (errorVector x (rounded z)) = (errors (rounded z) x).card from
    errorVector_norm _ _ (Finset.subset_univ _)] at hb
  have hres : leastSquares A v x ≤ (2 * R) ^ 2 := by
    rw [leastSquares, show v = _ from rfl, add_sub_cancel_left, ← length₂_sq]
    exact pow_le_pow_left₀ (length₂_nonneg _) hη 2
  have hR' : R ≤ r * √n / 32 := by
    linarith only [hsmall', mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hR]
  have he := pow_le_pow_left₀ (length₂_nonneg _) hz 2
  rw [length₂_sq] at he
  change (errors q x).card ≤ _
  by_contra! hbad
  linarith only [hg.separation q hbad, hb, he, hres, (residual_sandwich A v x q).1,
    (residual_sandwich A v x (rounded z)).2, rounded_errors z x, hbetter, hq, hr,
    sqNorm_nonneg (omitted m (v - predict A (rounded z))), pow_le_pow_left₀ hR hR' 2,
    sq_pos_of_pos (by positivity : 0 < r * √n)]

theorem lostField_sq (hm : m ≤ n) {A : Channel n} {v : Vec n} {q : Word n}
    (hd : ∀ u, sqNorm (applyAT A u) ≤ 9 * sqNorm u)
    (hdiag : ∀ i, |gram A i i - 1| ≤ a) (ha : a ≤ 0.005)
    (htest : Tested m A v x (symbols q)) :
    sqNorm (lostField m A v q) ≤ 256 * (n - m : ℕ) := by
  let d := fun i => sqNorm (omitted m (column i A))
  have hrow (i : Fin n) : sqNorm (A i) ≤ 9 := by
    have h := hd (fun j => if j = i then 1 else 0)
    simpa [applyAT, sqNorm, mul_ite, ite_pow] using h
  have ht : (∑ i, d i) ≤ (n - m : ℕ) * (9 : ℝ) := by
    simp only [d, omitted_sq, column]
    rw [Finset.sum_comm, Validation.sum_tail hm]
    exact (Finset.sum_le_sum (fun _ _ => hrow _)).trans_eq (by simp)
  have hd' (i : Fin n) : d i ≤ 2 := by
    have hi : d i ≤ gram A i i := by
      simp only [d, omitted_sq, column, gram, sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_self_nonneg _
    linarith only [hi, (abs_le.mp (hdiag i)).2, ha]
  let u := omitted m (v - predict A q)
  have he : sqNorm (lostField m A v q) ≤ ∑ i, (4 * d i + 2 * (applyAT A u i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    change (d i * signVal (q i) + applyAT A u i) ^ 2 ≤ _
    have hi : 0 ≤ d i := sqNorm_nonneg _
    have hi' : (d i * signVal (q i)) ^ 2 ≤ 2 * d i := by
      rw [mul_pow, signVal_sq, mul_one, sq]
      exact mul_le_mul_of_nonneg_right (hd' i) hi
    linarith only [hi', sq_nonneg (d i * signVal (q i) - applyAT A u i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he
  change _ ≤ 4 * (∑ i, d i) + 2 * sqNorm (applyAT A u) at he
  linarith only [he, ht, hd u, word_test htest, Nat.cast_nonneg (α := ℝ) (n - m)]

/-! The two sources of perturbation are counted separately. In particular,
the Gram estimate is used on the square channel, not the row prefix. -/

private def large (u : Vec n) (d : ℝ) := Finset.univ.filter fun i => d < |u i|

private theorem small {u : Vec n} {d : ℝ} {i : Fin n} (h : i ∉ large u d) : |u i| ≤ d :=
  le_of_not_gt fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)

private theorem count_lost {u : Vec n} (ha : 0 < a) (hu : sqNorm u ≤ n * e * a ^ 2) :
    ((large u a).card : ℝ) ≤ n * e := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ hu
  refine (Finset.sum_le_sum (g := fun i => (u i) ^ 2) fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
  exact (pow_le_pow_left₀ ha.le (Finset.mem_filter.mp hi).2.le 2).trans_eq (sq_abs _)

private theorem count_perturb {A : Channel n} {y : Word n}
    (hR : RestrictedGram A (budget n l) (tolerance l)) (hk : 0 < budget n l)
    (hy : (errors y x).card ≤ budget n l) (ha : 0 < a) (hc : MarginControl n l a e)
    (he : 0 ≤ e) : ((large (perturb A x y) a).card : ℝ) ≤ n * e := by
  rcases hc with h | ⟨h, hc⟩
  · have hu : large (perturb A x y) a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (not_lt_of_ge (hR.uniform_perturb hk hy ha.le h i)) (Finset.mem_filter.mp hi).2
    rw [hu, Finset.card_empty, Nat.cast_zero]
    positivity
  have ht : 16 * tolerance l ^ 2 * (errors y x).card < budget n l * a ^ 2 := by
    rw [mul_comm (budget n l : ℝ)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right h (by positivity))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp
  refine (threshold_count ha.le (fun _ hi => (Finset.mem_filter.mp hi).2.le)
    (hR.perturb_energy hk x y hy) ht).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hy).trans (budget_le n l))
    (show 0 ≤ 16 * tolerance l ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]

private theorem update (hm : m ≤ n) (hp : 0 < m) (A : Channel n) (v : Vec n)
    (x y : Word n) (i : Fin n) :
    parallel (takeRows hm A) (takeRows hm v) y i =
      hard (field A v x i + (perturb A x y i - lostField m A v y i)) := by
  have hn : 0 < n := hp.trans_le hm
  rw [parallel, take_field, field_decompose _ _ x, add_sub_assoc]
  simp only [hard, mul_nonneg_iff_of_pos_left (by positivity : 0 < n / (m : ℝ))]

private theorem next (hm : m ≤ n) (hp : 0 < m) {y : Word n}
    (hl : 128 ≤ l) (hl' : 2 * l' ≤ 3 * l) (hk : 0 < budget n l)
    (hg : RestrictedGram (unitDesign H) (budget n l) (tolerance l))
    (hy : (errors y x).card ≤ budget n l)
    (hw : ((noiseSites ρ x H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction l' / 2)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ a) (ha : a ≤ 0.004)
    (ht : ((large (lostField m (unitDesign H)
      (predict (unitDesign H) x + scaledData ρ w) y) a).card : ℝ) ≤ n * fraction l' / 4) :
    (errors (parallel (takeRows hm (unitDesign H))
      (takeRows hm (predict (unitDesign H) x + scaledData ρ w)) y) x).card ≤ budget n l' := by
  let A := unitDesign H
  let v := predict A x + scaledData ρ w
  let E := noiseSites ρ x H w (Set.Ioi 0.98)
  let P := large (perturb A x y) 0.01
  let U := large (lostField m A v y) a
  have hP : (P.card : ℝ) ≤ n * (fraction l' / 4) := by
    have hc : MarginControl n l 0.01 (fraction l' / 4) := by
      right
      constructor
      · exact (div_lt_one (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp
          ((rate_lt_quarter hl).trans (by norm_num))
      · have hr := (level_rate hl hl').le
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at hr
        exact hr
    exact count_perturb hg hk hy (by norm_num) hc (by have := fraction_pos l'; positivity)
  have hs : errors (parallel (takeRows hm A) (takeRows hm v) y) x ⊆ E ∪ (P ∪ U) := by
    intro i hi
    by_contra h
    obtain ⟨hE, hPU⟩ := not_or.mp (mt Finset.mem_union.mpr h)
    obtain ⟨hpi, hui⟩ := not_or.mp (mt Finset.mem_union.mpr hPU)
    have hnoise : -0.98 ≤ signVal (x i) * applyAT A (scaledData ρ w) i := by
      unfold E at hE
      rw [mem_noiseSites, Set.mem_Ioi] at hE
      exact neg_le.mp (le_of_not_gt hE)
    have hf : 0.02 - a ≤ signVal (x i) * field A v x i := by
      unfold v
      rw [field_at_truth, mul_add, mul_left_comm, signVal_mul_self, mul_one]
      linarith only [hnoise, (abs_le.mp (hd i)).1]
    have hbad := (Finset.mem_filter.mp hi).2
    rw [update hm hp A v x] at hbad
    have hu := signed_nonpos_of_error hbad
    rw [mul_add] at hu
    have h₁ := abs_le.mp (small hpi)
    have h₂ := abs_le.mp (small hui)
    cases hx : x i <;> simp only [hx, signVal, Bool.false_eq_true, ↓reduceIte] at hf hu <;>
      linarith only [hf, hu, h₁, h₂, ha]
  apply Nat.le_floor
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)))
  push_cast at hc
  exact (hc.trans (add_le_add hw (add_le_add hP ht))).trans_eq (by ring)

private theorem last (hm : m ≤ n) (hp : 0 < m) {y : Word n}
    (hg : RestrictedGram (unitDesign H) (budget n b) (tolerance b)) (hk : 0 < budget n b)
    (hy : (errors y x).card ≤ budget n b) (hρ : 0 ≤ ρ)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ a) (ha : 0 < a) (he : 0 ≤ e)
    (hc : MarginControl n b a e)
    (ht : ((large (lostField m (unitDesign H)
      (predict (unitDesign H) x + scaledData ρ w) y) a).card : ℝ) ≤ n * e) :
    let A := unitDesign H
    let v := predict A x + scaledData ρ w
    let d := parallel (takeRows hm A) (takeRows hm v) y
    (∑ i, |tanh (ρ * field A v x i)| * miss (d i) (parallel A v x i)) ≤
      2 * (ρ * a * windowCount ρ x a (H, w) + n * e) := by
  intro A v d
  have hu : errors d (parallel A v x) \ near A v x (2 * a) ⊆
      large (perturb A x y) a ∪ large (lostField m A v y) a := by
    intro i hi
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    have h := (Finset.mem_filter.mp hi).2
    unfold d at h
    rw [update hm hp A v x] at h
    have hp' := (hard_change_requires h).trans (abs_sub _ _)
    by_contra hh
    obtain ⟨h₁, h₂⟩ := not_or.mp (mt Finset.mem_union.mpr hh)
    exact hn (mem_near.mpr (hp'.trans ((add_le_add (small h₁) (small h₂)).trans_eq
      (two_mul a).symm)))
  have hu' := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hu).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hu'
  have hw := near_le_window (ρ := ρ) (w := w) (truth := x) (by linarith : 2 * a ≤ 3 * a) hd
  refine (margin_excess A v x d (2 * a) hρ).trans ?_
  linarith only [hu', ht, count_perturb hg hk hy ha hc he,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ ρ * a by positivity)]

structure Bounds (m n T₀ T K b : ℕ) (ρ r a e : ℝ) : Prop where
  rows : 0 < m
  half : n ≤ 2 * m
  snr : 400 ≤ ρ
  sep : 0 < r
  noise : (↑(n - m) : ℝ) ≤ (√n / √ρ) ^ 2
  depth : T₀ ≤ T
  stable : T * (5 * (√n / √ρ)) ≤ √n
  bias : ((T : ℝ) * 5 + 1) * (√n / √ρ) ≤ r * √n / 32
  steps : 2 * (1 + Nat.clog 2 (Nat.clog 2 n)) < K
  level : 128 ≤ b
  maxLevel : b ≤ Nat.clog 2 n / 8
  weak : 3 * (b : ℝ) ≤ 2 * ρ
  positive : 0 < budget n b
  width : 0 < a
  narrow : a ≤ 0.004
  cost : 0 ≤ e
  few : e ≤ fraction b / 4
  control : MarginControl n b a e
  loss : 256 * (n - m : ℕ) ≤ n * e * a ^ 2

/-- Deterministic weighted comparison for the actual prefix candidate and
the full-data genie. All restrictions on the holdout are pathwise. -/
theorem candidate_bound (hm : m ≤ n) (h : Bounds m n T₀ T K b ρ r a e)
    (hg : TrainingGeometry H x T₀ r) (hw : sqNorm w ≤ 2 * n)
    (hweak : ((noiseSites ρ x H w (Set.Ioi 0.98)).card : ℝ) ≤ n * fraction b / 2)
    (hd : ∀ i, |gram (unitDesign H) i i - 1| ≤ a)
    (htest : ∀ z ∈ path (takeRows hm (unitDesign H))
      (takeRows hm (predict (unitDesign H) x + scaledData ρ w)) warm T K,
        Tested m (unitDesign H) (predict (unitDesign H) x + scaledData ρ w) x z) :
    let A := unitDesign H
    let v := predict A x + scaledData ρ w
    let d := candidate (takeRows hm A) (takeRows hm v) warm T K
    (∑ i, |tanh (ρ * field A v x i)| * miss (d i) (parallel A v x i)) ≤
      2 * (ρ * a * windowCount ρ x a (H, w) + n * e) := by
  intro A v d
  let q := candidate (takeRows hm A) (takeRows hm v) warm T
  let J := 1 + Nat.clog 2 (Nat.clog 2 n)
  have hstep : 2 * J < K := h.steps
  have hK : 0 < K := by omega
  have hρ : 0 < ρ := by linarith only [h.snr]
  have hη : length₂ (scaledData ρ w) ≤ 2 * (√n / √ρ) := by
    rw [scaledData, length_smul _ (by positivity), inv_mul_eq_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [length₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hw, Nat.cast_nonneg (α := ℝ) n]
  have hl (j : ℕ) (hj : j < K) :
      ((large (lostField m A v (q j)) a).card : ℝ) ≤ n * e :=
    count_lost h.width ((lostField_sq hm hg.dual_gain hd (h.narrow.trans (by norm_num))
      (htest _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))))).trans
      h.loss)
  have hq (j : ℕ) : q (j + 1) = parallel (takeRows hm A) (takeRows hm v) (q j) :=
    Function.iterate_succ_apply' _ _ _
  have he (j : ℕ) (hj : j ≤ K) : (errors (q j) x).card ≤ budget n ((advance b)^[j] 128) := by
    induction j with
    | zero =>
      exact entry hm h.rows h.half hg h.sep hη (by positivity) h.noise h.depth h.stable
        h.bias hK htest
    | succ j ih =>
      obtain ⟨hb, hu⟩ := advance_bounds h.level j
      have hf := mul_le_mul_of_nonneg_left (fraction_antitone
        (show advance b ((advance b)^[j] 128) ≤ b from min_le_right _ _)) (Nat.cast_nonneg (α := ℝ) n)
      rw [hq, Function.iterate_succ_apply' (advance b)]
      refine next hm h.rows hb (by unfold advance; omega)
        (h.positive.trans_le (budget_antitone n hu)) (hg.restricted _ hb (hu.trans h.maxLevel))
        (ih (by omega)) (by linarith only [hweak, hf]) hd h.narrow ?_
      linarith only [hl j hj, hf, mul_le_mul_of_nonneg_left h.few (Nat.cast_nonneg (α := ℝ) n)]
  have hJ : b ≤ 2 ^ J := (h.maxLevel.trans (Nat.div_le_self _ _)).trans
    ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  have hy := he (K - 1) (by omega)
  rw [advance_reaches h.level hJ (by omega : 2 * J ≤ K - 1)] at hy
  have heq : d = parallel (takeRows hm A) (takeRows hm v) (q (K - 1)) := by
    rw [← hq, Nat.sub_add_cancel hK]
  rw [heq]
  exact last hm h.rows (hg.restricted _ h.level h.maxLevel) h.positive hy hρ.le hd h.width h.cost
    h.control (hl _ (by omega))

open Validation

/-- Test a fixed soft vector, including a linear iterate, on fresh rows.
Its residual has variance `1/ρ + ‖z - x‖²/n` in full-data normalization. -/
theorem test_tail (hm : m ≤ n) (hn : 0 < n) (hρ : 1 ≤ ρ) (x : Word n) (z : Vec n)
    (u : Rows n) :
    (law n).real {v | let s := unpack (splice m (u, v))
      ¬Tested m (unitDesign s.1) (predict (unitDesign s.1) x + scaledData ρ s.2) x z} ≤
        exp (-(1 / 8) * (n - m : ℕ)) := by
  have hp : 0 < ρ := by linarith
  let d : Vec (n + 1) := Fin.cons (√ρ)⁻¹ fun j => (√n)⁻¹ * (signVal (x j) - z j)
  let V := ρ⁻¹ + sqNorm (z - symbols x) / n
  have hV : 0 < V := add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg (sqNorm_nonneg _) (by positivity))
  have hd : sqNorm d = V := by
    rw [sqNorm, Fin.sum_univ_succ]
    simp only [d, Fin.cons_zero, Fin.cons_succ, inv_pow, Real.sq_sqrt hp.le,
      inv_mul_eq_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.sum_div]
    unfold V sqNorm
    congr 2
    exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
  let Z := fun v : Rows n => fun i => projection d (v (Validation.offset hm i)) / √V
  let F := {w : Vec (n - m) | (n - m : ℕ) * (1 + 1 : ℝ) ≤ sqNorm w}
  have hf : MeasurableSet F := measurableSet_le measurable_const (measurable_sqNorm _)
  have hz : MeasurePreserving Z (law n) (normalVec (n - m)) :=
    Validation.standardized_projection_law hm d hd hV
  refine (measureReal_mono (s₂ := Z ⁻¹' F) ?_).trans
    ((hz.measureReal_preimage hf.nullMeasurableSet).trans_le ?_)
  · intro v hv
    by_contra h
    have hv' : sqNorm (Z v) < (n - m : ℕ) * (1 + 1 : ℝ) := lt_of_not_ge h
    apply hv
    intro he
    have hV' : V ≤ 5 := by
      have h₁ := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr he
      linarith only [show V = _ from rfl, h₁, inv_le_one_of_one_le₀ hρ]
    let s := unpack (splice m (u, v))
    let A := unitDesign s.1
    let r := predict A x + scaledData ρ s.2 - applyA A z
    have hr (i : Fin (n - m)) : r (Validation.offset hm i) =
        projection d (v (Validation.offset hm i)) := by
      let j := Validation.offset hm i
      have hj : ¬j.val < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
      change r j = projection d (v j)
      simp only [r, A, s, predict, applyA, unitDesign, scaledData, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, unpack, splice, hj, ↓reduceIte, projection, d,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    change sqNorm (omitted m r) ≤ _
    have heq : sqNorm (omitted m r) = V * sqNorm (Z v) := by
      rw [omitted_sq, Validation.sum_tail hm, sqNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr, show Z v i = _ from rfl, div_pow, Real.sq_sqrt hV.le, mul_div_cancel₀ _ hV.ne']
    rw [heq]
    exact (mul_le_mul hV' hv'.le (sqNorm_nonneg _) (by norm_num)).trans_eq (by ring)
  · simpa only [one_pow] using sqNorm_upper (n - m) (d := 1) zero_le_one le_rfl

def Fitted (hm : m ≤ n) (ρ : ℝ) (D : Detector n) (T K : ℕ) : Prop :=
  ∀ z : Observation n, ∃ warm : Word n, ∀ z' : Observation n,
    (∀ i : Fin m, z'.1 (Fin.castLE hm i) = z.1 (Fin.castLE hm i) ∧
      z'.2 (Fin.castLE hm i) = z.2 (Fin.castLE hm i)) →
    D z' = candidate (takeRows hm (unitDesign z.1)) (takeRows hm (scaledData ρ z.2)) warm T K

private theorem transfer (hm : m ≤ n) (hn : 0 < n) (hρ : 1 ≤ ρ) {D : Detector n}
    (hf : Fitted hm ρ D T K) (x : Word n) {U : Set (Channel n × Vec n)} (hu : MeasurableSet U)
    (G : Set (Channel n × Vec n))
    (h : ∀ H w, (H, w) ∈ U → (H, w) ∉ G → ∀ warm,
      let A := unitDesign H
      let v := predict A x + scaledData ρ w
      D (H, observe ρ H x w) = candidate (takeRows hm A) (takeRows hm v) warm T K →
      (∀ z ∈ path (takeRows hm A) (takeRows hm v) warm T K, Tested m A v x z) → False) :
    let μ := (channelLaw n).prod (normalVec n)
    μ.real U ≤ μ.real G + (T + K : ℕ) * exp (-(1 / 8) * (n - m : ℕ)) := by
  intro μ
  let S := toMeasurable μ G
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  refine (measureReal_mono (s₂ := S ∪ (U \ S)) (fun s h => or_iff_not_imp_left.mpr
    fun hh => ⟨h, hh⟩)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [measureReal_def, measureReal_def, show S = _ from rfl, measure_toMeasurable]
  refine Validation.by_splice (m := m) (hu.diff hs) fun u => ?_
  let z := data ρ x u
  obtain ⟨warm, hw⟩ := hf z
  let Y := path (takeRows hm (unitDesign z.1)) (takeRows hm (scaledData ρ z.2)) warm T K
  let E := fun y : Vec n => {v | let s := unpack (splice m (u, v))
      ¬Tested m (unitDesign s.1) (predict (unitDesign s.1) x + scaledData ρ s.2) x y}
  refine (measureReal_mono (s₂ := ⋃ y ∈ Y, E y) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Y E).trans
      ((Finset.sum_le_sum (fun y _ => test_tail hm hn hρ x y u)).trans ?_))
  · intro v hv
    by_contra he
    let s := unpack (splice m (u, v))
    let z' := data ρ x (splice m (u, v))
    have heq (i : Fin m) : z'.1 (Fin.castLE hm i) = z.1 (Fin.castLE hm i) ∧
        z'.2 (Fin.castLE hm i) = z.2 (Fin.castLE hm i) := by
      simp [z', z, data, unpack, observe, signal, splice, i.isLt]
    have hA : takeRows hm (unitDesign s.1) = takeRows hm (unitDesign z.1) := by
      funext i
      change (√n / √m) • ((√n)⁻¹ • z'.1 (Fin.castLE hm i)) = _
      rw [(heq i).1]
      rfl
    have hV : takeRows hm (predict (unitDesign s.1) x + scaledData ρ s.2) =
        takeRows hm (scaledData ρ z.2) := by
      rw [← scaled_observe (by linarith : 0 < ρ)]
      funext i
      change (√n / √m) • ((√ρ)⁻¹ • z'.2 (Fin.castLE hm i)) = _
      rw [(heq i).2]
      rfl
    refine h s.1 s.2 hv.1 (fun e => hv.2 (subset_toMeasurable μ G e)) warm ?_ ?_
    · rw [hA, hV]
      exact hw z' heq
    · rw [hA, hV]
      exact fun y hy => not_not.mp fun hy' => he (Set.mem_iUnion₂.mpr ⟨y, hy, hy'⟩)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (path_card _ _ _ _ _)) (by positivity)

private theorem measurable_window (ρ a : ℝ) (x : Word n) : Measurable (windowCount ρ x a) := by
  let U := fun i : Fin n => {s : Channel n × Vec n |
    noiseTest ρ s.2 (column i (flipColumns x s.1)) ∈ Set.Icc (1 - 4 * a) (1 + 4 * a)}
  have hm (i) : MeasurableSet (U i) :=
    measurableSet_Icc.preimage (by unfold noiseTest projection column flipColumns; fun_prop)
  have he : windowCount ρ x a = fun s => ∑ i, (U i).indicator (fun _ => (1 : ℝ)) s := by
    funext s
    simp [windowCount, noiseSites, U, Set.indicator, ← Finset.sum_boole]
  rw [he]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hm i)

theorem margins (hm : m ≤ n) (h : Bounds m n T₀ T K b ρ r a e)
    {D : Detector n} (hD : Measurable D) (hf : Fitted hm ρ D T K)
    (hg : ∀ x : Word n, (channelLaw n).real {H | ¬TrainingGeometry H x T₀ r} ≤ (n : ℝ)⁻¹) :
    B ρ D - g n ρ ≤ (n : ℝ)⁻¹ + exp (-(1 / 8) * n) +
      (T + K : ℕ) * exp (-(1 / 8) * (n - m : ℕ)) +
      2 * ((exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2))) +
        n * (2 * exp (-(a ^ 2 / 8) * n)) +
        (ρ * a * (2 * exp (-(0.01 ^ 2 / 8) * n) + 16 * a * √ρ * exp (-0.47 * ρ)) + e)) := by
  have hn := h.rows.trans_le hm
  have hρ : 0 < ρ := by linarith only [h.snr]
  have ha := h.width
  have he := h.cost
  let μ := (channelLaw n).prod (normalVec n)
  let Z := exp (-(0.01 ^ 2 / 8) * n) + exp (-(n * fraction b / 2)) +
    n * (2 * exp (-(a ^ 2 / 8) * n))
  let C := fun (x : Word n) s => 2 * (ρ * a * windowCount ρ x a s + n * e)
  refine (B_sub_g_le_of_envelope hn hρ.le hD C
    (r := (n : ℝ)⁻¹ + exp (-(1 / 8) * n) + Z + (T + K : ℕ) * exp (-(1 / 8) * (n - m : ℕ)))
    (c := 2 * (ρ * a * (2 * exp (-(0.01 ^ 2 / 8) * n) + 16 * a * √ρ * exp (-0.47 * ρ)) + e))
    ?_).trans ?_
  · intro x
    obtain ⟨hi, hmean⟩ := window_mean hn hρ ha.le (h.narrow.trans (by norm_num)) x
    have hi' := (hi.const_mul (ρ * a)).add (integrable_const ((n : ℝ) * e))
    refine ⟨hi'.const_mul _, fun s => by unfold C windowCount; positivity, ?_, ?_⟩
    · unfold C
      rw [integral_const_mul, integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      linarith only [mul_le_mul_of_nonneg_left hmean (show 0 ≤ ρ * a by positivity)]
    let G := {H | ¬TrainingGeometry H x T₀ r} ×ˢ (Set.univ : Set (Vec n))
    let N := (Set.univ : Set (Channel n)) ×ˢ {w : Vec n | n * (1 + 1 : ℝ) ≤ sqNorm w}
    let W := {s : Channel n × Vec n |
      n * fraction b / 2 < ((noiseSites ρ x s.1 s.2 (Set.Ioi 0.98)).card : ℝ)}
    let L := {H : Channel n | ¬∀ i, |gram (unitDesign H) i i - 1| ≤ a} ×ˢ
      (Set.univ : Set (Vec n))
    have hm' : MeasurableSet {s | C x s < sampleExcess ρ D x s} :=
      measurableSet_lt (measurable_const.mul ((measurable_const.mul
        (measurable_window ρ a x)).add measurable_const))
        (Finset.measurable_sum _ fun i _ =>
          ((isLoss_excess ρ hD i).1 x).comp (by unfold observe signal; fun_prop))
    refine (transfer hm hn (by linarith only [h.snr] : 1 ≤ ρ) hf x hm'
      ((G ∪ N) ∪ (W ∪ L)) ?_).trans (add_le_add ?_ le_rfl)
    · intro H w hbad hok warm A v hd ht
      have hg' : TrainingGeometry H x T₀ r :=
        not_not.mp fun e => hok (.inl (.inl ⟨e, Set.mem_univ _⟩))
      have hw : sqNorm w ≤ 2 * n := by
        have hu : sqNorm w < n * (1 + 1 : ℝ) :=
          lt_of_not_ge fun e => hok (.inl (.inr ⟨Set.mem_univ _, e⟩))
        linarith only [hu]
      have hstep := candidate_bound hm h hg' hw (le_of_not_gt fun e => hok (.inr (.inl e)))
        (not_not.mp fun e => hok (.inr (.inr ⟨e, Set.mem_univ _⟩))) ht
      change C x (H, w) < sampleExcess ρ D x (H, w) at hbad
      apply hbad.not_ge
      simp only [sampleExcess, excessLoss, confidence_eq_tanh, field_normalized hρ,
        genie_eq_parallel, parallel_normalized hρ, hd, scaled_observe hρ]
      exact hstep
    · have hG : μ.real G ≤ (n : ℝ)⁻¹ := by
        rw [show μ = _ from rfl, show G = _ from rfl, measureReal_prod_prod, probReal_univ, mul_one]
        exact hg x
      have hN : μ.real N ≤ exp (-(1 / 8) * n) := by
        rw [show μ = _ from rfl, show N = _ from rfl, measureReal_prod_prod, probReal_univ, one_mul]
        simpa only [one_pow] using sqNorm_upper n (d := 1) zero_le_one le_rfl
      have hL : μ.real L ≤ n * (2 * exp (-(a ^ 2 / 8) * n)) := by
        rw [show μ = _ from rfl, show L = _ from rfl, measureReal_prod_prod, probReal_univ, mul_one]
        exact diagonal_tail hn ha.le (by linarith only [h.narrow])
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add hG hN))
        ((measureReal_union_le _ _).trans (add_le_add (weakSites_levels hn h.snr h.weak x) hL)))
  · have hZ : 0 ≤ Z := by unfold Z; positivity
    unfold Z at *
    linarith only [hZ]

private theorem sizes {L : ℝ} (hn : 1 < n) (hl : 10 ^ 16 ≤ L)
    (hn₁ : exp (0.68 * L) ≤ n) (hn₂ : (n : ℝ) ≤ exp (0.70 * L))
    (hρ : 10 ^ 16 ≤ ρ) (hu : ρ ≤ L / 8) :
    let m := n - ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊
    0 < m ∧ n ≤ 2 * m ∧ 100000000 * L ≤ (↑(n - m) : ℝ) ∧
      (↑(n - m) : ℝ) ≤ (√n / √ρ) ^ 2 ∧
      256 * (n - m : ℕ) ≤ n * exp (-0.7 * ρ) * exp (-0.04 * ρ) ^ 2 := by
  intro m
  let k := ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  have hp : 0 < ρ := by linarith
  have hk : k ≤ n :=
    Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le (by exact_mod_cast hn.le) (by norm_num))
  have hk' : n - m = k := by unfold m; omega
  have hlo : 100000000 * L ≤ (k : ℝ) := by
    refine (margin_slack hl).trans (le_trans ?_ (Nat.le_ceil _))
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    linarith only [hl, (Real.le_log_iff_exp_le (by positivity)).mpr hn₁]
  have hhi : (k : ℝ) ≤ 2 * exp (0.47 * L) := by
    have h : (n : ℝ) ^ (2 / 3 : ℝ) ≤ exp (0.47 * L) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
      linarith only [hl, (Real.log_le_iff_le_exp (by positivity)).mpr hn₂]
    linarith only [h, Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ)),
      Real.one_le_exp (by linarith only [hl] : 0 ≤ 0.47 * L)]
  have hcost : 256 * (k : ℝ) ≤ n * exp (-0.78 * ρ) := by
    have h : 512 ≤ exp (0.001 * L) := by linarith only [hl, margin_slack hl]
    calc
      _ ≤ 512 * exp (0.47 * L) := by linarith only [hhi]
      _ ≤ exp (0.001 * L) * exp (0.47 * L) := by gcongr
      _ ≤ exp (0.68 * L) * exp (-0.78 * ρ) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hu, hl]
      _ ≤ _ := by gcongr
  have hk₂ : 2 * k ≤ n := by
    have h := hcost.trans (mul_le_of_le_one_right (Nat.cast_nonneg n)
      (Real.exp_le_one_iff.mpr (by linarith only [hp])))
    exact_mod_cast (by linarith only [h, Nat.cast_nonneg (α := ℝ) k] : 2 * (k : ℝ) ≤ n)
  rw [hk']
  refine ⟨by omega, by omega, hlo, ?_, ?_⟩
  · have hc : ρ * exp (-0.78 * ρ) ≤ 256 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith only [hp, Real.add_one_le_exp (0.78 * ρ)]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hcost hp.le,
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]
  · rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add,
      show -0.7 * ρ + (-0.04 * ρ + -0.04 * ρ) = -0.78 * ρ by ring]
    exact hcost

private theorem depth (hm : m ≤ n) (hp : 0 < m) (hm' : n ≤ 2 * m)
    (hρ : 0 < ρ) (hr : 0 < r) (hJ : T₀ ≤ J)
    (hq : max (T₀ : ℝ) (max 11 (352 / r)) ≤ (ρ / 2) ^ (1 / 4 : ℝ)) :
    let T := min J ⌈(ρ * m / n) ^ (1 / 4 : ℝ)⌉₊
    T₀ ≤ T ∧ T * (5 * (√n / √ρ)) ≤ √n ∧ ((T : ℝ) * 5 + 1) * (√n / √ρ) ≤ r * √n / 32 := by
  intro T
  have hn := hp.trans_le hm
  have hs : ρ / 2 ≤ ρ * m / n := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hm' : (n : ℝ) ≤ 2 * m) hρ.le]
  have hs' : ρ * m / n ≤ ρ := (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hρ.le)
  let q := ρ ^ (1 / 4 : ℝ)
  have hq₁ := hq.trans (Real.rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hq₂ : (ρ * m / n) ^ (1 / 4 : ℝ) ≤ q :=
    Real.rpow_le_rpow (by positivity) hs' (by norm_num)
  obtain ⟨ht, hu⟩ := max_le_iff.mp hq₁
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hu.trans hq₂)
  have hT : (T : ℝ) * 5 + 1 ≤ 11 * q := by
    have h : (T : ℝ) ≤ ⌈(ρ * m / n) ^ (1 / 4 : ℝ)⌉₊ := Nat.cast_le.mpr (min_le_right _ _)
    linarith only [h, h₁, hq₂, Nat.ceil_lt_add_one (by positivity :
      0 ≤ (ρ * m / n) ^ (1 / 4 : ℝ))]
  have h2 : √ρ = q ^ 2 := by
    rw [Real.sqrt_eq_rpow, show q = _ from rfl, ← Real.rpow_mul_natCast hρ.le]
    norm_num
  have hpos : 0 < q := by linarith
  refine ⟨le_min hJ (Nat.cast_le.mp (ht.trans (Nat.le_ceil _))), ?_, ?_⟩
  · have h : (T : ℝ) * 5 ≤ √ρ := by
      rw [h2, sq]
      linarith only [hT, mul_le_mul_of_nonneg_right h₁ hpos.le]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ √n / √ρ)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  · have h : (T : ℝ) * 5 + 1 ≤ r * √ρ / 32 := by
      rw [h2]
      linarith only [hT, mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp h₂) hpos.le]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ √n / √ρ)).trans_eq ?_
    field_simp

private theorem few {b : ℕ} (hρ : 10 ^ 16 ≤ ρ) (hb : 3 * (b : ℝ) ≤ 2 * ρ) :
    exp (-0.7 * ρ) ≤ fraction b / 4 := by
  rw [le_div_iff₀ (by norm_num), fraction, le_div_iff₀ (by positivity),
    ← Real.log_le_log_iff (by positivity) zero_lt_one, Real.log_one, Real.log_mul
      (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_exp, Real.log_pow]
  linarith only [hb, hρ, Nat.cast_nonneg (α := ℝ) b, Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < 4), mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) b)]

private theorem extra {L : ℝ} (hl : 10 ^ 16 ≤ L) (hu : ρ ≤ L / 8)
    (hn₁ : exp (0.68 * L) ≤ n) (hn₂ : (n : ℝ) ≤ exp (0.70 * L))
    (hlo : 100000000 * L ≤ (↑(n - m) : ℝ)) (hTK : T + K ≤ 100 * n) :
    (n : ℝ)⁻¹ + exp (-(1 / 8) * n) + (T + K : ℕ) * exp (-(1 / 8) * (n - m : ℕ)) ≤
      102 * exp (-0.53 * ρ) := by
  have h₁ : (n : ℝ)⁻¹ ≤ exp (-0.53 * ρ) := by
    refine (inv_anti₀ (Real.exp_pos _) hn₁).trans ?_
    rw [← Real.exp_neg, Real.exp_le_exp]
    linarith only [hl, hu]
  have h₂ : exp (-(1 / 8) * n) ≤ exp (-0.53 * ρ) :=
    Real.exp_le_exp.mpr (by linarith only [hl, hu, hlo,
      show (↑(n - m) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n m])
  have h₃ : (T + K : ℕ) * exp (-(1 / 8) * (n - m : ℕ)) ≤ 100 * exp (-0.53 * ρ) := by
    have hc : (↑(T + K) : ℝ) ≤ 100 * exp (0.70 * L) :=
      (by exact_mod_cast hTK : (↑(T + K) : ℝ) ≤ 100 * n).trans
        (mul_le_mul_of_nonneg_left hn₂ (by norm_num))
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, mul_le_mul_iff_right₀ (by norm_num), Real.exp_le_exp]
    linarith only [hl, hu, hlo]
  linarith only [h₁, h₂, h₃]

end Prefix

/-- Above a fixed positive SNR and through the last SNR using validation,
the corrected training word alone attains the full-data genie benchmark.
The only distributional input concerns the square channel. -/
theorem training_margins (hgeom : TrainingGeometryTail) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, c ≤ ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      ∀ D : Detector n, Measurable D → Trained ρ D → B ρ D - g n ρ ≤ ε * g n ρ := by
  obtain ⟨T₀, r, hr, hg⟩ := hgeom
  have hq : Tendsto (fun ρ : ℝ => (ρ / 2) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  obtain ⟨c, hc⟩ := eventually_atTop.mp (hq.eventually
    (eventually_ge_atTop (max (T₀ : ℝ) (max 11 (352 / r)))))
  let C := 0.1 * ((√(2 * π))⁻¹ * exp (-1))
  refine ⟨max (10 ^ 16) (max c (50 * (150 / (ε * C)))), lt_max_of_lt_left (by norm_num), ?_⟩
  filter_upwards [hg, eventually_gt_atTop 1, (clog_limit.comp clog_limit).eventually
    (eventually_ge_atTop T₀), (tendsto_natCast_atTop_atTop.comp clog_limit).eventually
      (eventually_ge_atTop ((10 : ℝ) ^ 16))] with n hg hn ht hl
  intro ρ hρ hu D hD htrain
  obtain ⟨hρ, hc', he⟩ := (show 10 ^ 16 ≤ ρ ∧ c ≤ ρ ∧ 50 * (150 / (ε * C)) ≤ ρ by
    simpa only [max_le_iff] using hρ)
  let L := (Nat.clog 2 n : ℝ)
  let J := 1 + Nat.clog 2 (Nat.clog 2 n)
  let m := n - ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let T := min J ⌈(ρ * m / n) ^ (1 / 4 : ℝ)⌉₊
  let K := 4 * J + 80
  have hm : m ≤ n := Nat.sub_le _ _
  have hp : 0 < ρ := by linarith only [hρ]
  change 10 ^ 16 ≤ L at hl
  change T₀ ≤ Nat.clog 2 (Nat.clog 2 n) at ht
  obtain ⟨hn₁, hn₂⟩ := margin_size hn hl
  obtain ⟨hrows, hhalf, hlo, hnoise, hloss⟩ := Prefix.sizes hn hl hn₁ hn₂ hρ hu
  obtain ⟨hdepth, hstable, hbias⟩ := Prefix.depth hm hrows hhalf hp hr
    (show T₀ ≤ J from ht.trans (Nat.le_add_left _ _)) (hc ρ hc')
  have hu' : ρ ≤ 6 * L := by linarith only [hu, hl]
  obtain ⟨b, hb, _, hweak, hmass, hcut⟩ := margin_level hl hρ hu' hn₁ hn₂
  have hmax : b ≤ Nat.clog 2 n / 8 := by
    have hh : 8 * b ≤ Nat.clog 2 n := by
      exact_mod_cast (by linarith only [hweak, hu, hl] : 8 * (b : ℝ) ≤ Nat.clog 2 n)
    omega
  have hk : 0 < budget n b := Nat.le_floor (by push_cast; linarith only [hl, hmass])
  have ha : exp (-0.04 * ρ) ≤ 0.004 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [Real.add_one_le_exp (0.04 * ρ), hρ]
  have h : Prefix.Bounds m n T₀ T K b ρ r (exp (-0.04 * ρ)) (exp (-0.7 * ρ)) :=
    ⟨hrows, hhalf, by linarith only [hρ], hr, hnoise, hdepth, hstable, hbias,
      by unfold K J; omega, hb, hmax, hweak, hk, Real.exp_pos _, ha, (Real.exp_pos _).le,
      Prefix.few hρ hweak, hcut, hloss⟩
  have hf : Prefix.Fitted hm ρ D T K := by
    intro z
    obtain ⟨warm, hw⟩ := htrain z
    refine ⟨warm, fun z' hz => ?_⟩
    rw [hw z' hz, Prefix.take_design hm (by omega) z.1, Prefix.take_data hm hp z.2]
  have hTK : T + K ≤ 100 * n := by
    have aux (i : ℕ) : Nat.clog 2 i ≤ i := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
    have := (aux (Nat.clog 2 n)).trans (aux n)
    unfold T K J
    omega
  refine (Prefix.margins hm h hD hf hg).trans (le_trans ?_
    (margin_relative (by omega) hp hε he))
  linarith only [Prefix.extra hl hu hn₁ hn₂ hlo hTK, margin_error hl hρ hu' hn₁ hn₂ hmass,
    Real.exp_pos (-0.53 * ρ)]

end BitFirst

end MimoAllSNR
