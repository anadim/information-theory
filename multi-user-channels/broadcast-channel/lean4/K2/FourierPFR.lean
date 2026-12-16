module

public import K2.FourierLinks
public import K2.FourierBudget
public import K2.FourierField
public import K2.BlockPencils2
public import Mathlib.Combinatorics.Additive.Energy
import K2.BinaryPFR

@[expose] public section

/-! Broadcast core, section 4. The coset bound is applied to a pruned subset,
never to the set of popular sums. -/

noncomputable section

open Finset Module
open scoped Pointwise K2.Catalogue

namespace K2.FourierPFR

section Extraction

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

omit [Module F G] in
theorem energy_eq_addEnergy (A : Finset G) : energy A = (A.addEnergy A : ℝ) := by
  simp only [energy, addEnergy_eq_sum_sq, Nat.cast_sum, Nat.cast_pow]
  refine sum_congr rfl fun s _ => ?_
  rw [reps, ← sum_product', sum_boole]

omit [Fintype G] in
theorem large_coset (R : Finset G) {N K : ℝ} (hR : R.Nonempty)
    (hb : (R.card : ℝ) ≤ N) (hd : ((R+R).card : ℝ) ≤ K * R.card) :
    ∃ P ⊆ R, Patch N P ∧ (R.card : ℝ) ≤ 2 * K ^ 12 * P.card := by
  classical
  have hd' : (((R : Set G) + (R : Set G)).ncard : ℝ) ≤ K * (R : Set G).ncard := by
    rwa [← Finset.coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset]
  obtain ⟨H,c,hc,_,hC,hH,hcover⟩ :=
    K2.binaryPFR (Finset.coe_nonempty.mpr hR) R.finite_toSet hd'
  let C := hc.toFinset
  let piece := fun a : G => R.filter fun x => x - a ∈ H
  have hsub : R ⊆ C.biUnion piece := by
    intro x hx
    obtain ⟨a,ha,w,hw,rfl⟩ := Set.mem_add.mp (hcover hx)
    refine mem_biUnion.mpr ⟨a, hc.mem_toFinset.mpr ha, mem_filter.mpr ⟨hx, ?_⟩⟩
    simpa using hw
  have hn : C.Nonempty := by
    obtain ⟨x,hx⟩ := hR
    obtain ⟨a,ha,_⟩ := mem_biUnion.mp (hsub hx)
    exact ⟨a,ha⟩
  obtain ⟨a,_,ha⟩ := C.exists_max_image (fun a => (piece a).card) hn
  refine ⟨piece a, filter_subset _ _, ⟨a,H,?_,fun x hx => (mem_filter.mp hx).2⟩, ?_⟩
  · rw [Set.ncard_coe_finset] at hH
    exact le_trans (by exact_mod_cast hH : (Nat.card H : ℝ) ≤ R.card) hb
  · have bound : R.card ≤ C.card * (piece a).card := by
      calc
        _ ≤ (C.biUnion piece).card := card_le_card hsub
        _ ≤ ∑ x ∈ C, (piece x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ C, (piece a).card := sum_le_sum ha
        _ = _ := by simp
    rw [Set.ncard_eq_toFinset_card _ hc] at hC
    exact le_trans (by exact_mod_cast bound : (R.card : ℝ) ≤ C.card * (piece a).card)
      (mul_le_mul_of_nonneg_right hC (by positivity))

theorem energy_patch (A : Finset G) {v N : ℝ} (hv : 0 < v) (hN : 0 < N)
    (hA : (A.card : ℝ) ≤ N) (he : 2 * v * N ^ 3 ≤ energy A) :
    ∃ P ⊆ A, Patch N P ∧ N * v^121 / 2^219 ≤ P.card := by
  obtain ⟨R,hRA,hlo,hd⟩ := bsg A hv hN hA he
  have hR : R.Nonempty := card_pos.mp (by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < v * N / 4) hlo)
  obtain ⟨P,hPR,hP,hc⟩ := large_coset R hR
    (le_trans (by exact_mod_cast card_le_card hRA) hA) hd
  refine ⟨P,hPR.trans hRA,hP,?_⟩
  calc
    _ = (v*N/4) / (2 * (2^18 / v^10)^12) := by field_simp; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (P.card : ℝ)]; exact hlo.trans hc)

/-- Before rounding to a dyadic cutoff, the two losses are exactly
`2^219` from BSG and the coset cover, and `2^121` from `v = δ^4/2`. -/
theorem extract_patch_sharp (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N δ : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2) (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : δ * N ^ 2 ≤ |rect B A D|) :
    ∃ P ⊆ A, Patch N P ∧ N * δ^484 / 2^340 ≤ P.card := by
  have he := fourth_moment_energy B hB A D hN hG hD hδ.le hc
  obtain ⟨P,hPA,hP,hs⟩ := energy_patch A (by positivity : 0 < δ^4/2) hN hA
    (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  rw [div_pow, ← pow_mul, ← mul_div_assoc, div_div, ← pow_add] at hs
  exact ⟨P,hPA,hP,hs⟩

theorem extract_patch_real (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N z : ℝ} (hz : 1 ≤ z) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2) (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ P ⊆ A, Patch N P ∧ N / 2 ^ (1024*z) ≤ P.card := by
  obtain ⟨P,hPA,hP,hs⟩ := extract_patch_sharp B hB A D (by positivity : 0 < 1/(2:ℝ)^z)
    hN hG hA hD (by rwa [one_div, inv_mul_eq_div])
  refine ⟨P,hPA,hP,?_⟩
  calc
    _ ≤ N / (2:ℝ) ^ (z*484+340) :=
      div_le_div_of_nonneg_left hN.le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    _ = N * (1 / (2:ℝ)^z)^484 / 2^340 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_ofNat, Real.rpow_ofNat, div_pow, one_pow, ← div_div, ← mul_div_assoc, mul_one]
    _ ≤ _ := hs

theorem extract_patch (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N : ℝ} {z : ℕ} (hz : 1 ≤ z) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2) (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ P ⊆ A, Patch N P ∧ N / 2 ^ (1024*z) ≤ P.card := by
  rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact extract_patch_real B hB A D (by exact_mod_cast hz : (1:ℝ) ≤ z)
    hN hG hA hD (by rwa [Real.rpow_natCast])

theorem chart_extract {X : Type*} (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A : Finset X) (chart : X → G) (hinj : Set.InjOn chart A) (D : Finset G)
    {N z : ℝ} (hz : 1 ≤ z) (hN : 0 < N) (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : (2:ℝ)^(-z) < |rect B (A.image chart) D / N^2|) :
    ∃ P ⊆ A, Patch N (P.image chart) ∧ N / 2 ^ (1024*z) ≤ P.card := by
  rw [abs_div, abs_of_pos (by positivity : 0 < N^2), Real.rpow_neg (by norm_num),
    lt_div_iff₀ (by positivity), inv_mul_eq_div] at hc
  obtain ⟨R,hR,hp,hs⟩ := extract_patch_real B hB (A.image chart) D hz hN hG
    (by rwa [card_image_of_injOn hinj]) hD hc.le
  let P := A.filter fun x => chart x ∈ R
  have hP : P ⊆ A := filter_subset _ _
  have he : P.image chart = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hR hy)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  refine ⟨P,hP,by rwa [he],?_⟩
  rwa [← card_image_of_injOn (hinj.mono hP), he]

omit [Fintype G] [DecidableEq G] in
theorem rect_flip (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) :
    rect B.flip D A = rect B A D := by
  unfold rect
  rw [sum_comm]
  rfl

/-- Maximizing signed excess in absolute value implements the disjoint-removal
argument without a recursive choice of remainders. -/
theorem correlated_patch (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N : ℝ} {z : ℕ} (hz : 1 ≤ z) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2) (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ P ⊆ A, Patch N P ∧ N ^ 2 / 2 ^ (2050*z) ≤ |rect B P D| := by
  let c := N / 2^(z+1)
  have hcp : 0 < c := by dsimp [c]; positivity
  let score := fun R => |rect B R D| - c * R.card
  obtain ⟨R,hR,hmax⟩ := A.powerset.exists_max_image score (powerset_nonempty _)
  have hRA := mem_powerset.mp hR
  have hRN : (R.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card hRA) hA
  have hr : N^2/2^(z+1) ≤ |rect B R D| := by
    have hh := hmax A (mem_powerset.mpr (Subset.refl A))
    have he : N^2/2^z = N^2/2^(z+1) + c * N := by
      dsimp [c]
      rw [pow_succ]
      ring
    dsimp only [score] at hh
    linarith [mul_le_mul_of_nonneg_left hA hcp.le,
      mul_nonneg hcp.le (Nat.cast_nonneg (α := ℝ) R.card)]
  obtain ⟨P,hPR,hP,hsize⟩ := extract_patch B hB R D (by omega : 1 ≤ z+1) hN hG hRN hD hr
  have hs := hmax (R \ P) (mem_powerset.mpr (sdiff_subset.trans hRA))
  dsimp only [score] at hs
  rw [card_sdiff_of_subset hPR, Nat.cast_sub (card_le_card hPR)] at hs
  have hsplit : rect B (R \ P) D + rect B P D = rect B R D := by
    unfold rect
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_sdiff hPR
  have hu : |rect B R D| ≤ |rect B (R \ P) D| + |rect B P D| :=
    hsplit ▸ abs_add_le (rect B (R \ P) D) (rect B P D)
  refine ⟨P,hPR.trans hRA,hP,?_⟩
  calc
    _ ≤ N^2 / 2^(z+1+1024*(z+1)) := by
      gcongr
      · norm_num
      · omega
    _ = c * (N / 2^(1024*(z+1))) := by dsimp [c]; rw [pow_add, div_mul_div_comm, sq]
    _ ≤ c * P.card := mul_le_mul_of_nonneg_left hsize hcp.le
    _ ≤ _ := by linarith

omit [DecidableEq G] in
theorem flip_injective (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B) :
    Function.Injective B.flip :=
  LinearMap.flip_injective_iff₁.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hB)

/-- The same rectangle, normalized by the original question budget, controls
the number of additive quadruples on each shore, even for nonsymmetric `B`. -/
theorem fourth_moment_both (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N δ : ℝ} (hN : 0 < N) (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hc : δ ≤ |rect B A D / N ^ 2|) :
    δ ^ 4 * N ^ 3 ≤ (A.addEnergy A : ℝ) ∧ δ ^ 4 * N ^ 3 ≤ (D.addEnergy D : ℝ) := by
  rw [abs_div, abs_of_pos (pow_pos hN 2), le_div_iff₀ (pow_pos hN 2)] at hc
  rw [← energy_eq_addEnergy, ← energy_eq_addEnergy]
  exact ⟨fourth_moment_energy B hB A D hN hG hD hδ hc,
    fourth_moment_energy B.flip (flip_injective B hB) D A hN hG hA hδ (by rwa [rect_flip])⟩

theorem simultaneous_at (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N : ℝ} {z : ℕ} (hz : 1 ≤ z)
    (hN : 0 < N) (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) {u : ℕ} (hu : 2050*(2050*z) ≤ u) :
    ∃ P ⊆ A, ∃ Q ⊆ D, Patch N P ∧ Patch N Q ∧ N^2 / 2^u ≤ |rect B P Q| := by
  obtain ⟨P,hPA,hP,hcP⟩ := correlated_patch B hB A D hz hN hG hA hD hc
  rw [← rect_flip] at hcP
  obtain ⟨Q,hQD,hQ,hcQ⟩ := correlated_patch B.flip (flip_injective B hB) D P (by omega : 1 ≤ 2050*z)
    hN hG hD (le_trans (by exact_mod_cast card_le_card hPA) hA) hcP
  rw [rect_flip] at hcQ
  exact ⟨P,hPA,Q,hQD,hP,hQ,(div_le_div_of_nonneg_left (sq_nonneg N) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hu)).trans hcQ⟩

theorem simultaneous_patches (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N : ℝ} {z : ℕ} (hz : 1 ≤ z)
    (hN : 0 < N) (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ P ⊆ A, ∃ Q ⊆ D, Patch N P ∧ Patch N Q ∧ N^2 / 2^(2^24*z) ≤ |rect B P Q| :=
  simultaneous_at B hB A D hz hN hG hA hD hc (by omega)

structure Subpatch (A : Finset G) (N : ℝ) (u : ℕ) where
  pts : Finset G
  base : G
  dir : Submodule F G
  sub : pts ⊆ A
  affine : InPatch N pts base dir
  large : N / 2^u ≤ pts.card

theorem subpatch_pair (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) {N : ℝ} {u : ℕ}
    (hN : 0 < N)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (h : ∃ P ⊆ A, ∃ Q ⊆ D, Patch N P ∧ Patch N Q ∧ N^2 / 2^u ≤ |rect B P Q|) :
    ∃ (P : Subpatch A N u) (Q : Subpatch D N u),
      N^2 / 2^u ≤ |rect B P.pts Q.pts| ∧ rk (restrictPair B P.dir Q.dir) ≤ 2*u := by
  obtain ⟨P,hPA,Q,hQD,⟨a,H,hP⟩,⟨b,K,hQ⟩,hc'⟩ := h
  have hPN : (P.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card hPA) hA
  have hQN : (Q.card : ℝ) ≤ N := le_trans (by exact_mod_cast card_le_card hQD) hD
  have hb := hc'.trans (rect_bound B P Q)
  refine ⟨⟨P,a,H,hPA,hP,?_⟩, ⟨Q,b,K,hQD,hQ,?_⟩, hc', pairing_rank B P Q hN hP hQ hc'⟩
  · apply le_of_mul_le_mul_right _ hN
    rw [div_mul_eq_mul_div, ← sq]
    exact hb.trans (mul_le_mul_of_nonneg_left hQN (by positivity))
  · apply le_of_mul_le_mul_right _ hN
    rw [div_mul_eq_mul_div, ← sq, mul_comm (Q.card : ℝ)]
    exact hb.trans (mul_le_mul_of_nonneg_right hPN (by positivity))

theorem extract_both (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N : ℝ} {z : ℕ} (hz : 1 ≤ z) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ (P : Subpatch A N (2^24*z)) (Q : Subpatch D N (2^24*z)),
      N^2 / 2^(2^24*z) ≤ |rect B P.pts Q.pts| ∧
      rk (restrictPair B P.dir Q.dir) ≤ 2*(2^24*z) :=
  subpatch_pair B A D hN hA hD (simultaneous_patches B hB A D hz hN hG hA hD hc)

/-- With a real exponent `z = k*m`, rounding the input up and the
output down still fits the claimed budget, since `2*2050^2 ≤ 2^24`. -/
theorem extract_both_real (B : G →ₗ[F] G →ₗ[F] F) (hB : Function.Injective B)
    (A D : Finset G) {N z : ℝ} (hz : 1 ≤ z) (hN : 0 < N)
    (hG : (Fintype.card G : ℝ) = N ^ 2)
    (hA : (A.card : ℝ) ≤ N) (hD : (D.card : ℝ) ≤ N)
    (hc : N ^ 2 / 2 ^ z ≤ |rect B A D|) :
    ∃ (P : Subpatch A N ⌊2^24*z⌋₊) (Q : Subpatch D N ⌊2^24*z⌋₊),
      N^2 / 2^⌊2^24*z⌋₊ ≤ |rect B P.pts Q.pts| ∧
      rk (restrictPair B P.dir Q.dir) ≤ 2*⌊2^24*z⌋₊ := by
  have hz' : 1 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  have hb : 2050*(2050*⌈z⌉₊) ≤ ⌊2^24*z⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ z by linarith)]
  have h : N^2 / 2^⌈z⌉₊ ≤ |rect B A D| := by
    rw [← Real.rpow_natCast (2:ℝ) ⌈z⌉₊]
    exact (div_le_div_of_nonneg_left (sq_nonneg N) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil z))).trans hc
  exact subpatch_pair B A D hN hA hD (simultaneous_at B hB A D hz' hN hG hA hD h hb)

end Extraction

section Projection

variable {G X : Type} [AddCommGroup G] [Module F G] [Fintype G]
  [AddCommGroup X] [Module F X] [Fintype X]

private theorem card_of_differences (A : Finset G) (H : Submodule F G)
    (h : ∀ x ∈ A, ∀ y ∈ A, x-y ∈ H) : A.card ≤ 2 ^ finrank F H := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  let f : ↥A → H := fun x => ⟨x.val-a,h _ x.prop a ha⟩
  have hf : Function.Injective f := fun _ _ e =>
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e))
  simpa only [Fintype.card_coe,binary_card (X := H)] using Fintype.card_le_of_injective f hf

private theorem card_over_image {Y : Type} [DecidableEq Y] (A : Finset G) (f : G → Y)
    (V : Submodule F G) (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x-y ∈ V) :
    A.card ≤ 2 ^ finrank F V * (A.image f).card := by
  refine card_le_mul_card_image A _ fun _ _ => card_of_differences _ V ?_
  intro x hx y hy
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  exact h x hx y hy (ex.trans ey.symm)

theorem dense_image [DecidableEq X] (f : G →ₗ[F] X) (hf : Function.Surjective f)
    {A : Finset G} {c : ℕ} (ha : Pencil.Dense c A) : Pencil.Dense c (A.image f) := by
  have hb := card_over_image A f (LinearMap.ker f) fun x _ y _ he =>
    LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hd
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ finrank F (LinearMap.ker f) by positivity)
  calc
    _ = Fintype.card G := by
      rw [binary_card (X := X), ← pow_add, Nat.add_comm, hd, binary_card (X := G)]
    _ ≤ A.card * 2^c := ha
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hb

variable [DecidableEq G] (π : G →ₗ[F] X) (S : X → G) (hv : ∀ x, π (S x) = 0)
  (A : Finset G) {a b : G} {H J : Submodule F G} {N : ℝ}
  (ha : InPatch N A a H) (hb : InPatch N (A.image (shear π S)) b J)

include hv ha hb

/-- The base can move only in the common projected space. Within each
fiber the shear cancels, so differences lie in both vertical spaces. -/
theorem shear_intersection_card :
    A.card ≤ 2 ^ (finrank F (H.map π ⊓ J.map π : Submodule F X) +
      finrank F ((H ⊓ LinearMap.ker π) ⊓ (J ⊓ LinearMap.ker π) : Submodule F G)) := by
  classical
  have diff (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) :
      x-y ∈ H ∧ shear π S x - shear π S y ∈ J := by
    constructor
    · simpa using H.sub_mem (ha.2 x hx) (ha.2 y hy)
    · simpa using J.sub_mem (hb.2 _ (mem_image_of_mem _ hx)) (hb.2 _ (mem_image_of_mem _ hy))
  have hp : (A.image π).card ≤ 2 ^ finrank F (H.map π ⊓ J.map π : Submodule F X) := by
    apply card_of_differences
    intro v hv' w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨h,j⟩ := diff x hx y hy
    exact ⟨⟨_,h,map_sub π x y⟩,⟨_,j,by simp [shear,hv]⟩⟩
  rw [pow_add, Nat.mul_comm]
  refine (card_over_image A π _ ?_).trans (Nat.mul_le_mul_left _ hp)
  intro x hx y hy he
  have hk : x-y ∈ LinearMap.ker π := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  obtain ⟨h,j⟩ := diff x hx y hy
  exact ⟨⟨h,hk⟩,⟨by simpa [shear,he] using j,hk⟩⟩

theorem shear_distances {u : ℕ} (hs : N / 2^u ≤ A.card) :
    Block.subspaceDist (H.map π) (J.map π) +
      Block.subspaceDist (H ⊓ LinearMap.ker π) (J ⊓ LinearMap.ker π) ≤ 2*u := by
  classical
  let p := finrank F (H.map π ⊓ J.map π : Submodule F X)
  let v := finrank F ((H ⊓ LinearMap.ker π) ⊓ (J ⊓ LinearMap.ker π) : Submodule F G)
  have hc : (A.card : ℝ) ≤ (2:ℝ)^(p+v) := by
    exact_mod_cast shear_intersection_card π S hv A ha hb
  have cap (U : Submodule F G) (h : (Nat.card U : ℝ) ≤ N) : finrank F U ≤ p+v+u := by
    rw [Nat.card_eq_fintype_card,binary_card,Nat.cast_pow,Nat.cast_ofNat] at h
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add _ (p+v)]
    exact h.trans ((div_le_iff₀ (by positivity)).mp hs |>.trans
      (mul_le_mul_of_nonneg_right hc (by positivity)))
  have dim (U : Submodule F G) : finrank F (U.map π) +
      finrank F (U ⊓ LinearMap.ker π : Submodule F G) = finrank F U := by
    rw [← LinearMap.range_domRestrict, ← Submodule.map_comap_subtype,
      Submodule.finrank_map_subtype_eq]
    exact (π.domRestrict U).finrank_range_add_finrank_ker
  have hH := (dim H).le.trans (cap H ha.1)
  have hJ := (dim J).le.trans (cap J hb.1)
  have h₁ := Block.subspaceDist_add (H.map π) (J.map π)
  have h₂ := Block.subspaceDist_add (H ⊓ LinearMap.ker π) (J ⊓ LinearMap.ker π)
  omega

end Projection

section Assembly

variable {P I E J L κ : Type} [Fintype P] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq (Word P E)]

theorem inactive_count (site : P ↪ I × Bool) :
    (active site false univ)ᶜ.card + Fintype.card P ≤ 2 * Fintype.card I := by
  let U := univ.image site
  have h : (active site false univ)ᶜ.card ≤ Uᶜ.card := by
    refine card_le_card_of_injOn (fun i => (i,false)) ?_
      (fun _ _ _ _ he => congrArg Prod.fst he)
    intro i hi
    apply mem_compl.mpr
    intro hm
    obtain ⟨p,hp,he⟩ := mem_image.mp hm
    exact mem_compl.mp hi (mem_active.mpr ⟨p,hp,he⟩)
  have he := card_add_card_compl U
  rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] at he
  have hc : U.card = Fintype.card P := by rw [show U = univ.image site from rfl,
    card_image_of_injective _ site.injective, card_univ]
  omega

omit [Fintype I] [DecidableEq I] [Fintype E] [Fintype P] in
theorem Subpatch.chart_affine {A : Finset (Word P E)} {N : ℝ} {u : ℕ} {q t : Shifts P E}
    {b : Word P E} {J : Submodule F (Word P E)}
    (R : Subpatch (A.image (chart q)) N u) (ht : InPatch N (A.image (chart t)) b J) :
    InPatch N (R.pts.image (chart (q+t))) b J := by
  rw [← chart_change_image q t A] at ht
  exact ⟨ht.1,fun x hx => ht.2 x (image_mono _ R.sub hx)⟩

omit [Fintype I] [DecidableEq I] [Fintype E] [Fintype P] in
theorem chart_subpatch {A : Finset (Word P E)} {N : ℝ} {u : ℕ} (q t : Shifts P E)
    (R : Subpatch (A.image (chart q)) N u) (ht : Patch N (A.image (chart t))) :
    Patch N (R.pts.image (chart (q+t))) := by
  obtain ⟨b,J,hb⟩ := ht
  exact ⟨b,J,R.chart_affine hb⟩

theorem ready_of_cell (site : P ↪ I × Bool) (s : P → Bool)
    {A : Finset (Word P E)} (hA : Anchored s A) {u r : ℕ} (hu : u ≤ r)
    (hm : finrank F E * (active site false univ)ᶜ.card ≤ r)
    (q t : Shifts P E) (R : Subpatch (A.image (chart q)) (volume P E) u)
    {a : Word P E} {V : Submodule F (Word P E)}
    (hc : InPatch (volume P E) (A.image (chart t)) a V) :
    (coarse site s (V.map upper)).Ready r := by
  have hs : volume P E / 2^u ≤ (A.image (chart t)).card := by
    have h := R.large.trans (Nat.cast_le.mpr (card_le_card R.sub))
    rwa [card_image_of_injective _ (chart_involutive q).injective,
      ← card_image_of_injective _ (chart_involutive t).injective] at h
  exact coarse_ready site s V hm
    ((chart_anchors hA t (Subset.refl _) hc hs).trans (Nat.add_le_add_left hu _))

namespace Catalogue

variable (C : Catalogue L J E)

section Projected

open scoped Classical

variable (label : P → L) (τ α : P → J) (s : P → Bool) (l : P → E ≃ₗ[F] E)

def upperProj (H : Submodule F (Word P E)) : H →ₗ[F] H.map upper :=
  upper.restrict fun x hx => ⟨x,hx,rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype P] [Fintype E] [DecidableEq (Word P E)] in
theorem upperProj_surjective (H : Submodule F (Word P E)) : Function.Surjective (upperProj H) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

def projectedForm (X Y : Submodule F (Upper P E)) (y : Y) : Pencil.Form X :=
  let j := incl (changed τ α)
  Pencil.pencil (Pencil.scaled C.D (kinds label τ α s) (l ∘ j))
    (Pencil.scaled C.D (kinds label τ α (opp s)) (l ∘ j))
    (Pencil.ports j ((slots s).domRestrict X)) (Pencil.ports j ((slots (opp s)).domRestrict X))
    (Pencil.ports j ((slots (opp s)).domRestrict Y)) (Pencil.ports j ((slots s).domRestrict Y)) y

omit [Fintype I] [DecidableEq I] [DecidableEq (Word P E)] in
theorem projected_rank_eq (H K : Submodule F (Word P E)) (k : K) :
    rk (C.projectedForm label τ α s l (H.map upper) (K.map upper) (upperProj K k)) =
      rk (C.form label τ α s l H K k) := by
  let B := C.projectedForm label τ α s l (H.map upper) (K.map upper) (upperProj K k)
  have he : C.form label τ α s l H K k = Pencil.pull B (upperProj H) := by
    ext x z
    rfl
  rw [he]
  have h := Pencil.rk_pull_loss B (upperProj H) (r := 0) (by
    rw [Pencil.rk, LinearMap.range_eq_top.mpr (upperProj_surjective H), finrank_top, add_zero])
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact le_antisymm h (Pencil.rk_pull B _)

omit [Fintype I] [DecidableEq I] in
/-- Equation (6) on the projected U-spaces themselves, not just a pullback
to the full affine directions. Projection loses neither rank nor density. -/
theorem equation_six_projected (A : Finset (Word P E)) {a b : Word P E}
    {H J' K : Submodule F (Word P E)} {N : ℝ} {u : ℕ} (hu : 1 ≤ u) (hN : 0 < N)
    (hA : InPatch N A a H)
    (hJ : InPatch N (A.image (chart (C.pattern label τ + C.pattern label α))) b J')
    (hsize : N / 2^u ≤ A.card) (hr : rk (restrictPair (phase C.d l) H K) ≤ 2*u) :
    ∃ T : Finset (K.map upper), Pencil.Dense (6*u) T ∧
      ∀ y ∈ T, rk (C.projectedForm label τ α s l (H.map upper) (K.map upper) y) ≤ 4*u := by
  obtain ⟨T,ht,hgood⟩ := C.equation_six label τ α s l A hu hN hA hJ hsize hr
  refine ⟨T.image (upperProj K),dense_image _ (upperProj_surjective K) ht,fun y hy => ?_⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  rw [C.projected_rank_eq]
  exact hgood k hk

omit [Fintype I] [DecidableEq I] [DecidableEq (Word P E)] in
theorem phase_rank_swap {H K : Submodule F (Word P E)} {r : ℕ}
    (hr : rk (restrictPair (phase C.d l) H K) ≤ r) :
    rk (restrictPair (phase C.d l) K H) ≤ r := by
  rw [← phase_symm C.d l]
  change rk (restrictPair (phase C.d l) H K).flip ≤ _
  rwa [rank_flip]

/-- Each containing fine chart uses the same projected directions. -/
structure Comparisons (C : Catalogue L J E) (label : P → L) (τ : P → J)
    (s : P → Bool) (l : P → E ≃ₗ[F] E) (A : Finset (Word P E))
    (H K : Submodule F (Word P E)) (u : ℕ) : Prop where
  anchors : finrank F E * Fintype.card P ≤ rk ((slots s).domRestrict (H.map upper)) + u
  polar : ∀ α, Patch (volume P E) (A.image (chart (C.pattern label α))) →
    ∃ T : Finset (K.map upper), Pencil.Dense (6*u) T ∧
      ∀ y ∈ T, rk (C.projectedForm label τ α s l (H.map upper) (K.map upper) y) ≤ 4*u

omit [Fintype I] [DecidableEq I] in
theorem comparisons {A : Finset (Word P E)} (hA : Anchored s A) {u : ℕ} (hu : 1 ≤ u)
    (R : Subpatch (A.image (chart (C.pattern label τ))) (volume P E) u)
    {K : Submodule F (Word P E)} (hr : rk (restrictPair (phase C.d l) R.dir K) ≤ 2*u) :
    C.Comparisons label τ s l A R.dir K u := by
  refine ⟨?_,fun β hβ => ?_⟩
  · rw [map_rank]
    exact chart_anchors hA _ R.sub R.affine R.large
  · obtain ⟨b,V,hV⟩ := chart_subpatch _ _ R hβ
    exact C.equation_six_projected label τ β s l R.pts hu volume_pos R.affine hV R.large hr

omit [Fintype I] [DecidableEq I] in
/-- One correlated pair works in both directions and for every subsequent
choice of comparison charts. Here `z = k*m` may be a real exponent. -/
theorem extract_pencils [DecidableEq P] {A B : Finset (Word P E)}
    (hA : Anchored s A) (hB : Anchored (opp s) B) {z : ℝ} (hz : 1 ≤ z)
    (hc : (2:ℝ)^(-z) ≤ |rect (phase C.d l)
      (A.image (chart (C.pattern label τ))) (B.image (chart (C.pattern label τ))) /
      volume P E ^ 2|) :
    let q := chart (C.pattern label τ)
    let u := ⌊2^24*z⌋₊
    ∃ (R : Subpatch (A.image q) (volume P E) u) (S : Subpatch (B.image q) (volume P E) u),
      volume P E ^ 2 / 2^u ≤ |rect (phase C.d l) R.pts S.pts| ∧
      rk (restrictPair (phase C.d l) R.dir S.dir) ≤ 2*u ∧
      C.Comparisons label τ s l A R.dir S.dir u ∧
      C.Comparisons label τ (opp s) l B S.dir R.dir u := by
  have hn := pow_pos (volume_pos (P := P) (E := E)) 2
  rw [abs_div,abs_of_pos hn,Real.rpow_neg (by norm_num),le_div_iff₀ hn,inv_mul_eq_div] at hc
  obtain ⟨R,S,hs,hr⟩ := extract_both_real (phase C.d l) (phase_injective _ _) _ _
    hz volume_pos word_card (anchored_size hA _) (anchored_size hB _) hc
  have hu : 1 ≤ ⌊2^24*z⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  exact ⟨R,S,hs,hr,C.comparisons label τ s l hA hu R hr,
    C.comparisons label τ (opp s) l hB hu S (C.phase_rank_swap l hr)⟩

end Projected

omit [Fintype I] [DecidableEq I] in
theorem compare_member (label : P → L) (τ α : P → J) (s : P → Bool) (l : P → E ≃ₗ[F] E)
    {A B : Finset (Word P E)} (hA : Anchored s A) (hB : Anchored (opp s) B)
    {u e R : ℕ} (hu : 1 ≤ u)
    (X : Subpatch (A.image (chart (C.pattern label τ))) (volume P E) u)
    (Y : Subpatch (B.image (chart (C.pattern label τ))) (volume P E) u)
    (hr : rk (restrictPair (phase C.d l) X.dir Y.dir) ≤ 2*u)
    (h₁ : Pencil.Property1 C.D e) (h₂ : Pencil.Property2 C.D)
    (hR : Parameters (finrank F E) (Fintype.card P) u e R)
    (h : Patch (volume P E) (A.image (chart (C.pattern label α))) ∨
      Patch (volume P E) (B.image (chart (C.pattern label α)))) :
    Compared (changed τ α) label s X.dir Y.dir
      (2^30 * Pencil.budget R (finrank F E) (Fintype.card P)) := by
  have hx := chart_anchors hA _ X.sub X.affine X.large
  have hy := chart_anchors hB _ Y.sub Y.affine Y.large
  rcases h with h|h
  · obtain ⟨b,J,hJ⟩ := chart_subpatch _ _ X h
    exact C.compare_chart label τ α s l X.pts hu volume_pos X.affine hJ X.large hr hx hy h₁ h₂ hR
  · obtain ⟨b,J,hJ⟩ := chart_subpatch _ _ Y h
    exact Compared.swap (C.compare_chart label τ α (opp s) l Y.pts hu volume_pos Y.affine
      hJ Y.large (C.phase_rank_swap l hr) hy (by rwa [opp_opp]) h₁ h₂ hR)

variable [DecidableEq L] [DecidableEq J] [DecidableEq P]

set_option maxHeartbeats 900000 in
/-- A large common phase forces simultaneous, label-correct agreement of
the two predictions. The coarse shifts may use entirely different labels.
`z` is the absolute exponent `k*m`, not a normalized rate. -/
theorem rigid_bits (site : P ↪ I × Bool) (name : I → κ) (label : I × Bool → L)
    (hname : ∀ i j, label (i,false) = label (j,true) → name j = name i)
    {s b z : ℕ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b)
    (hd : finrank F E = (3*b^2)^4)
    (h₁ : Pencil.Property1 C.D ((3*b^2)^3)) (h₂ : Pencil.Property2 C.D)
    (hm : 2*(Fintype.card I:ℝ) - Fintype.card P ≤ 2*(Fintype.card I:ℝ)/(s:ℝ)^15)
    {A B : Finset (Word P E)} (hA : Anchored (signSlot site) A)
    (hB : Anchored (opp (signSlot site)) B)
    (qA qB : Shifts P E) {a b' : Word P E} {V W : Submodule F (Word P E)}
    (ca : InPatch (volume P E) (A.image (chart qA)) a V)
    (cb : InPatch (volume P E) (B.image (chart qB)) b' W)
    (LA LB : List (P → J)) (hne : LA ≠ [])
    (hlen : LA.length + LB.length ≤ 2*(s^16+3))
    (fa : ∀ α ∈ LA, Patch (volume P E) (A.image (chart (C.pattern (label ∘ site) α))))
    (fb : ∀ α ∈ LB, Patch (volume P E) (B.image (chart (C.pattern (label ∘ site) α))))
    (hf : ((frozen LA ∩ frozen LB).card:ℝ) ≤ (Fintype.card P:ℝ)/(s:ℝ)^15)
    (τ : P → J) (l : P → E ≃ₗ[F] E) (hz : 1 ≤ z) (hz' : z ≤ b^3*Fintype.card P)
    (hc : volume P E ^ 2 / 2^z ≤ |rect (phase C.d l)
      (A.image (chart (C.pattern (label ∘ site) τ)))
      (B.image (chart (C.pattern (label ∘ site) τ)))|) :
    (Fintype.card I:ℝ) - 2*Fintype.card I/(s:ℝ)^10 ≤
      (goodLinks ((coarse site (signSlot site) (V.map upper)).predict name)
        ((coarse site (opp (signSlot site)) (W.map upper)).predict name)
        (fun i => label (i,false)) (fun i => label (i,true))).card := by
  let q := C.pattern (label ∘ site) τ
  let u := 2^24*z
  let d := finrank F E
  let M := 2*Fintype.card I
  let r := allowance d M s
  obtain ⟨X,Y,_,hr⟩ := extract_both (phase C.d l) (phase_injective _ _) _ _ hz volume_pos
    word_card (anchored_size hA q) (anchored_size hB q) hc
  have hi := inactive_count site
  have hp : Fintype.card P ≤ M := by dsimp [M]; omega
  have hmiss : d * (active site false univ)ᶜ.card ≤ r := by
    apply within_allowance
    have hi' : ((active site false univ)ᶜ.card : ℝ) + Fintype.card P ≤ 2*Fintype.card I := by
      exact_mod_cast hi
    rw [show (M:ℝ) = 2*Fintype.card I by simp [M]]
    exact (le_sub_iff_add_le.mpr hi').trans hm
  have hff : d * (frozen LA ∩ frozen LB).card ≤ r := by
    apply within_allowance
    exact hf.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
  have hu : u ≤ r := subpatch_budget hs hb hd hp hz'
  have hx := ready_of_cell site _ hA hu hmiss q qA X ca
  have hy := ready_of_cell site _ hB hu hmiss q qB Y cb
  have htx := chart_transfer I q qA volume_pos X.sub X.affine X.large ca
  have hty := chart_transfer I q qB volume_pos Y.sub Y.affine Y.large cb
  have hb' := (enough_padding hs hb).1
  have hR := pencil_parameters hb' hd hz'
  have hcost := list_budget hs hb hd hp hz' hlen
  have hw : 0 ≤ price d (Fintype.card P) b :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hc' := both_lists site label name hname τ LA LB hne htx hty hx hy hff hw hcost
    (fun α hα => C.compare_member (label ∘ site) τ α _ l hA hB
      (by omega) X Y hr h₁ h₂ hR ((List.mem_append.mp hα).imp (fa α) (fb α)))
  have hd' : 0 < d := by
    have : 0 < b := by omega
    rw [show d = _ from hd]
    positivity
  have hh := agreement_threshold hd' (by exact_mod_cast hs : 65536 ≤ (s:ℝ))
    (allowance_le d M (by omega : 0 < s)) hc'
  simpa only [M,Nat.cast_mul,Nat.cast_ofNat] using hh

set_option maxHeartbeats 500000 in
/-- At the endpoint `k = L^(3/2) = b^3`. Every larger phase also qualifies. -/
theorem rigid (site : P ↪ I × Bool) (name : I → κ) (label : I × Bool → L)
    (hname : ∀ i j, label (i,false) = label (j,true) → name j = name i)
    {s b : ℕ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b) (hd : finrank F E = (3*b^2)^4)
    (h₁ : Pencil.Property1 C.D ((3*b^2)^3)) (h₂ : Pencil.Property2 C.D)
    (hm₀ : 0 < Fintype.card P)
    (hm : 2*(Fintype.card I:ℝ) - Fintype.card P ≤ 2*(Fintype.card I:ℝ)/(s:ℝ)^15)
    {A B : Finset (Word P E)} (hA : Anchored (signSlot site) A)
    (hB : Anchored (opp (signSlot site)) B)
    (qA qB : Shifts P E) {a b' : Word P E} {V W : Submodule F (Word P E)}
    (ca : InPatch (volume P E) (A.image (chart qA)) a V)
    (cb : InPatch (volume P E) (B.image (chart qB)) b' W)
    (LA LB : List (P → J)) (hne : LA ≠ [])
    (hlen : LA.length + LB.length ≤ 2*(s^16+3))
    (fa : ∀ α ∈ LA, Patch (volume P E) (A.image (chart (C.pattern (label ∘ site) α))))
    (fb : ∀ α ∈ LB, Patch (volume P E) (B.image (chart (C.pattern (label ∘ site) α))))
    (hf : ((frozen LA ∩ frozen LB).card:ℝ) ≤ (Fintype.card P:ℝ)/(s:ℝ)^15)
    (τ : P → J) (l : P → E ≃ₗ[F] E)
    (hc : (2:ℝ)^(-((b:ℝ)^3*Fintype.card P)) ≤ |rect (phase C.d l)
      (A.image (chart (C.pattern (label ∘ site) τ)))
      (B.image (chart (C.pattern (label ∘ site) τ))) / volume P E ^ 2|) :
    (Fintype.card I:ℝ) - 2*Fintype.card I/(s:ℝ)^10 ≤
      (goodLinks ((coarse site (signSlot site) (V.map upper)).predict name)
        ((coarse site (opp (signSlot site)) (W.map upper)).predict name)
        (fun i => label (i,false)) (fun i => label (i,true))).card := by
  have hb' : 0 < b := by have := (enough_padding hs hb).1; omega
  have hn := pow_pos (volume_pos (P := P) (E := E)) 2
  rw [abs_div, abs_of_pos hn, ← Nat.cast_pow, ← Nat.cast_mul, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, le_div_iff₀ hn, inv_mul_eq_div] at hc
  exact C.rigid_bits site name label hname hs hb hd h₁ h₂ hm hA hB qA qB ca cb LA LB
    hne hlen fa fb hf τ l (Nat.mul_pos (pow_pos hb' _) hm₀) le_rfl hc

end Catalogue

set_option maxHeartbeats 600000 in
/-- Choose the rank minimizer before the catalogue, labels, cells and fine
charts. Only the slot convention and the local coarse U-space are inputs.
The set `S` counts simultaneous correct agreements, not incidental matches. -/
theorem independent_predictions [DecidableEq P] (site : P ↪ I × Bool) (name : I → κ) :
    ∃ predict : (P → Bool) → Submodule F (Upper P E) → Equiv.Perm I,
      (∀ s X, ∃ T, (∀ i, name (predict s X i) = name i) ∧
        ∀ p : Equiv.Perm I, (∀ i, name (p i) = name i) → ∀ U,
          (coarse site s X).cost (predict s X) T ≤ (coarse site s X).cost p U) ∧
      ∀ {Λ J' : Type} [DecidableEq J'] (C : Catalogue Λ J' E) (label : I × Bool → Λ),
        (∀ i j, label (i,false) = label (j,true) → name j = name i) →
        ∀ {s b : ℕ}, 65536 ≤ s → s^1000 ≤ b → finrank F E = (3*b^2)^4 →
        Pencil.Property1 C.D ((3*b^2)^3) → Pencil.Property2 C.D →
        0 < Fintype.card P →
        2*(Fintype.card I:ℝ) - Fintype.card P ≤ 2*(Fintype.card I:ℝ)/(s:ℝ)^15 →
        ∀ {A B : Finset (Word P E)}, Anchored (signSlot site) A → Anchored (opp (signSlot site)) B →
        ∀ (qA qB : Shifts P E) {a b' : Word P E} {V W : Submodule F (Word P E)},
        InPatch (volume P E) (A.image (chart qA)) a V →
        InPatch (volume P E) (B.image (chart qB)) b' W →
        ∀ LA LB : List (P → J'), LA ≠ [] → LA.length + LB.length ≤ 2*(s^16+3) →
        (∀ α ∈ LA, Patch (volume P E) (A.image (chart (C.pattern (label ∘ site) α)))) →
        (∀ α ∈ LB, Patch (volume P E) (B.image (chart (C.pattern (label ∘ site) α)))) →
        ((frozen LA ∩ frozen LB).card:ℝ) ≤ (Fintype.card P:ℝ)/(s:ℝ)^15 →
        ∀ (τ : P → J') (l : P → E ≃ₗ[F] E) (k : ℝ), k ≤ (b:ℝ)^3 →
        (2:ℝ)^(-(k*Fintype.card P)) ≤ |rect (phase C.d l)
          (A.image (chart (C.pattern (label ∘ site) τ)))
          (B.image (chart (C.pattern (label ∘ site) τ))) / volume P E ^ 2| →
        let pA := predict (signSlot site) (V.map upper)
        let pB := predict (opp (signSlot site)) (W.map upper)
        ∃ S : Finset I, (Fintype.card I:ℝ) - 2*Fintype.card I/(s:ℝ)^10 ≤ S.card ∧
          ∀ i ∈ S, pA i = pB i ∧ label (i,false) = label (pA i,true) := by
  classical
  refine ⟨fun s X => (coarse site s X).predict name, fun s X =>
    ((coarse site s X).minimum name).choose_spec, ?_⟩
  intro Λ J' _ C label hn s b hs hb hd h₁ h₂ hm₀ hm A B hA hB qA qB a b' V W ca cb
    LA LB hne hlen fa fb hf τ l k hk hc
  have he := neg_le_neg (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (Fintype.card P)))
  have h := C.rigid site name label hn hs hb hd h₁ h₂ hm₀ hm hA hB qA qB ca cb LA LB
    hne hlen fa fb hf τ l ((Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans hc)
  exact ⟨_,h,fun _ hi => (mem_filter.mp hi).2⟩

end Assembly

end K2.FourierPFR

#print axioms K2.FourierPFR.energy_eq_addEnergy
#print axioms K2.FourierPFR.fourth_moment_both
#print axioms K2.FourierPFR.extract_patch_sharp
#print axioms K2.FourierPFR.extract_patch
#print axioms K2.FourierPFR.chart_extract
#print axioms K2.FourierPFR.extract_both
#print axioms K2.FourierPFR.extract_both_real
#print axioms K2.FourierPFR.shear_intersection_card
#print axioms K2.FourierPFR.shear_distances
#print axioms K2.FourierPFR.Catalogue.projected_rank_eq
#print axioms K2.FourierPFR.Catalogue.equation_six_projected
#print axioms K2.FourierPFR.Catalogue.extract_pencils
#print axioms K2.FourierPFR.Catalogue.rigid_bits
#print axioms K2.FourierPFR.Catalogue.rigid

/-- info: 'K2.FourierPFR.independent_predictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2.FourierPFR.independent_predictions
