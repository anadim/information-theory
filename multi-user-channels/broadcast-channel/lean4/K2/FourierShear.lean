module

public import K2.FourierWalk

@[expose] public section

/-! Broadcast core, sections 4.1-4.2. The only real-valued rank estimate used here is
an estimate on a sum of signs; every linear map has binary rank. -/

noncomputable section

open Finset Module

namespace K2.FourierPFR

variable {X Y Z G : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] [AddCommGroup G] [Module F G]

def restrictPair (B : G →ₗ[F] G →ₗ[F] F) (H K : Submodule F G) :
    H →ₗ[F] K →ₗ[F] F := (B.flip.domRestrict K).flip.domRestrict H

theorem binary_card [Fintype X] : Fintype.card X = 2 ^ finrank F X := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

theorem rank_ker_card [Fintype X] (L : X →ₗ[F] Y) [Fintype (LinearMap.ker L)] :
    2 ^ rk L * Fintype.card (LinearMap.ker L) = Fintype.card X := by
  rw [binary_card, binary_card (X := X), ← pow_add, rk, L.finrank_range_add_finrank_ker]

section Signs

variable [Fintype X]

omit [Module F X] in
theorem sum_square_shift (f : X → ℝ) :
    (∑ x, f x)^2 = ∑ h, ∑ x, f x * f (x+h) := by
  rw [sq, sum_mul, sum_comm (s := univ) (t := univ) (f := fun h x => f x * f (x+h))]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  exact congrArg (f x * ·) (Equiv.sum_comp (Equiv.addLeft x) f).symm

theorem sum_radical (L : X →ₗ[F] Y) (g : X → ℝ) {C : ℝ} (hu : ∀ x, g x ≤ C)
    (hz : ∀ x, L x ≠ 0 → g x = 0) :
    (∑ x, g x) * 2 ^ rk L ≤ Fintype.card X * C := by
  classical
  let S := univ.filter fun x => x ∈ LinearMap.ker L
  have hS : S.card = Fintype.card (LinearMap.ker L) := by
    exact (Fintype.card_subtype (fun x => x ∈ LinearMap.ker L)).symm
  have h : (∑ x, g x) = ∑ x ∈ S, g x := by
    symm
    refine sum_subset (subset_univ _) fun x hx hn => hz x ?_
    exact fun h => hn (mem_filter.mpr ⟨hx, LinearMap.mem_ker.mpr h⟩)
  have hk : (2 : ℝ)^rk L * Fintype.card (LinearMap.ker L) = Fintype.card X := by
    exact_mod_cast rank_ker_card L
  rw [h, ← hk]
  calc
    _ ≤ (∑ _x ∈ S, C) * 2 ^ rk L :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun x _ => hu x) (by positivity)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hS]; ring

theorem sign_pair (a b : F) : sign a * sign (a+b) = sign b := by
  rw [sign_add, ← mul_assoc, show sign a * sign a = 1 by unfold sign; split <;> norm_num, one_mul]

theorem weighted_square [Fintype Y] (L : X →ₗ[F] Y →ₗ[F] F) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ y, (∑ x, f x * sign (L x y))^2) * 2^rk L ≤
      (Fintype.card X : ℝ)^2 * Fintype.card Y := by
  simp_rw [sum_square_shift]
  rw [sum_comm, sq, mul_assoc]
  apply sum_radical (Y := Y →ₗ[F] F) L
  · intro h
    calc
      _ ≤ ∑ _y : Y, ∑ _x : X, (1 : ℝ) := by
        refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
        refine (le_abs_self _).trans ?_
        simp only [abs_mul, abs_sign, mul_one]
        exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [mul_comm]
  · intro h hh
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [map_add, LinearMap.add_apply, mul_mul_mul_comm (f x) (sign _) (f _) (sign _),
      sign_pair, ← mul_sum, sign_sum_zero _ hh, mul_zero]

theorem polar_square (q : X → F) (P : X →ₗ[F] X →ₗ[F] F)
    (hP : ∀ h x, q (x+h) - q x - (q h - q 0) = P h x) :
    (∑ x, sign (q x))^2 * 2 ^ rk P ≤ (Fintype.card X : ℝ)^2 := by
  rw [sum_square_shift, sq]
  apply sum_radical (Y := X →ₗ[F] F) P
  · intro h
    calc
      _ ≤ ∑ _x : X, (1 : ℝ) := by
        refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
        simp
      _ = _ := by simp
  · intro h hh
    have hs (x : X) : q (x+h) = q x + (q h - q 0 + P h x) := by
      rw [← hP]
      abel
    simp_rw [hs, sign_pair, sign_add]
    rw [← mul_sum, sign_sum_zero _ hh, mul_zero]

end Signs

section Affine

variable [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem sum_affine (A : Finset G) (a : G) (H : Submodule F G) [Fintype H]
    (h : ∀ x ∈ A, x-a ∈ H) (f : G → ℝ) :
    (∑ x ∈ A, f x) = ∑ x : H, if a + (x:G) ∈ A then f (a + x) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => a + (x:G)) (fun x hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => Subtype.ext (add_left_cancel he)) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨⟨x-a,h _ hx⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩, by simp⟩

omit [Fintype G] [DecidableEq G] in
theorem rect_bound (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) :
    |rect B A D| ≤ (A.card : ℝ) * D.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _y ∈ D, (A.card : ℝ) := by
      refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans ?_
      simp
    _ = _ := by simp [mul_comm]

theorem pairing_bound (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) {a b : G}
    {H K : Submodule F G} {N : ℝ} (hA : InPatch N A a H) (hD : InPatch N D b K) :
    (rect B A D)^2 * 2 ^ rk (restrictPair B H K) ≤ N^4 := by
  classical
  let L := restrictPair B H K
  let f (x : H) : ℝ := if a+(x:G) ∈ A then sign (B (a+x) b) else 0
  let g (y : K) : ℝ := if b+(y:G) ∈ D then sign (B a y) else 0
  let T (y : K) := ∑ x, f x * sign (L x y)
  have hf (x : H) : |f x| ≤ 1 := by unfold f; split <;> simp
  have hg : (∑ y, g y ^ 2) ≤ (Fintype.card K : ℝ) := by
    calc
      _ ≤ ∑ _y : K, (1 : ℝ) := by
        refine sum_le_sum fun y _ => ?_
        unfold g
        split <;> simp [sign]
      _ = _ := by simp
  have hrect : rect B A D = ∑ y, g y * T y := by
    rw [rect, sum_affine D b K hD.2]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [g, T]
    by_cases hy : b+(y:G) ∈ D
    · rw [ite_eq_left hy, ite_eq_left hy, sum_affine A a H hA.2, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [f]
      by_cases hx : a+(x:G) ∈ A
      · rw [ite_eq_left hx, ite_eq_left hx]
        change sign (B (a+x) (b+y)) = sign (B a y) * (sign (B (a+x) b) * sign (B x y))
        simp only [map_add, LinearMap.add_apply, sign_add]
        ring
      · simp [hx]
    · simp [hy]
  have hH : (Fintype.card H : ℝ) ≤ N := by simpa [Nat.card_eq_fintype_card] using hA.1
  have hK : (Fintype.card K : ℝ) ≤ N := by simpa [Nat.card_eq_fintype_card] using hD.1
  have hN := (Nat.cast_nonneg _).trans hH
  rw [hrect]
  calc
    _ ≤ ((∑ y, g y ^ 2) * ∑ y, T y ^ 2) * 2 ^ rk L :=
      mul_le_mul_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ g T) (by positivity)
    _ = (∑ y, g y ^ 2) * ((∑ y, T y ^ 2) * 2 ^ rk L) := mul_assoc _ _ _
    _ ≤ (Fintype.card K : ℝ) * ((Fintype.card H : ℝ)^2 * Fintype.card K) :=
      mul_le_mul hg (weighted_square L f hf) (by positivity) (by positivity)
    _ ≤ N * (N^2 * N) := by gcongr
    _ = _ := by ring

theorem pairing_rank (B : G →ₗ[F] G →ₗ[F] F) (A D : Finset G) {a b : G}
    {H K : Submodule F G} {N : ℝ} {u : ℕ} (hN : 0 < N)
    (hA : InPatch N A a H) (hD : InPatch N D b K)
    (hc : N^2 / 2^u ≤ |rect B A D|) : rk (restrictPair B H K) ≤ 2*u := by
  have hs := pairing_bound B A D hA hD
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (N^2/2^u)^2 by positivity)
  calc
    _ ≤ |rect B A D|^2 * 2^rk (restrictPair B H K) := by gcongr
    _ ≤ N^4 := by rw [sq_abs]; exact hs
    _ = _ := by rw [Nat.mul_comm 2 u, pow_mul]; field_simp

end Affine

section Density

variable [Fintype X] [Fintype Y]

theorem dense_polar (q : X → Y →ₗ[F] F) (P : Y → X →ₗ[F] X →ₗ[F] F)
    (hp : ∀ y h x, q (x+h) y - q x y - (q h y - q 0 y) = P y h x)
    (S : Finset X) (hs : ∀ x ∈ S, q x = 0) {u : ℕ} (hu : 1 ≤ u)
    (hS : Fintype.card X ≤ S.card * 2^u) :
    ∃ T : Finset Y, Fintype.card Y ≤ T.card * 2^(2*u) ∧ ∀ y ∈ T, rk (P y) ≤ 4*u := by
  classical
  let t := (2 : ℝ)^u
  have ht : 2 ≤ t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu
  have ht0 : 0 < t := by linarith
  let s (y : Y) := ∑ x, sign (q x y)
  let T := univ.filter fun y => rk (P y) ≤ 4*u
  have hx : (0 : ℝ) < Fintype.card X := by positivity
  have hsum : (S.card : ℝ) * Fintype.card Y ≤ ∑ y, s y := by
    unfold s
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ S, (Fintype.card Y : ℝ) := by simp
      _ = ∑ x ∈ S, ∑ y, sign (q x y) :=
        sum_congr rfl fun x h => by simp [hs x h]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_
        by_cases h : q x = 0
        · simp [h]
        · rw [sign_sum_zero _ h]
  have hscore (y : Y) : s y * t^2 ≤ (Fintype.card X : ℝ) +
      (if y ∈ T then (1:ℝ) else 0) * (Fintype.card X * t^2) := by
    by_cases hy : y ∈ T
    · rw [ite_eq_left hy, one_mul]
      apply le_add_of_nonneg_of_le hx.le
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ => (le_abs_self _).trans (abs_sign _).le
        _ = _ := by simp
    · rw [ite_eq_right hy, zero_mul, add_zero]
      have hy' : 4*u ≤ rk (P y) := le_of_not_ge fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hpow : (s y * t^2)^2 ≤ (Fintype.card X : ℝ)^2 := by
        calc
          _ = (s y)^2 * 2^(4*u) := by
            rw [mul_pow, Nat.mul_comm 4 u, pow_mul]; dsimp [t]; ring
          _ ≤ (s y)^2 * 2^rk (P y) := by gcongr; norm_num
          _ ≤ _ := polar_square (fun x => q x y) (P y) (hp y)
      nlinarith
  have hupp := sum_le_sum (s := univ) (fun y _ => hscore y)
  simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_boole, filter_mem_eq_inter, univ_inter] at hupp
  have hd : (Fintype.card X : ℝ) ≤ S.card * t := by dsimp [t]; exact_mod_cast hS
  have hl : (Fintype.card Y : ℝ) * Fintype.card X * 2 ≤ (∑ y, s y) * t^2 := by
    calc
      _ ≤ (Fintype.card Y : ℝ) * (S.card*t) * t := by gcongr
      _ = S.card * (Fintype.card Y : ℝ) * t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  refine ⟨T,?_,fun _ hy => (mem_filter.mp hy).2⟩
  have hf : (Fintype.card Y : ℝ) ≤ T.card * t^2 := by
    apply le_of_mul_le_mul_right _ hx
    linarith
  rw [Nat.mul_comm 2 u, pow_mul]
  dsimp [t] at hf
  exact_mod_cast hf

end Density

section Compression

theorem rank_mod [FiniteDimensional F X] (L : X →ₗ[F] Y) (P : Submodule F Y)
    [FiniteDimensional F P] : rk L ≤ finrank F P + rk (P.mkQ.comp L) := by
  let f := P.mkQ.domRestrict (LinearMap.range L)
  have he : rk f = rk (P.mkQ.comp L) := by
    change rk f = rk (f.comp L.rangeRestrict)
    rw [rk, rk, LinearMap.range_comp_of_range_eq_top _ L.range_rangeRestrict]
  have hsub : (LinearMap.ker f).map (LinearMap.range L).subtype ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← P.ker_mkQ]
    exact hx
  have hle := Submodule.finrank_mono hsub
  rw [Submodule.finrank_map_subtype_eq] at hle
  have hr := f.finrank_range_add_finrank_ker
  change rk f + finrank F (LinearMap.ker f) = rk L at hr
  omega

theorem rank_flip [FiniteDimensional F X] [FiniteDimensional F Y]
    (L : X →ₗ[F] Y →ₗ[F] F) : rk L.flip = rk L := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker L)
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at h
  have h' := L.finrank_range_add_finrank_ker
  exact Nat.add_right_cancel ((Nat.add_comm _ _).trans (h.trans h'.symm))

/-- Distinct values on `C` give disjoint translates of the set in the
ambient affine space. This argument also applies to a nonlinear shear. -/
theorem patch_compress [Fintype G] (A : Finset G) {a : G} {H : Submodule F G}
    {N : ℝ} {u : ℕ} (hN : 0 < N) (hA : InPatch N A a H) (hsize : N / 2^u ≤ A.card)
    (C : Submodule F G) (hC : C ≤ H) (L : G →ₗ[F] Y)
    (hzero : ∀ x ∈ A, ∀ y ∈ A, x-y ∈ C → L (x-y) = 0) : rk (L.domRestrict C) ≤ u := by
  classical
  let D := L.domRestrict C
  let R := LinearMap.range D
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have hs' (r : R) : L (s r) = (r : Y) := congrArg Subtype.val (LinearMap.congr_fun hs r)
  let f : (↥A × R) → H := fun p =>
    ⟨p.1.1 - a + (s p.2 : G), H.add_mem (hA.2 _ p.1.2) (hC (s p.2).2)⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,r⟩ ⟨⟨y,hy⟩,t⟩ he
    have e : x-a+(s r:G) = y-a+(s t:G) := congrArg Subtype.val he
    have hd : x-y = (s t:G) - s r := by
      calc
        _ = (x-a+(s r:G)) - (y-a) - s r := by abel
        _ = _ := by rw [e]; abel
    have hz := hzero x hx y hy (hd.symm ▸ C.sub_mem (s t).2 (s r).2)
    rw [hd, map_sub, hs', hs', sub_eq_zero] at hz
    obtain rfl : t = r := Subtype.ext hz
    have hxy : x = y := by rw [← sub_eq_zero, hd, sub_self]
    subst y
    rfl
  let _ := Fintype.ofFinite R
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_coe, binary_card (X := R)] at hc
  have hh : (Fintype.card H : ℝ) ≤ N := by simpa [Nat.card_eq_fintype_card] using hA.1
  have hl : (A.card : ℝ) * 2^rk D ≤ N := le_trans (by exact_mod_cast hc) hh
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < A.card from
    lt_of_lt_of_le (by positivity : 0 < N / 2^u) hsize)
  exact hl.trans ((div_le_iff₀ (by positivity)).mp hsize)

variable [Fintype G]

def shear (π : G →ₗ[F] X) (S : X → G) (x : G) := x + S (π x)

omit [Fintype G] in
theorem shear_involutive (π : G →ₗ[F] X) (S : X → G) (hv : ∀ x, π (S x) = 0) :
    Function.Involutive (shear π S) := by
  intro x
  have h : S (π x) + S (π x) = 0 := by
    exact (congrArg (fun t => t + S (π x)) (neg_self _).symm).trans (neg_add_cancel _)
  simp [shear, hv, add_assoc, h]

theorem shear_rank [DecidableEq G] (π : G →ₗ[F] X) (S : X → G) (hv : ∀ x, π (S x) = 0)
    (A : Finset G) {a b : G} {H J : Submodule F G} {N : ℝ} {u : ℕ} (hN : 0 < N)
    (hA : InPatch N A a H) (hJ : InPatch N (A.image (shear π S)) b J)
    (hsize : N / 2^u ≤ A.card) (C : Submodule F G) (hC : C ≤ J) (L : G →ₗ[F] Y)
    (hL : ∀ x y, shear π S x - shear π S y ∈ C →
      L (shear π S x - shear π S y) = L (x-y)) :
    rk (L.domRestrict C) ≤ rk (L.domRestrict H) + u := by
  let R := LinearMap.range (L.domRestrict H)
  have hc : N / 2^u ≤ (A.image (shear π S)).card := by
    rw [card_image_of_injective _ (shear_involutive π S hv).injective]
    exact hsize
  apply (rank_mod (L.domRestrict C) R).trans
  apply Nat.add_le_add_left
  apply patch_compress _ hN hJ hc C hC (R.mkQ.comp L)
  intro x hx y hy hd
  obtain ⟨x,hxA,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyA,rfl⟩ := mem_image.mp hy
  rw [LinearMap.comp_apply, hL x y hd, ← LinearMap.mem_ker, R.ker_mkQ]
  have hxy : x-y ∈ H := by
    simpa using H.sub_mem (hA.2 x hxA) (hA.2 y hyA)
  exact ⟨⟨x-y,hxy⟩,rfl⟩

theorem projected_rank [DecidableEq G] (π : G →ₗ[F] X) (S : X → G) (hv : ∀ x, π (S x) = 0)
    (A : Finset G) {a b : G} {H J : Submodule F G} {N : ℝ} {u : ℕ} (hN : 0 < N)
    (hA : InPatch N A a H) (hJ : InPatch N (A.image (shear π S)) b J)
    (hsize : N / 2^u ≤ A.card) (L : X →ₗ[F] Y) :
    rk ((L.comp π).domRestrict J) ≤ rk ((L.comp π).domRestrict H) + u := by
  apply shear_rank π S hv A hN hA hJ hsize J le_rfl
  intro x y _
  simp [shear, hv]

end Compression

section Charts

theorem linear_lift (π : G →ₗ[F] X) (J : Submodule F G) :
    ∃ l : X →ₗ[F] G, ∀ w ∈ J, w - l (π w) ∈ J ⊓ LinearMap.ker π := by
  let p := π.domRestrict J
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨l,hl⟩ := s.exists_extend
  refine ⟨J.subtype.comp l, fun w hw => ⟨J.sub_mem hw (l (π w)).2, ?_⟩⟩
  let y : J := ⟨w,hw⟩
  have e : l (π w) = s (p.rangeRestrict y) := LinearMap.congr_fun hl (p.rangeRestrict y)
  have he : π (s (p.rangeRestrict y)) = π w :=
    congrArg Subtype.val (LinearMap.congr_fun hs (p.rangeRestrict y))
  apply LinearMap.mem_ker.mpr
  rw [map_sub, LinearMap.comp_apply, e]
  exact sub_eq_zero.mpr he.symm

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The original second part of a question is an arbitrary function `w`
of the charted point, not a projection of the charted W-coordinate. -/
theorem anchor_rank {W : Type*} [Fintype W] (A : Finset G) {a : G} {H : Submodule F G}
    {N : ℝ} {u b : ℕ} (hA : InPatch N A a H) (hsize : N / 2^u ≤ A.card)
    (hW : (2:ℝ)^b * Fintype.card W ≤ N) (p : G →ₗ[F] X) (w : G → W)
    (hi : ∀ x ∈ A, ∀ y ∈ A, p x = p y → w x = w y → x = y) [Nonempty W] :
    b ≤ rk (p.domRestrict H) + u := by
  classical
  let f := p.domRestrict H
  let _ := Fintype.ofFinite (LinearMap.range f)
  let e : ↥A → LinearMap.range f × W :=
    fun x => (f.rangeRestrict ⟨x.1 - a,hA.2 _ x.2⟩,w x.1)
  have he : Function.Injective e := by
    intro x y h
    have h₁ : p (x.1-a) = p (y.1-a) := congrArg (fun t => t.1.val) h
    rw [map_sub,map_sub] at h₁
    exact Subtype.ext (hi _ x.2 _ y.2 (sub_left_inj.mp h₁) (congrArg Prod.snd h))
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe, Fintype.card_prod, binary_card (X := LinearMap.range f)] at hc
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card W)
  calc
    _ ≤ N := hW
    _ ≤ A.card * (2:ℝ)^u := (div_le_iff₀ (by positivity)).mp hsize
    _ ≤ ((2:ℝ)^rk f * Fintype.card W) * 2^u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by rw [pow_add]; dsimp [f]; ring

/-- Compute the polar by taking the mixed second difference at the
actual affine origin. Linear terms in a lift have no contribution. -/
def shearPolar (π : G →ₗ[F] X) (S : X → G) (a h x : G) : G :=
  S (π (a+(x+h))) - S (π (a+x)) - (S (π (a+h)) - S (π a))

set_option maxHeartbeats 700000 in
theorem two_chart (B : G →ₗ[F] G →ₗ[F] F) (π : G →ₗ[F] X)
    (S : X → G) (hv : ∀ x, π (S x) = 0) (A : Finset G)
    {a b : G} {H J K : Submodule F G} {N : ℝ} {u : ℕ} (hu : 1 ≤ u) (hN : 0 < N)
    (hA : InPatch N A a H) (hJ : InPatch N (A.image (shear π S)) b J)
    (hsize : N / 2^u ≤ A.card) (hr : rk (restrictPair B H K) ≤ 2*u)
    (P : K → H →ₗ[F] H →ₗ[F] F)
    (hP : ∀ (k : K) (h x : H), B (shearPolar π S a h x) k = P k h x) :
    ∃ T : Finset K, Nat.card K ≤ T.card * 2^(6*u) ∧ ∀ k ∈ T, rk (P k) ≤ 4*u := by
  classical
  let C := J ⊓ LinearMap.ker π
  let L := restrictPair B C K
  let Y₀ := LinearMap.ker L.flip
  have hL : rk L ≤ 3*u := by
    apply le_trans (b := rk (restrictPair B H K) + u) _ (by omega)
    apply shear_rank (Y := K →ₗ[F] F) π S hv A hN hA hJ hsize C inf_le_left
      (B.flip.domRestrict K).flip
    intro x y h
    have he : π x = π y := by
      have h' := LinearMap.mem_ker.mp h.2
      simpa [shear, hv, sub_eq_zero] using h'
    simp [shear, he]
  have hdim : Fintype.card K ≤ Fintype.card Y₀ * 2^(4*u) := by
    have h := rank_ker_card L.flip
    rw [rank_flip] at h
    calc
      _ = 2 ^ rk L * Fintype.card Y₀ := h.symm
      _ ≤ 2 ^ (4*u) * Fintype.card Y₀ := by gcongr; omega
      _ = _ := Nat.mul_comm _ _
  obtain ⟨l,hl⟩ := linear_lift π J
  let f (h : H) : G := shear π S (a+h) - b - l (π (shear π S (a+h) - b))
  let q (h : H) := ((B (f h)).domRestrict K).domRestrict Y₀
  let Gd := univ.filter fun h : H => a+(h:G) ∈ A
  have hGd : Gd.card = A.card := by
    have he := sum_affine A a H hA.2 (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, sum_boole] at he
    exact_mod_cast he.symm
  have hmass : Fintype.card H ≤ Gd.card * 2^u := by
    have hh : (Fintype.card H : ℝ) ≤ N := by simpa [Nat.card_eq_fintype_card] using hA.1
    rw [hGd]
    exact_mod_cast hh.trans ((div_le_iff₀ (by positivity)).mp hsize)
  have hq (h : H) (hh : h ∈ Gd) : q h = 0 := by
    have hmem : f h ∈ C := hl _ (hJ.2 _ (mem_image_of_mem _ (mem_filter.mp hh).2))
    apply LinearMap.ext
    intro y
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp y.2) ⟨f h,hmem⟩
  have hpolar (k : Y₀) (h x : H) :
      q (x+h) k - q x k - (q h k - q 0 k) = P k.1 h x := by
    have hf : f (x+h) - f x - (f h - f 0) = shearPolar π S a h x := by
      simp only [f, shear, shearPolar, Submodule.coe_add, Submodule.coe_zero, add_zero,
        map_sub, map_add, map_zero, hv]
      abel
    rw [← hP, ← hf]
    simp only [q, LinearMap.domRestrict_apply, map_sub, LinearMap.sub_apply]
  obtain ⟨T,ht,hgood⟩ := dense_polar q (fun k => P k.1) hpolar Gd hq hu hmass
  refine ⟨T.image (fun k : Y₀ => k.1), ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, card_image_of_injective _ Subtype.val_injective]
    calc
      _ ≤ Fintype.card Y₀ * 2^(4*u) := hdim
      _ ≤ T.card * 2^(2*u) * 2^(4*u) := Nat.mul_le_mul_right _ ht
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, show 2*u+4*u = 6*u by omega]
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact hgood y hy

end Charts

end K2.FourierPFR

#print axioms K2.FourierPFR.pairing_rank
#print axioms K2.FourierPFR.polar_square
#print axioms K2.FourierPFR.dense_polar
#print axioms K2.FourierPFR.projected_rank
#print axioms K2.FourierPFR.anchor_rank
#print axioms K2.FourierPFR.two_chart
