module

public import K2.BlockPencils1
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

/-!
# Diagonal pencils (Broadcast core, §§3.2–3.3)

The index type consists of the changed ports. The two anchor maps are allowed
to have arbitrary kernels: in particular, anchors outside the changed set and
vertical coordinates are never discarded.
-/

noncomputable section
open Finset Module LinearMap
open scoped Classical

namespace K2.Pencil

open K2.Block (diag)

abbrev F := ZMod 2

variable {ι E X Y Z : Type}
  [AddCommGroup E] [Module F E] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

def rk (f : X →ₗ[F] Y) : ℕ := finrank F (LinearMap.range f)

def Dense [Fintype Y] (c : ℕ) (G : Finset Y) : Prop :=
  Fintype.card Y ≤ G.card * 2 ^ c

def Difference (G : Finset Y) (y : Y) : Prop :=
  ∃ u ∈ G, ∃ v ∈ G, y = u - v

theorem difference_image [DecidableEq Z] (G : Finset Y) (f : Y →ₗ[F] Z) {z : Z} :
    Difference (G.image f) z ↔ ∃ y, Difference G y ∧ f y = z := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub f x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy, map_sub f x y⟩

theorem card_binary [Fintype X] : Fintype.card X = 2 ^ finrank F X := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

section Fiber

variable [Fintype Y] {c : ℕ} {G : Finset Y}

omit [AddCommGroup Y] [Module F Y] in
theorem dense_iff : Dense c G ↔
    (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-(c : ℝ)) ≤ G.card := by
  rw [Dense, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  norm_cast

omit [AddCommGroup Y] [Module F Y] in
theorem Dense.of_real {r : ℝ} (h : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-r) ≤ G.card)
    (hr : r ≤ c) : Dense c G := by
  apply dense_iff.mpr
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hr)) (by positivity)).trans h

/-- A densest translate works for an arbitrary linear parameterization, even
when it has a kernel. Subtract one and the same base point throughout. -/
theorem dense_fiber [Fintype Z] (hG : Dense c G) (f : Z →ₗ[F] Y) :
    ∃ H : Finset Z, Dense c H ∧ ∃ v ∈ G, ∀ z ∈ H, f z + v ∈ G := by
  let D := fun y : Y => univ.filter (fun z : Z => y + f z ∈ G)
  have hsum : ∑ y, (D y).card = Fintype.card Z * G.card := by
    have hc (y : Y) : (D y).card = ∑ z, if y + f z ∈ G then 1 else 0 := by simp [D]
    simp only [hc]
    rw [Finset.sum_comm]
    have ht (z : Z) : (∑ y : Y, if y + f z ∈ G then 1 else 0 : ℕ) = G.card := by
      calc
        _ = ∑ y : Y, if y ∈ G then 1 else 0 :=
          Fintype.sum_equiv (Equiv.addRight (f z)) _ _ (fun _ => rfl)
        _ = _ := by simp
    simp only [ht, sum_const, card_univ, smul_eq_mul]
  obtain ⟨y, _, hy⟩ := univ.exists_max_image (fun y => (D y).card) univ_nonempty
  have hD : Dense c (D y) := by
    have hb : Fintype.card Z * G.card ≤ Fintype.card Y * (D y).card := by
      rw [← hsum]
      simpa using sum_le_sum (s := univ) (fun x hx => hy x hx)
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
    calc
      _ ≤ Fintype.card Z * (G.card * 2 ^ c) := Nat.mul_le_mul_left _ hG
      _ = Fintype.card Z * G.card * 2 ^ c := (Nat.mul_assoc _ _ _).symm
      _ ≤ Fintype.card Y * (D y).card * 2 ^ c := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
  obtain ⟨z₀, hz₀⟩ : (D y).Nonempty := by
    by_contra h
    simp [Dense, not_nonempty_iff_eq_empty.mp h] at hD
  refine ⟨(D y).image (fun z => z - z₀), ?_, y + f z₀, (mem_filter.mp hz₀).2, ?_⟩
  · have hi : Function.Injective (fun z : Z => z - z₀) := by
      intro a b h
      simpa using congrArg (fun t => t + z₀) h
    rw [Dense, card_image_of_injective _ hi]
    exact hD
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    rw [map_sub, show f w - f z₀ + (y + f z₀) = y + f w by abel]
    exact (mem_filter.mp hw).2

/-- Restrict to a linear section of the output map first. This counts
distinct outputs without assuming uniformity conditional on the good set. -/
theorem dense_outputs [FiniteDimensional F X] (hG : Dense c G) (f : Z →ₗ[F] Y)
    (b : Z →ₗ[F] X) :
    ∃ H : Finset X, 2 ^ rk b ≤ H.card * 2 ^ c ∧
      ∀ x ∈ H, ∃ z, Difference G (f z) ∧ b z = x := by
  let : Finite X := Module.finite_of_finite F
  let := Fintype.ofFinite (LinearMap.range b)
  obtain ⟨s, hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨T, hT, v, hv, ht⟩ := dense_fiber hG (f.comp s)
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    rwa [Dense, card_binary] at hT
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    refine ⟨s w, ⟨_, ht w hw, v, hv, by simp⟩, ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hs w)

end Fiber

section Ranks

variable {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem rk_comp_left [FiniteDimensional F Y] (g : Y →ₗ[F] Z) (f : X →ₗ[F] Y) :
    rk (g.comp f) ≤ rk g :=
  Submodule.finrank_mono (range_comp_le_range f g)

theorem rk_comp_right [FiniteDimensional F X] (g : Y →ₗ[F] Z) (f : X →ₗ[F] Y) :
    rk (g.comp f) ≤ rk f := by
  rw [rk, range_comp]
  exact Submodule.finrank_map_le g _

theorem rk_add [FiniteDimensional F X] (f g : X →ₗ[F] Y) : rk (f + g) ≤ rk f + rk g := by
  have h := Submodule.finrank_mono (range_add_le f g)
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  unfold rk
  omega

theorem rk_sub [FiniteDimensional F X] (f g : X →ₗ[F] Y) : rk (f - g) ≤ rk f + rk g := by
  have hg : rk (-g) = rk g := by rw [rk, LinearMap.range_neg]; rfl
  simpa only [sub_eq_add_neg, hg] using rk_add f (-g)

theorem rk_le_add [FiniteDimensional F X] (f g : X →ₗ[F] Y) : rk f ≤ rk (f + g) + rk g := by
  simpa only [add_sub_cancel_right] using rk_sub (f + g) g

@[simp] theorem rk_dual (f : X →ₗ[F] Y) : rk f.dualMap = rk f :=
  finrank_range_dualMap_eq_finrank_range f

@[simp] theorem rk_id : rk (LinearMap.id : X →ₗ[F] X) = finrank F X :=
  LinearMap.finrank_range_of_inj (f := LinearMap.id) (fun _ _ h => h)

theorem rk_inj {f : X →ₗ[F] Y} (hf : Function.Injective f) : rk f = finrank F X :=
  LinearMap.finrank_range_of_inj hf

theorem rk_comp_inj {g : Y →ₗ[F] Z} (hg : Function.Injective g) (f : X →ₗ[F] Y) :
    rk (g.comp f) = rk f := by
  rw [rk, range_comp, ← range_domRestrict]
  exact rk_inj (f := g.domRestrict (LinearMap.range f))
    (fun _ _ h => Subtype.ext (hg h))

/-- Postcomposition loses no more rank on a smaller image. -/
theorem rk_loss [FiniteDimensional F X] {a : W →ₗ[F] Y} {b : X →ₗ[F] Y}
    (h : LinearMap.range b ≤ LinearMap.range a) (g : Y →ₗ[F] Z) :
    rk b + rk (g.comp a) ≤ rk (g.comp b) + rk a := by
  let U := LinearMap.range b
  let V := LinearMap.range a
  let j : ker (g.domRestrict U) →ₗ[F] ker (g.domRestrict V) :=
    (Submodule.inclusion h).restrict (fun _ hx => hx)
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t : ker (g.domRestrict V) => t.val.val) e))
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have hu := (g.domRestrict U).finrank_range_add_finrank_ker
  have hv := (g.domRestrict V).finrank_range_add_finrank_ker
  rw [range_domRestrict] at hu hv
  unfold rk
  rw [range_comp, range_comp]
  change finrank F U + finrank F (V.map g) ≤ finrank F (U.map g) + finrank F V
  omega

theorem sylvester [FiniteDimensional F X] [FiniteDimensional F Y]
    (g : Y →ₗ[F] Z) (f : X →ₗ[F] Y) :
    rk f + rk g ≤ rk (g.comp f) + finrank F Y := by
  have h := rk_loss (a := LinearMap.id) (b := f) (by simp) g
  simpa using h

abbrev Form (X : Type) [AddCommGroup X] [Module F X] := X →ₗ[F] Dual F X

def pull (B : Form Y) (a : X →ₗ[F] Y) : Form X :=
  a.dualMap.comp (B.comp a)

@[simp] theorem pull_apply (B : Form Y) (a : X →ₗ[F] Y) (x z : X) :
    pull B a x z = B (a x) (a z) := rfl

variable [FiniteDimensional F X]

theorem rk_pull [FiniteDimensional F Y] (B : Form Y) (a : X →ₗ[F] Y) : rk (pull B a) ≤ rk B :=
  (rk_comp_right _ _).trans (rk_comp_left _ _)

theorem rk_pull_map (B : Form Y) (a : X →ₗ[F] Y) : rk (pull B a) ≤ rk a :=
  (rk_comp_right _ _).trans (rk_comp_right _ _)

theorem rk_pull_loss [FiniteDimensional F Y] (B : Form Y) (a : X →ₗ[F] Y) {r : ℕ}
    (h : finrank F Y ≤ rk a + r) : rk B ≤ rk (pull B a) + 2 * r := by
  have h₁ := sylvester B a
  have h₂ := sylvester a.dualMap (B.comp a)
  rw [rk_dual, Subspace.dual_finrank_eq] at h₂
  unfold pull
  omega

theorem rk_pull_change [FiniteDimensional F Y] (B : Form Y) (a b : X →ₗ[F] Y) :
    rk (pull B a - pull B b) ≤ 2 * rk (a - b) := by
  have he : pull B a - pull B b =
      (a - b).dualMap.comp (B.comp a) + b.dualMap.comp (B.comp (a - b)) := by
    ext x y
    simp [pull, LinearMap.dualMap_apply]
  rw [he]
  have h₁ := rk_comp_left (a - b).dualMap (B.comp a)
  rw [rk_dual] at h₁
  have h₂ := (rk_comp_right b.dualMap (B.comp (a - b))).trans (rk_comp_right _ _)
  exact (rk_add _ _).trans (by rw [two_mul]; exact Nat.add_le_add h₁ h₂)

end Ranks

section Blocks

theorem dim_blocks [Fintype ι] [FiniteDimensional F E] :
    finrank F (ι → E) = finrank F E * Fintype.card ι := by
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

def diagonal (B : ι → X →ₗ[F] Y) : (ι → X) →ₗ[F] (ι → Y) :=
  LinearMap.pi fun i => (B i).comp (LinearMap.proj i)

@[simp] theorem diagonal_apply (B : ι → X →ₗ[F] Y) (x : ι → X) (i : ι) :
    diagonal B x i = B i (x i) := rfl

variable [Fintype ι]

theorem rk_diagonal [FiniteDimensional F X] (B : ι → X →ₗ[F] Y) :
    rk (diagonal B) = ∑ i, rk (B i) := by
  let j : (∀ i, LinearMap.range (B i)) →ₗ[F] (ι → Y) :=
    LinearMap.pi fun i => (LinearMap.range (B i)).subtype.comp (LinearMap.proj i)
  have hj : Function.Injective j := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have he : LinearMap.range (diagonal B) = LinearMap.range j := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => (B i).rangeRestrict (x i), rfl⟩
    · rintro ⟨w, rfl⟩
      choose x hx using fun i => (w i).property
      exact ⟨x, funext hx⟩
  unfold rk
  rw [he, LinearMap.finrank_range_of_inj hj, Module.finrank_pi_fintype]

def assemble : (ι → Dual F E) →ₗ[F] Dual F (ι → E) :=
  ∑ i : ι, (LinearMap.proj (R := F) (φ := fun _ : ι => E) i).dualMap.comp
    (LinearMap.proj i)

@[simp] theorem assemble_apply (b : ι → Dual F E) (x : ι → E) :
    assemble b x = ∑ i, b i (x i) := by
  simp [assemble, LinearMap.sum_apply, LinearMap.dualMap_apply]

theorem assemble_injective : Function.Injective (assemble (ι := ι) (E := E)) := by
  intro b b' h
  funext i
  ext x
  have eval (b : ι → Dual F E) : assemble b (Pi.single i x) = b i x := by
    rw [assemble_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [← eval, h, eval]

def blocks (B : ι → Form E) : Form (ι → E) := assemble.comp (diagonal B)

@[simp] theorem blocks_apply (B : ι → Form E) (x y : ι → E) :
    blocks B x y = ∑ i, B i (x i) (y i) := by simp [blocks]

theorem rk_blocks [FiniteDimensional F E] (B : ι → Form E) :
    rk (blocks B) = ∑ i, rk (B i) := by
  rw [blocks, rk_comp_inj assemble_injective, rk_diagonal]

variable [DecidableEq ι]

abbrev mask (s : Finset ι) : (ι → E) →ₗ[F] (ι → E) := Block.mask s

omit [Fintype ι] in
@[simp] theorem mask_apply (s : Finset ι) (x : ι → E) (i : ι) :
    mask s x i = if i ∈ s then x i else 0 := Block.mask_apply s x i

@[simp] theorem rk_mask [FiniteDimensional F E] (s : Finset ι) :
    rk (mask (E := E) s) = finrank F E * s.card := by
  have h : (rk (mask (E := E) s) : ℝ) = (finrank F E : ℝ) * s.card :=
    Block.dim_coord (F := F) (E := E) s
  exact_mod_cast h

@[simp] theorem mask_univ : mask (E := E) (univ : Finset ι) = LinearMap.id := by
  ext; simp

omit [Fintype ι] in
theorem mask_subset {s t : Finset ι} (h : s ⊆ t) :
    (mask (E := E) s).comp (mask t) = mask s := by
  refine LinearMap.ext fun x => funext fun i => ?_
  by_cases hi : i ∈ s
  · simp [hi, h hi]
  · simp [hi]

theorem mask_split (s : Finset ι) :
    mask (E := E) s + mask sᶜ = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun i => ?_
  by_cases hi : i ∈ s <;> simp [hi]

def supp (v : ι → E) : Finset ι := univ.filter fun i => v i ≠ 0

omit [Module F E] [DecidableEq ι] in
@[simp] theorem mem_supp {v : ι → E} {i : ι} : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

@[simp] theorem supp_mask (s : Finset ι) (v : ι → E) :
    supp (mask s v) = supp v ∩ s := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

end Blocks

section Counting

variable [Fintype ι] [DecidableEq ι] [Fintype E] [FiniteDimensional F E]
  {c b : ℕ} {G : Finset Y}

theorem bits_le {i j : ℕ} (h : (2 : ℕ) ^ i ≤ 2 ^ j) : i ≤ j :=
  (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h

theorem support_count (H : Finset (ι → E))
    (h : ∀ v ∈ H, finrank F E * (supp v).card ≤ b) :
    H.card ≤ 2 ^ (b + Fintype.card ι) := by
  rw [pow_add, ← Fintype.card_finset, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := supp) (fun _ _ => mem_univ _)
  intro s _
  by_cases he : (H.filter fun v => supp v = s).Nonempty
  · obtain ⟨v, hv⟩ := he
    obtain ⟨hv', rfl⟩ := mem_filter.mp hv
    calc
      _ ≤ (univ : Finset (supp v → E)).card := by
        apply card_le_card_of_injOn (fun x i => x i.val) (fun _ _ => mem_univ _)
        intro x hx y hy hxy
        funext i
        by_cases hi : i ∈ supp v
        · exact congrFun hxy ⟨i, hi⟩
        · have hx' : i ∉ supp x := by rwa [(mem_filter.mp hx).2]
          have hy' : i ∉ supp y := by rwa [(mem_filter.mp hy).2]
          simp only [mem_supp, not_ne_iff] at hx' hy'
          exact hx'.trans hy'.symm
      _ = 2 ^ (finrank F E * (supp v).card) := by
        rw [card_univ, card_binary, dim_blocks, Fintype.card_coe]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (h v hv')
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem outputs_rank [Fintype Y] (hG : Dense c G) (f : Z →ₗ[F] Y)
    (B : Z →ₗ[F] (ι → E))
    (h : ∀ z, Difference G (f z) → finrank F E * (supp (B z)).card ≤ b) :
    rk B ≤ b + Fintype.card ι + c := by
  obtain ⟨H, he, hw⟩ := dense_outputs hG f B
  have hH : H.card ≤ 2 ^ (b + Fintype.card ι) := by
    apply support_count
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hw x hx
    exact h z hz
  apply bits_le
  rw [pow_add]
  exact he.trans (Nat.mul_le_mul_right _ hH)

/-- Freeze everything but the selected free anchors, and take the most
supported difference in a densest fiber. No rounding of the error is needed. -/
theorem difference_omissions [Fintype Y] (hG : Dense c G)
    (p : Y →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] Y) (hs : p.comp s = LinearMap.id)
    (J : Finset ι) :
    ∃ y, Difference G y ∧ s (p y) = y ∧ supp (p y) ⊆ J ∧
      finrank F E * J.card ≤ finrank F E * (supp (p y)).card + Fintype.card ι + c := by
  obtain ⟨H, he, hw⟩ := dense_outputs hG (s.comp (mask J)) (mask (E := E) J)
  rw [rk_mask] at he
  have hn : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, zero_mul] at he
    exact (Nat.pow_pos (by decide : 0 < 2) (n := finrank F E * J.card)).not_ge he
  obtain ⟨x, hx, hm⟩ := H.exists_max_image (fun x => finrank F E * (supp x).card) hn
  have hb := support_count H hm
  obtain ⟨z, hz, hz'⟩ := hw x hx
  have hs' : p (s (mask J z)) = mask J z := LinearMap.congr_fun hs _
  refine ⟨s (mask J z), hz, congrArg s hs', ?_, ?_⟩
  · rw [hs', supp_mask]
    exact inter_subset_right
  · rw [hs', hz']
    apply bits_le
    rw [pow_add]
    exact he.trans (Nat.mul_le_mul_right _ hb)

omit [FiniteDimensional F E] in
theorem box_bound (H : Finset (ι → E)) (T : Finset ι) (L : ι → Finset E)
    (hbox : ∀ v ∈ H, ∀ i ∈ T, v i ∈ L i)
    (hL : ∀ i ∈ T, (L i).card ^ 2 ≤ 2 ^ finrank F E) :
    H.card ^ 2 ≤ 2 ^ (finrank F E * T.card + 2 * finrank F E * Tᶜ.card) := by
  let W := fun i => if i ∈ T then L i else univ
  have hs : H ⊆ Fintype.piFinset W := by
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ T
    · simpa [W, hi] using hbox v hv i hi
    · simp [W, hi]
  calc
    _ ≤ (Fintype.piFinset W).card ^ 2 := Nat.pow_le_pow_left (card_le_card hs) _
    _ = (∏ i ∈ T, (W i).card ^ 2) * ∏ i ∈ Tᶜ, (W i).card ^ 2 := by
      rw [Fintype.card_piFinset, prod_mul_prod_compl, prod_pow]
    _ ≤ (∏ _i ∈ T, (2 : ℕ) ^ finrank F E) * ∏ _i ∈ Tᶜ, (2 : ℕ) ^ (2 * finrank F E) := by
      apply Nat.mul_le_mul
      · apply Finset.prod_le_prod (s := T)
        intro i hi
        simpa [W, hi] using hL i hi
      · apply Finset.prod_le_prod (s := Tᶜ)
        intro i hi
        simp [W, mem_compl.mp hi, card_binary, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [prod_const, prod_const, ← pow_mul, ← pow_mul, ← pow_add]

/-- Property 2 is used on a Cartesian *upper* bound for a largest exception
class. The second coefficient need not be a function of a single block. -/
theorem type_count {H : Finset (ι → E)} (hH : Dense c H)
    (M : Finset ι) (L : ι → Finset E)
    (hL : ∀ i ∈ M, (L i).card ^ 2 ≤ 2 ^ finrank F E)
    (hb : ∀ v ∈ H, finrank F E * (M.filter (fun i => v i ∉ L i)).card ≤ b) :
    finrank F E * M.card ≤ b + 2 * (Fintype.card ι + c) := by
  let bad := fun v : ι → E => M.filter (fun i => v i ∉ L i)
  have hn : H.Nonempty := by
    by_contra h
    simp [Dense, not_nonempty_iff_eq_empty.mp h] at hH
  obtain ⟨S, hS, hm⟩ := (H.image bad).exists_max_image
    (fun s => (H.filter fun v => bad v = s).card) (hn.image bad)
  let U := H.filter fun v => bad v = S
  have hu : H.card ≤ U.card * 2 ^ Fintype.card ι := by
    have h := Finset.card_le_mul_card_image (f := bad) H U.card hm
    rw [← Fintype.card_finset]
    exact h.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  let T := M \ S
  have ht : U.card ^ 2 ≤ 2 ^ (finrank F E * T.card + 2 * finrank F E * Tᶜ.card) := by
    apply box_bound U T L
    · intro v hv i hi
      obtain ⟨hi, hni⟩ := mem_sdiff.mp hi
      by_contra hn'
      apply hni
      rw [← (mem_filter.mp hv).2]
      exact mem_filter.mpr ⟨hi, hn'⟩
    · exact fun i hi => hL i (mem_sdiff.mp hi).1
  have he : (2 : ℕ) ^ (finrank F E * Fintype.card ι) ≤
      U.card * 2 ^ (Fintype.card ι + c) := by
    rw [pow_add, ← mul_assoc]
    rw [Dense, card_binary, dim_blocks] at hH
    exact hH.trans (Nat.mul_le_mul_right _ hu)
  have hsq := Nat.pow_le_pow_left he 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
  have hw := hsq.trans (Nat.mul_le_mul_right _ ht)
  rw [← pow_add] at hw
  have hw' := bits_le hw
  have htc : finrank F E * T.card + finrank F E * Tᶜ.card =
      finrank F E * Fintype.card ι := by rw [← Nat.mul_add, card_add_card_compl]
  obtain ⟨v, hv, hv'⟩ := mem_image.mp hS
  have hsub : S ⊆ M := hv' ▸ filter_subset _ _
  have hm' : finrank F E * T.card + finrank F E * S.card = finrank F E * M.card := by
    rw [← Nat.mul_add, show T.card + S.card = M.card by
      rw [show T = M \ S from rfl, card_sdiff_add_card, union_eq_left.mpr hsub]]
  have hb' := hb v hv
  change finrank F E * (bad v).card ≤ b at hb'
  rw [hv'] at hb'
  rw [Nat.mul_assoc 2] at hw'
  omega

end Counting

section Polar

abbrev Family (ι E : Type) [AddCommGroup E] [Module F E] := ι → E →ₗ[F] Form E

variable [Fintype ι]

def polar (D : Family ι E) (v : ι → E) : Form (ι → E) :=
  blocks fun i => D i (v i)

def pencil (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (y : Y) : Form X :=
  pull (polar D (p y)) a + pull (polar B (q y)) o

theorem pencil_apply (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (y : Y) (x z : X) :
    pencil D B a o p q y x z =
      (∑ i, D i (p y i) (a x i) (a z i)) + ∑ i, B i (q y i) (o x i) (o z i) := by
  simp [pencil, polar]

def cut [DecidableEq ι] (A : (ι → E) →ₗ[F] (ι → E)) (K J : Finset ι) : ℕ :=
  rk ((mask K).comp (A.comp (mask J)))

theorem cut_rows [DecidableEq ι] [FiniteDimensional F E]
    (A : (ι → E) →ₗ[F] (ι → E)) {I K : Finset ι}
    (h : I ⊆ K) (J : Finset ι) : cut A I J ≤ cut A K J := by
  unfold cut
  rw [← mask_subset h, LinearMap.comp_assoc]
  exact rk_comp_right _ _

theorem split_rank [DecidableEq ι] [FiniteDimensional F E]
    (A : (ι → E) →ₗ[F] (ι → E)) (I J : Finset ι) :
    rk ((mask I).comp A) ≤ cut A I J + cut A I Jᶜ := by
  have he : (mask I).comp A = (mask I).comp (A.comp (mask J)) +
      (mask I).comp (A.comp (mask Jᶜ)) := by
    rw [← LinearMap.comp_add, ← LinearMap.comp_add, mask_split, comp_id]
  rw [he]
  exact rk_add _ _

theorem polar_mask [DecidableEq ι] (D : Family ι E) (v : ι → E) :
    (polar D v).comp (mask (supp v)) = polar D v := by
  ext x y
  simp only [polar, comp_apply, blocks_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : v i = 0 <;> simp [h]

theorem polar_upper [DecidableEq ι] [FiniteDimensional F E] (D : Family ι E) (v : ι → E) :
    rk (polar D v) ≤ finrank F E * (supp v).card := by
  have h := rk_comp_right (polar D v) (mask (supp v))
  rwa [polar_mask, rk_mask] at h

theorem polar_lower [FiniteDimensional F E] {e m R : ℕ} (D : Family ι E)
    (hD : ∀ i v, v ≠ 0 → finrank F E ≤ rk (D i v) + e)
    (hm : Fintype.card ι ≤ m) (he : e * m ≤ R) (v : ι → E) :
    finrank F E * (supp v).card ≤ rk (polar D v) + R := by
  rw [polar, rk_blocks]
  calc
    _ = ∑ _i ∈ supp v, finrank F E := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ supp v, (rk (D i (v i)) + e) :=
      sum_le_sum fun i hi => hD _ _ (mem_supp.mp hi)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm _ e]
      exact Nat.add_le_add (sum_le_sum_of_subset (subset_univ _))
        ((Nat.mul_le_mul_left _ ((card_le_univ _).trans hm)).trans he)

theorem pencil_sub (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (u v : Y) :
    pencil D B a o p q (u - v) = pencil D B a o p q u - pencil D B a o p q v := by
  ext x z
  simp [pencil, polar, sum_sub_distrib]
  abel

theorem pull_pencil (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (y : Y) (s : Z →ₗ[F] X) :
    pull (pencil D B a o p q y) s = pencil D B (a.comp s) (o.comp s) p q y := by
  ext x z
  rfl

theorem polar_zero_columns (D : Family ι E) (v : ι → E) (a : X →ₗ[F] (ι → E))
    (f : Z →ₗ[F] X) (hz : ∀ z, ∀ i ∈ supp v, a (f z) i = 0) :
    (pull (polar D v) a).comp f = 0 := by
  ext z x
  simp only [comp_apply, pull_apply, polar, blocks_apply, LinearMap.zero_apply]
  apply sum_eq_zero
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · simp [hz z i (mem_supp.mpr hi)]

end Polar

section AnchoredCuts

variable [DecidableEq ι]

/-- All input directions with zero anchors on `J`, including the vertical
space and the anchors outside the changed set. No section is chosen. -/
def anchoredCut (a o : X →ₗ[F] (ι → E)) (K J : Finset ι) : ℕ :=
  rk (((mask K).comp o).domRestrict (ker ((mask J).comp a)))

def AlignedCuts (a o : X →ₗ[F] (ι → E)) (p q : Y →ₗ[F] (ι → E))
    (σ : Equiv.Perm ι) (R : ℕ) : Prop :=
  ∀ J : Finset ι, anchoredCut a o (J.image σ) J ≤ 2 ^ 19 * R ∧
    anchoredCut p q (J.image σ) J ≤ 2 ^ 21 * R

theorem mem_anchor_ker {a : X →ₗ[F] (ι → E)} {J : Finset ι} {x : X} :
    x ∈ ker ((mask J).comp a) ↔ ∀ i ∈ J, a x i = 0 := by
  simp [mem_ker, funext_iff]

variable [Fintype ι] [FiniteDimensional F E]

theorem le_anchoredCut (a o : X →ₗ[F] (ι → E)) (K J : Finset ι)
    (f : Z →ₗ[F] X) (hz : ∀ z, ∀ i ∈ J, a (f z) i = 0) :
    rk ((mask K).comp (o.comp f)) ≤ anchoredCut a o K J := by
  apply Submodule.finrank_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨f z, mem_anchor_ker.mpr (hz z)⟩, rfl⟩

theorem cut_le_anchoredCut {a : X →ₗ[F] (ι → E)} {s : (ι → E) →ₗ[F] X}
    (hs : a.comp s = LinearMap.id) (o : X →ₗ[F] (ι → E)) (K J : Finset ι) :
    cut (o.comp s) K Jᶜ ≤ anchoredCut a o K J := by
  apply le_anchoredCut a o K J (s.comp (mask Jᶜ))
  intro z i hi
  rw [comp_apply, ← comp_apply, hs]
  simp [hi]

theorem anchoredCut_le [FiniteDimensional F X] (a o : X →ₗ[F] (ι → E))
    (s : (ι → E) →ₗ[F] X) (K J : Finset ι) :
    anchoredCut a o K J ≤ cut (o.comp s) K Jᶜ + rk (o.comp (LinearMap.id - s.comp a)) := by
  let b := (ker ((mask J).comp a)).subtype
  have ha : (mask Jᶜ).comp (a.comp b) = a.comp b := by
    ext z i
    by_cases hi : i ∈ J
    · have hz : a (b z) i = 0 := mem_anchor_ker.mp z.prop i hi
      simp [hi, hz]
    · simp [hi]
  have he : (mask K).comp (o.comp b) =
      ((mask K).comp ((o.comp s).comp (mask Jᶜ))).comp (a.comp b) +
        (mask K).comp ((o.comp (LinearMap.id - s.comp a)).comp b) := by
    rw [LinearMap.comp_assoc (a.comp b) _ (mask K), LinearMap.comp_assoc (a.comp b) _ (o.comp s), ha]
    ext z i
    simp
  change rk ((mask K).comp (o.comp b)) ≤ _
  rw [he]
  exact (rk_add _ _).trans (Nat.add_le_add (rk_comp_left _ _)
    ((rk_comp_right _ _).trans (rk_comp_left _ _)))

theorem restrict_anchoredCut (a o : X →ₗ[F] (ι → E)) (U : Submodule F (ι → E))
    (K J : Finset ι) :
    anchoredCut a o K J ≤
      anchoredCut (a.coprod U.subtype) (o.comp (LinearMap.fst F X U)) K J := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨(x.val, 0), ?_⟩, rfl⟩
  simp [mem_ker]
  exact mem_ker.mp x.prop

end AnchoredCuts

/-- Full anchored projections with chosen sections. Neither `o` nor `q`
is required to be injective. The two lower bounds are just Property 1
summed over the supported blocks. -/
structure Full [Fintype ι] [Fintype Y] (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] X) (t : (ι → E) →ₗ[F] Y)
    (G : Finset Y) (R : ℕ) : Prop where
  ax : a.comp s = LinearMap.id
  ay : p.comp t = LinearMap.id
  size : Fintype.card ι ≤ R
  dense : Dense (2 * R) G
  first : ∀ v, finrank F E * (supp v).card ≤ rk (polar D v) + R
  second : ∀ v, finrank F E * (supp v).card ≤ rk (polar B v) + R
  low : ∀ y, Difference G y → rk (pencil D B a o p q y) ≤ 6 * R

namespace Full

variable [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype E] [FiniteDimensional F E]
  {D B : Family ι E} {a o : X →ₗ[F] (ι → E)} {p q : Y →ₗ[F] (ι → E)}
  {s : (ι → E) →ₗ[F] X} {t : (ι → E) →ₗ[F] Y} {G : Finset Y} {R : ℕ}
  (H : Full D B a o p q s t G R)

include H

theorem witness (J : Finset ι) :
    ∃ y, Difference G y ∧ t (p y) = y ∧ supp (p y) ⊆ J ∧
      finrank F E * J.card ≤ finrank F E * (supp (p y)).card + 3 * R := by
  obtain ⟨y, hy, ht, hj, he⟩ := difference_omissions H.dense p t H.ay J
  exact ⟨y, hy, ht, hj, by have := H.size; omega⟩

variable [FiniteDimensional F X]

/-- Bootstrap using the full set, before *any* comparison of the supports. -/
theorem first_deficiency :
    finrank F E * Fintype.card ι ≤ rk (o.comp s) + 10 * R := by
  obtain ⟨y, hy, _, _, hs⟩ := H.witness univ
  rw [card_univ] at hs
  have hr := (rk_pull _ s).trans (H.low y hy)
  rw [pull_pencil, H.ax, pencil] at hr
  have hi : pull (polar D (p y)) (LinearMap.id : (ι → E) →ₗ[F] (ι → E)) =
      polar D (p y) := by ext; rfl
  rw [hi] at hr
  have h₁ := H.first (p y)
  have h₂ := rk_le_add (polar D (p y)) (pull (polar B (q y)) (o.comp s))
  have h₃ := rk_pull_map (polar B (q y)) (o.comp s)
  omega

theorem row_deficiency : finrank F (ι → E) ≤ rk o + 10 * R := by
  rw [dim_blocks]
  exact H.first_deficiency.trans (Nat.add_le_add_right (rk_comp_left o s) _)

theorem second_pull_loss (v : ι → E) :
    finrank F E * (supp v).card ≤ rk (pull (polar B v) o) + 21 * R := by
  have := H.second v
  have := rk_pull_loss (polar B v) o H.row_deficiency
  omega

theorem support_discrepancy {y : Y} (hy : Difference G y) :
    finrank F E * (supp (p y)).card ≤ finrank F E * (supp (q y)).card + 7 * R ∧
    finrank F E * (supp (q y)).card ≤ finrank F E * (supp (p y)).card + 27 * R := by
  have ha : finrank F (ι → E) ≤ rk a + 0 := by
    have h := rk_comp_left a s
    rwa [H.ax, rk_id, ← Nat.add_zero (rk a)] at h
  have hu := (rk_pull (polar B (q y)) o).trans (polar_upper _ _)
  have hv := (rk_pull (polar D (p y)) a).trans (polar_upper _ _)
  have hb := H.second_pull_loss (q y)
  have h₁ := H.first (p y)
  have h₂ := rk_pull_loss (polar D (p y)) a ha
  have h₃ := H.low y hy
  unfold pencil at h₃
  have h₄ := rk_le_add (pull (polar D (p y)) a) (pull (polar B (q y)) o)
  have h₅ := rk_le_add (pull (polar B (q y)) o) (pull (polar D (p y)) a)
  rw [add_comm (pull (polar B (q y)) o)] at h₅
  omega

/-- Equation (8). Restrict only the columns by `f`, keeping *all* rows.
In particular `f` can include the entire kernel of the anchor map. -/
theorem extra_columns [FiniteDimensional F Z] {y : Y} (hy : Difference G y) (f : Z →ₗ[F] X)
    (hz : ∀ z, ∀ i ∈ supp (p y), a (f z) i = 0) :
    rk ((mask (supp (q y))).comp (o.comp f)) ≤ 17 * R := by
  let M := mask (E := E) (supp (q y))
  let L := polar B (q y)
  have hm : L.comp M = L := polar_mask _ _
  have he : (o.dualMap.comp L).comp (M.comp (o.comp f)) =
      (pencil D B a o p q y).comp f := by
    rw [pencil, add_comp, polar_zero_columns D (p y) a f hz, zero_add]
    change (o.dualMap.comp (L.comp M)).comp (o.comp f) =
      (o.dualMap.comp L).comp (o.comp f)
    rw [hm]
  have hcol := (rk_comp_left _ f).trans (H.low y hy)
  have hl := rk_loss (range_comp_le_range (o.comp f) M) (o.dualMap.comp L)
  rw [he, LinearMap.comp_assoc M L o.dualMap, hm] at hl
  have hdual := sylvester o.dualMap L
  rw [rk_dual, Subspace.dual_finrank_eq] at hdual
  have hm' : rk M ≤ rk L + R := by unfold M; rw [rk_mask]; exact H.second _
  have ho := H.row_deficiency
  change rk (M.comp (o.comp f)) ≤ _
  omega

theorem equation_eight {y : Y} (hy : Difference G y) :
    anchoredCut a o (supp (q y)) (supp (p y)) ≤ 17 * R :=
  H.extra_columns hy (ker ((mask (supp (p y))).comp a)).subtype
    (fun z => mem_anchor_ker.mp z.prop)

theorem cut_witness (J : Finset ι) :
    ∃ K : Finset ι,
      finrank F E * J.card ≤ finrank F E * K.card + 30 * R ∧
      finrank F E * K.card ≤ finrank F E * J.card + 30 * R ∧
      cut (o.comp s) K Jᶜ ≤ 17 * R := by
  obtain ⟨y, hy, _, hj, he⟩ := H.witness J
  obtain ⟨hp, hq⟩ := H.support_discrepancy hy
  have hcard := Nat.mul_le_mul_left (finrank F E) (card_le_card hj)
  refine ⟨supp (q y), by omega, by omega, ?_⟩
  refine le_trans ?_ (H.equation_eight hy)
  apply le_anchoredCut a o _ _ (s.comp (mask Jᶜ))
  intro z i hi
  rw [comp_apply, ← comp_apply, H.ax]
  simp [hj hi]

theorem first_extra [FiniteDimensional F Z] (f : Z →ₗ[F] X) (hf : ∀ z, a (f z) = 0) :
    rk (o.comp f) ≤ 47 * R := by
  obtain ⟨y, hy, _, _, he⟩ := H.witness univ
  rw [card_univ] at he
  let K := supp (q y)
  have hd := (H.support_discrepancy hy).1
  change _ ≤ finrank F E * K.card + _ at hd
  have hk : finrank F E * K.card + finrank F E * Kᶜ.card =
      finrank F E * Fintype.card ι := by rw [← Nat.mul_add, card_add_card_compl]
  have hz := H.extra_columns hy f (fun z i _ => by simp [hf z])
  have hx := rk_comp_left (mask Kᶜ) (o.comp f)
  rw [rk_mask] at hx
  have hr := rk_add ((mask K).comp (o.comp f)) ((mask Kᶜ).comp (o.comp f))
  rw [← add_comp, mask_split, id_comp] at hr
  change rk ((mask K).comp (o.comp f)) ≤ _ at hz
  omega

variable {σ : Equiv.Perm ι}

/-- Use the cuts of the original matrix, *before* diagonal completion. -/
theorem second_support
    (aligned : ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 19 * R)
    (J : Finset ι) {y : Y} (hy : Difference G y) (hz : ∀ i ∈ J, p y i = 0) :
    finrank F E * (supp (q y) ∩ J.image σ).card ≤ 2 ^ 20 * R := by
  let I := supp (q y) ∩ J.image σ
  have hc : cut (o.comp s) (supp (q y)) J ≤ 17 * R := by
    apply H.extra_columns hy (s.comp (mask J))
    intro z i hi
    have hn : i ∉ J := fun h => mem_supp.mp hi (hz i h)
    rw [comp_apply, ← comp_apply, H.ax]
    simp [hn]
  have hl : cut (o.comp s) I J ≤ 17 * R :=
    (cut_rows _ inter_subset_left _).trans hc
  have hr : cut (o.comp s) I Jᶜ ≤ 2 ^ 19 * R :=
    (cut_rows _ inter_subset_right _).trans (aligned J)
  have hs := split_rank (o.comp s) I J
  have he := sylvester (mask I) (o.comp s)
  rw [rk_mask, dim_blocks] at he
  have hd := H.first_deficiency
  change finrank F E * I.card ≤ _
  omega

theorem second_columns
    (aligned : ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 19 * R)
    (J : Finset ι) (f : Z →ₗ[F] Y) (hz : ∀ z, ∀ i ∈ J, p (f z) i = 0) :
    rk ((mask (J.image σ)).comp (q.comp f)) ≤ 2 ^ 21 * R := by
  have h := outputs_rank (b := 2 ^ 20 * R) H.dense f ((mask (J.image σ)).comp (q.comp f))
    (fun z hy => by
      rw [comp_apply, comp_apply, supp_mask]
      exact H.second_support aligned J hy (hz z))
  have := H.size
  omega

theorem second_cuts
    (aligned : ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 19 * R)
    (J : Finset ι) : cut (q.comp t) (J.image σ) Jᶜ ≤ 2 ^ 21 * R := by
  apply H.second_columns aligned J (t.comp (mask Jᶜ))
  intro z i hi
  rw [comp_apply, ← comp_apply, H.ay]
  simp [hi]

theorem second_extra
    (aligned : ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 19 * R)
    (f : Z →ₗ[F] Y) (hf : ∀ z, p (f z) = 0) : rk (q.comp f) ≤ 2 ^ 21 * R := by
  have he : (univ : Finset ι).image σ = univ := by
    ext i
    simp
  have h := H.second_columns aligned univ f (fun z i _ => by simp [hf z])
  rwa [he, mask_univ, id_comp] at h

/-- Freeze a coset of the kernel of the second square. This simultaneously
fixes the other parameters *and* the output, avoiding a second density loss. -/
theorem second_deficiency :
    finrank F E * Fintype.card ι ≤ rk (q.comp t) + 30 * R := by
  let V := ker (q.comp t)
  have hb : ∀ z : V, Difference G ((t.comp V.subtype) z) →
      finrank F E * (supp (V.subtype z)).card ≤ 27 * R := by
    intro z hy
    have hp : p ((t.comp V.subtype) z) = V.subtype z := by
      rw [comp_apply, ← comp_apply, H.ay]; rfl
    have hq : q ((t.comp V.subtype) z) = 0 := z.property
    have h := (H.support_discrepancy hy).1
    rw [hp, hq, show supp (0 : ι → E) = ∅ by ext; simp] at h
    simp only [card_empty, Nat.mul_zero, zero_add] at h
    omega
  have hk := outputs_rank H.dense (t.comp V.subtype) V.subtype hb
  rw [rk_inj V.injective_subtype] at hk
  have hr : rk (q.comp t) + finrank F V = finrank F (ι → E) :=
    (q.comp t).finrank_range_add_finrank_ker
  rw [dim_blocks] at hr
  have := H.size
  omega

end Full

section Extension

def ports {κ : Type} (j : ι ↪ κ) (a : X →ₗ[F] (κ → E)) : X →ₗ[F] (ι → E) :=
  (LinearMap.funLeft F E j).comp a

@[simp] theorem ports_apply {κ : Type} (j : ι ↪ κ) (a : X →ₗ[F] (κ → E)) (x : X) (i : ι) :
    ports j a x i = a x (j i) := rfl

variable [Fintype ι] [FiniteDimensional F E]

/-- Restricting the output to the changed ports does not increase absolute
row deficiency. The input is still the entire direction space. -/
theorem project_anchors {κ : Type} [Fintype κ] [FiniteDimensional F X]
    (j : ι ↪ κ) (a : X →ₗ[F] (κ → E)) {R : ℕ}
    (ha : finrank F E * Fintype.card κ ≤ rk a + R) :
    finrank F E * Fintype.card ι ≤ rk (ports j a) + R := by
  have hp : rk (LinearMap.funLeft F E j) = finrank F E * Fintype.card ι := by
    rw [rk, range_eq_top.mpr (LinearMap.funLeft_surjective_of_injective F E j j.injective),
      finrank_top, dim_blocks]
  have h := sylvester (LinearMap.funLeft F E j) a
  rw [hp, dim_blocks] at h
  unfold ports
  omega

/-- Add precisely the missing anchor directions with zero other coordinates. -/
theorem anchor_extension (a : X →ₗ[F] (ι → E)) {R : ℕ}
    (ha : finrank F E * Fintype.card ι ≤ rk a + R) :
    ∃ U : Submodule F (ι → E), finrank F U ≤ R ∧
      ∃ s : (ι → E) →ₗ[F] X × U, (a.coprod U.subtype).comp s = LinearMap.id := by
  obtain ⟨U, hU⟩ := (LinearMap.range a).exists_isCompl
  have hu := Submodule.finrank_add_eq_of_isCompl hU
  rw [dim_blocks] at hu
  unfold rk at ha
  refine ⟨U, by omega, (a.coprod U.subtype).exists_rightInverse_of_surjective ?_⟩
  rw [range_coprod, Submodule.range_subtype, hU.codisjoint.eq_top]

variable {G : Finset Y} {R m e : ℕ}

omit [FiniteDimensional F E] in
theorem extend_density_real [DecidableEq ι] [Fintype E] [Fintype Y]
    (V : Submodule F (ι → E)) {r : ℝ} (hv : (finrank F V : ℝ) ≤ r)
    (hg : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-r) ≤ G.card) :
    (Fintype.card (Y × V) : ℝ) * (2 : ℝ) ^ (-(2 * r)) ≤
      (G.image (LinearMap.inl F Y V)).card := by
  rw [Fintype.card_prod, card_image_of_injective _ LinearMap.inl_injective,
    card_binary (X := V), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hg
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hv])

omit [FiniteDimensional F E] in
theorem extend_density [DecidableEq ι] [Fintype E] [Fintype Y]
    (V : Submodule F (ι → E)) (hv : finrank F V ≤ R)
    (hg : Dense R G) : Dense (2 * R) (G.image (LinearMap.inl F Y V)) := by
  rw [dense_iff, Nat.cast_mul, Nat.cast_ofNat]
  exact extend_density_real V (by exact_mod_cast hv) (dense_iff.mp hg)

variable [FiniteDimensional F X]

theorem extend_rank (D B : Family ι E) (a o : X →ₗ[F] (ι → E))
    (p q : Y →ₗ[F] (ι → E)) (U V : Submodule F (ι → E)) (hu : finrank F U ≤ R)
    (y : Y) (hy : rk (pencil D B a o p q y) ≤ R) :
    rk (pencil D B (a.coprod U.subtype) (o.comp (LinearMap.fst F X U))
      (p.coprod V.subtype) (q.comp (LinearMap.fst F Y V)) (LinearMap.inl F Y V y)) ≤
      3 * R := by
  let L := pencil D B (a.coprod U.subtype) (o.comp (LinearMap.fst F X U))
    (p.coprod V.subtype) (q.comp (LinearMap.fst F Y V)) (LinearMap.inl F Y V y)
  have he : pull L (LinearMap.inl F X U) = pencil D B a o p q y := by
    ext x z
    simp [L, pencil, LinearMap.inl_apply]
  have hi : finrank F (X × U) ≤ rk (LinearMap.inl F X U) + R := by
    rw [Module.finrank_prod, rk_inj LinearMap.inl_injective]
    omega
  have hr := rk_pull_loss L (LinearMap.inl F X U) hi
  rw [he] at hr
  change rk L ≤ _
  omega

theorem extend_difference_rank [DecidableEq ι]
    {D B : Family ι E} {a o : X →ₗ[F] (ι → E)} {p q : Y →ₗ[F] (ι → E)}
    (U V : Submodule F (ι → E)) (hu : finrank F U ≤ R)
    (h₆ : ∀ y ∈ G, rk (pencil D B a o p q y) ≤ R)
    (y : Y × V) (hy : Difference (G.image (LinearMap.inl F Y V)) y) :
    rk (pencil D B (a.coprod U.subtype) (o.comp (LinearMap.fst F X U))
      (p.coprod V.subtype) (q.comp (LinearMap.fst F Y V)) y) ≤ 6 * R := by
  obtain ⟨_, ⟨x, hx, z, hz, rfl⟩, rfl⟩ := (difference_image G (LinearMap.inl F Y V)).mp hy
  rw [map_sub, pencil_sub]
  exact (rk_sub _ _).trans <| (Nat.add_le_add
    (extend_rank D B a o p q U V hu x (h₆ x hx))
    (extend_rank D B a o p q U V hu z (h₆ z hz))).trans (by omega)

theorem extend_full [DecidableEq ι] [Fintype E] [Fintype Y]
    {D B : Family ι E} {a o : X →ₗ[F] (ι → E)}
    {p q : Y →ₗ[F] (ι → E)}
    (hD : ∀ i v, v ≠ 0 → finrank F E ≤ rk (D i v) + e)
    (hB : ∀ i v, v ≠ 0 → finrank F E ≤ rk (B i v) + e)
    (hm : Fintype.card ι ≤ m) (hr : m ≤ R) (he : e * m ≤ R)
    (hG : Dense R G) (h₆ : ∀ y ∈ G, rk (pencil D B a o p q y) ≤ R)
    {U V : Submodule F (ι → E)} (hu : finrank F U ≤ R) (hv : finrank F V ≤ R)
    {s : (ι → E) →ₗ[F] X × U} {t : (ι → E) →ₗ[F] Y × V}
    (hs : (a.coprod U.subtype).comp s = LinearMap.id)
    (ht : (p.coprod V.subtype).comp t = LinearMap.id) :
    Full D B (a.coprod U.subtype) (o.comp (LinearMap.fst F X U))
      (p.coprod V.subtype) (q.comp (LinearMap.fst F Y V)) s t
      (G.image (LinearMap.inl F Y V)) R :=
  ⟨hs, ht, hm.trans hr, extend_density V hv hG,
    polar_lower D hD hm he, polar_lower B hB hm he, extend_difference_rank U V hu h₆⟩

end Extension

section Routing

def reorder (σ : Equiv.Perm ι) : (ι → E) →ₗ[F] (ι → E) :=
  LinearMap.pi fun i => LinearMap.proj (σ i)

@[simp] theorem reorder_apply (σ : Equiv.Perm ι) (x : ι → E) (i : ι) :
    reorder σ x i = x (σ i) := rfl

theorem reorder_injective (σ : Equiv.Perm ι) :
    Function.Injective (reorder (E := E) σ) := by
  intro x y h
  funext i
  simpa using congrFun h (σ.symm i)

theorem cut_reorder [Fintype ι] [DecidableEq ι] (A : (ι → E) →ₗ[F] (ι → E))
    (σ : Equiv.Perm ι) (J : Finset ι) :
    cut ((reorder σ).comp A) J Jᶜ = cut A (J.image σ) Jᶜ := by
  have he : (mask J).comp (((reorder σ).comp A).comp (mask Jᶜ)) =
      (reorder σ).comp ((mask (J.image σ)).comp (A.comp (mask Jᶜ))) := by
    ext x i
    simp [mem_image, σ.injective.eq_iff]
  rw [cut, he, rk_comp_inj (reorder_injective σ)]
  rfl

def route (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :=
  (reorder σ.symm).comp (diag T)

@[simp] theorem route_apply (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) (x : ι → E) (i : ι) :
    route σ T x (σ i) = T i (x i) := by simp [route]

/-- Equation (7), in source order. -/
def discrepancy (a o : X →ₗ[F] (ι → E)) (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :=
  (reorder σ).comp o - (diag T).comp a

theorem discrepancy_apply (a o : X →ₗ[F] (ι → E)) (σ : Equiv.Perm ι)
    (T : ι → E ≃ₗ[F] E) (x : X) (i : ι) :
    discrepancy a o σ T x i = o x (σ i) + T i (a x i) := by
  simp [discrepancy, ZModModule.sub_eq_add]

theorem restrict_discrepancy [Fintype ι] [FiniteDimensional F E] [FiniteDimensional F X]
    (a o : X →ₗ[F] (ι → E)) (U : Submodule F (ι → E))
    (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :
    rk (discrepancy a o σ T) ≤
      rk (discrepancy (a.coprod U.subtype) (o.comp (LinearMap.fst F X U)) σ T) := by
  have he : (discrepancy (a.coprod U.subtype) (o.comp (LinearMap.fst F X U)) σ T).comp
      (LinearMap.inl F X U) = discrepancy a o σ T := by
    ext x i
    simp [discrepancy_apply]
  rw [← he]
  exact rk_comp_left _ _

theorem square_error [FiniteDimensional F X] (a o : X →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] X)
    (hs : a.comp s = LinearMap.id) (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :
    rk (o.comp s - route σ T) ≤ rk (discrepancy a o σ T) := by
  have he : (reorder σ).comp (o.comp s - route σ T) = (discrepancy a o σ T).comp s := by
    refine LinearMap.ext fun x => funext fun i => ?_
    have hx : a (s x) = x := LinearMap.congr_fun hs x
    simp [discrepancy, hx]
  rw [← rk_comp_inj (reorder_injective σ) (o.comp s - route σ T), he]
  exact rk_comp_left _ _

theorem total_error [Fintype ι] [FiniteDimensional F E] [FiniteDimensional F X]
    (a o : X →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] X)
    (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :
    rk (discrepancy a o σ T) ≤ rk ((reorder σ).comp (o.comp s) - diag T) +
      rk (o.comp (LinearMap.id - s.comp a)) := by
  have he : discrepancy a o σ T =
      ((reorder σ).comp (o.comp s) - diag T).comp a +
      (reorder σ).comp (o.comp (LinearMap.id - s.comp a)) := by
    ext x i
    simp [discrepancy]
  rw [he]
  exact (rk_add _ _).trans (Nat.add_le_add (rk_comp_left _ _) (rk_comp_right _ _))

theorem vertical (a : X →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] X)
    (hs : a.comp s = LinearMap.id) (x : X) :
    a ((LinearMap.id - s.comp a : X →ₗ[F] X) x) = 0 := by
  have hx : a (s (a x)) = a x := LinearMap.congr_fun hs (a x)
  simp [hx]

end Routing

section Matching

variable [Fintype ι]

def near [Fintype E] (D B : E →ₗ[F] Form E) (T : E ≃ₗ[F] E) : Finset E :=
  univ.filter fun v => ∃ w, 10 * rk (D v + pull (B w) T.toLinearMap) ≤ finrank F E

theorem routed_blocks (D B : Family ι E) (v w : ι → E) (σ : Equiv.Perm ι)
    (T : ι → E ≃ₗ[F] E) :
    blocks (fun i => D i (v i) + pull (B (σ i) (w (σ i))) (T i).toLinearMap) =
      polar D v + pull (polar B w) (route σ T) := by
  refine LinearMap.ext fun x => LinearMap.ext fun z => ?_
  simp only [blocks_apply, LinearMap.add_apply, pull_apply, polar, sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun i => by simp)

theorem routed_rank [FiniteDimensional F E] (D B : Family ι E) (v w : ι → E)
    (A : (ι → E) →ₗ[F] (ι → E)) (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) :
    (∑ i, rk (D i (v i) + pull (B (σ i) (w (σ i))) (T i).toLinearMap)) ≤
      rk (polar D v + pull (polar B w) A) + 2 * rk (A - route σ T) := by
  rw [← rk_blocks, routed_blocks]
  have he : polar D v + pull (polar B w) (route σ T) =
      (polar D v + pull (polar B w) A) -
        (pull (polar B w) A - pull (polar B w) (route σ T)) := by abel
  rw [he]
  exact (rk_sub _ _).trans (Nat.add_le_add_left (rk_pull_change _ _ _) _)

theorem exceptions [Fintype E] (D B : Family ι E) (v w : ι → E)
    (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) (M : Finset ι) :
    finrank F E * (M.filter (fun i => v i ∉ near (D i) (B (σ i)) (T i))).card ≤
      10 * ∑ i, rk (D i (v i) + pull (B (σ i) (w (σ i))) (T i).toLinearMap) := by
  let L := M.filter fun i => v i ∉ near (D i) (B (σ i)) (T i)
  let r := fun i => rk (D i (v i) + pull (B (σ i) (w (σ i))) (T i).toLinearMap)
  calc
    _ = ∑ _i ∈ L, finrank F E := by simp [L, Nat.mul_comm]
    _ ≤ ∑ i ∈ L, 10 * r i := by
      apply sum_le_sum
      intro i hi
      by_contra! h
      exact (mem_filter.mp hi).2 (mem_filter.mpr ⟨mem_univ _, w (σ i), h.le⟩)
    _ ≤ ∑ i, 10 * r i := sum_le_sum_of_subset (subset_univ _)
    _ = _ := (Finset.mul_sum _ _ _).symm

variable [DecidableEq ι] [Fintype Y] [Fintype E] [FiniteDimensional F E] [FiniteDimensional F X]
  {D B : Family ι E} {a o : X →ₗ[F] (ι → E)}
  {p q : Y →ₗ[F] (ι → E)} {s : (ι → E) →ₗ[F] X} {t : (ι → E) →ₗ[F] Y}
  {G : Finset Y} {R : ℕ}

/-- The invertible block changes are fixed outside the fiber quantifier.
Only the exceptional positions, not the permutation, vary with the vector. -/
theorem Full.type_matching (H : Full D B a o p q s t G R)
    (σ : Equiv.Perm ι) (T : ι → E ≃ₗ[F] E) (M : Finset ι)
    (h₂ : ∀ i ∈ M, (near (D i) (B (σ i)) (T i)).card ^ 2 ≤ 2 ^ finrank F E) :
    finrank F E * M.card ≤ 10 * (6 * R + 2 * rk (discrepancy a o σ T)) +
      2 * (Fintype.card ι + 2 * R) := by
  obtain ⟨V, hv, y₀, hy₀, hy⟩ := dense_fiber H.dense t
  apply type_count hv M (fun i => near (D i) (B (σ i)) (T i)) h₂
  intro v h
  have hd : Difference G (t v) := ⟨_, hy v h, y₀, hy₀, by simp⟩
  have hr := (rk_pull _ s).trans (H.low _ hd)
  have ht : p (t v) = v := LinearMap.congr_fun H.ay v
  rw [pull_pencil, H.ax, pencil, ht] at hr
  have hl : rk (polar D v + pull (polar B (q (t v))) (o.comp s)) ≤ 6 * R := hr
  refine (exceptions D B v (q (t v)) σ T M).trans (Nat.mul_le_mul_left 10 ?_)
  exact (routed_rank D B v _ (o.comp s) σ T).trans
    (Nat.add_le_add hl (Nat.mul_le_mul_left _ (square_error a o s H.ax σ T)))

end Matching

section Completion

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional F E] [FiniteDimensional F X]

def budget (R d m : ℕ) := Real.sqrt ((R : ℝ) * d * m)

theorem le_budget {R d m : ℕ} (h : R ≤ d * m) : (R : ℝ) ≤ budget R d m := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem repair_budget {R d m : ℕ} (h : R ≤ d * m) :
    9 * Real.sqrt (2 ^ 21 * (R : ℝ) * d * m) + 2 ^ 21 * R ≤
      2 ^ 22 * budget R d m := by
  have hs : Real.sqrt (2 ^ 21 * (R : ℝ) * d * m) ≤ 2 ^ 11 * budget R d m := by
    unfold budget
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = 2 ^ 21 * ((R : ℝ) * d * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [le_budget h, hs, Nat.cast_nonneg (α := ℝ) R]

theorem complete_aligned
    (a o : X →ₗ[F] (ι → E)) (s : (ι → E) →ₗ[F] X)
    (σ : Equiv.Perm ι) {R m : ℕ} (hm : Fintype.card ι ≤ m) (hr : R ≤ finrank F E * m)
    (hd : finrank F E * Fintype.card ι ≤ rk (o.comp s) + 2 ^ 21 * R)
    (hc : ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 21 * R)
    (hx : rk (o.comp (LinearMap.id - s.comp a)) ≤ 2 ^ 21 * R) :
    ∃ T : ι → E ≃ₗ[F] E, (rk (discrepancy a o σ T) : ℝ) ≤
      2 ^ 22 * budget R (finrank F E) m := by
  let A := (reorder σ).comp (o.comp s)
  have hdef : (finrank F E : ℝ) * Fintype.card ι ≤ rk A + 2 ^ 21 * (R : ℝ) := by
    dsimp only [A]
    rw [rk_comp_inj (reorder_injective σ)]
    exact_mod_cast hd
  have hcuts : ∀ J, (cut A J Jᶜ : ℝ) ≤ 2 ^ 21 * (R : ℝ) := by
    intro J
    rw [show cut A J Jᶜ = _ from cut_reorder _ _ _]
    exact_mod_cast hc J
  obtain ⟨T, hT⟩ := Block.diagonal_approx A (r := 2 ^ 21 * (R : ℝ))
    (by positivity) hm hdef hcuts
  refine ⟨T, ?_⟩
  have hu : rk (discrepancy a o σ T) ≤ rk (A - diag T) + 2 ^ 21 * R :=
    (total_error a o s σ T).trans (Nat.add_le_add_left hx _)
  calc
    _ ≤ (rk (A - diag T) : ℝ) + 2 ^ 21 * R := by exact_mod_cast hu
    _ ≤ _ := (add_le_add_left hT _).trans (repair_budget hr)

variable [Fintype E] [Fintype Y] {D B : Family ι E}
  {a o : X →ₗ[F] (ι → E)} {p q : Y →ₗ[F] (ι → E)}
  {s : (ι → E) →ₗ[F] X} {t : (ι → E) →ₗ[F] Y} {G : Finset Y} {R m : ℕ}

/-- Keep the unrounded `30 * R` witness allowance in (5). This leaves
room for the first vertical columns within `2^19 * R` as well. -/
theorem Full.precompletion (H : Full D B a o p q s t G R) :
    ∃ σ : Equiv.Perm ι, AlignedCuts a o p q σ R := by
  choose K hK using H.cut_witness
  have hd : (finrank F E : ℝ) * Fintype.card ι ≤ rk (o.comp s) + 30 * (R : ℝ) := by
    exact_mod_cast (show finrank F E * Fintype.card ι ≤ rk (o.comp s) + 30 * R by
      have := H.first_deficiency
      omega)
  have hk : ∀ J, |(finrank F E : ℝ) * (K J).card - (finrank F E : ℝ) * J.card| ≤
      30 * (R : ℝ) := by
    intro J
    have h₁ : (finrank F E : ℝ) * J.card ≤ (finrank F E : ℝ) * (K J).card + 30 * R := by
      exact_mod_cast (hK J).1
    have h₂ : (finrank F E : ℝ) * (K J).card ≤ (finrank F E : ℝ) * J.card + 30 * R := by
      exact_mod_cast (hK J).2.1
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) R]
  have hc : ∀ J, (cut (o.comp s) (K J) Jᶜ : ℝ) ≤ 30 * (R : ℝ) := by
    intro J
    exact_mod_cast ((hK J).2.2.trans (Nat.mul_le_mul_right R (by decide : 17 ≤ 30)))
  obtain ⟨σ, hσ⟩ := Block.round_cuts (o.comp s) K (r := 30 * (R : ℝ))
    (by positivity) hd hk hc
  have hx := H.first_extra _ (vertical a s H.ax)
  have first (J : Finset ι) : anchoredCut a o (J.image σ) J ≤ 2 ^ 19 * R := by
    have h : Block.cutRank (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 14 * (30 * R) := by
      exact_mod_cast hσ J
    change cut (o.comp s) (J.image σ) Jᶜ ≤ _ at h
    exact (anchoredCut_le a o s _ _).trans (by omega)
  have aligned := fun J => (cut_le_anchoredCut H.ax o _ _).trans (first J)
  refine ⟨σ, fun J => ⟨first J, ?_⟩⟩
  exact H.second_columns aligned J (ker ((mask J).comp p)).subtype
    (fun z => mem_anchor_ker.mp z.prop)

theorem Full.aligned (H : Full D B a o p q s t G R) :
    ∃ σ : Equiv.Perm ι, ∀ J : Finset ι, cut (o.comp s) (J.image σ) Jᶜ ≤ 2 ^ 19 * R := by
  obtain ⟨σ, hσ⟩ := H.precompletion
  exact ⟨σ, fun J => (cut_le_anchoredCut H.ax o _ _).trans (hσ J).1⟩

theorem Full.complete [FiniteDimensional F Y] (H : Full D B a o p q s t G R)
    (hm : Fintype.card ι ≤ m) (hr : R ≤ finrank F E * m)
    {σ : Equiv.Perm ι} (hσ : AlignedCuts a o p q σ R) :
    ∃ T U : ι → E ≃ₗ[F] E,
      (rk (discrepancy a o σ T) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (rk (discrepancy p q σ U) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m := by
  have aligned := fun J => (cut_le_anchoredCut H.ax o _ _).trans (hσ J).1
  have cx := H.first_extra _ (vertical a s H.ax)
  have cy := H.second_extra aligned _ (vertical p t H.ay)
  have dx := H.first_deficiency
  have dy := H.second_deficiency
  obtain ⟨T, hT⟩ := complete_aligned a o s σ hm hr (by omega)
    (fun J => by have := aligned J; omega) (by omega)
  obtain ⟨U, hU⟩ := complete_aligned p q t σ hm hr (by omega)
    (fun J => (cut_le_anchoredCut H.ay q _ _).trans (hσ J).2) cy
  exact ⟨T, U, hT, hU⟩

theorem Full.both [FiniteDimensional F Y] (H : Full D B a o p q s t G R)
    (hm : Fintype.card ι ≤ m) (hr : R ≤ finrank F E * m) :
    ∃ (σ : Equiv.Perm ι) (T U : ι → E ≃ₗ[F] E),
      (rk (discrepancy a o σ T) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (rk (discrepancy p q σ U) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m := by
  obtain ⟨σ, hσ⟩ := H.precompletion
  exact ⟨σ, H.complete hm hr hσ⟩

theorem type_budget {k l d n : ℕ} (hsize : k ≤ R) (hr : R ≤ d * m)
    (hx : (n : ℝ) ≤ 2 ^ 22 * budget R d m)
    (h : d * l ≤ 10 * (6 * R + 2 * n) + 2 * (k + 2 * R)) :
    (d : ℝ) * l ≤ 2 ^ 30 * budget R d m := by
  have hs : (k : ℝ) ≤ R := by exact_mod_cast hsize
  have hu : (d : ℝ) * l ≤ 10 * (6 * R + 2 * (n : ℝ)) + 2 * ((k : ℝ) + 2 * R) := by
    exact_mod_cast h
  have hd : 6 * (R : ℝ) + 2 * n ≤ 2 ^ 24 * budget R d m := by
    linarith only [le_budget hr, hx, Nat.cast_nonneg (α := ℝ) R]
  have he : 10 * (6 * (R : ℝ) + 2 * n) ≤ 2 ^ 28 * budget R d m := by
    linarith only [hd, le_budget hr, Nat.cast_nonneg (α := ℝ) R]
  linarith only [hu, he, hs, le_budget hr, Nat.cast_nonneg (α := ℝ) R]

end Completion

section Catalogue

variable {τ : Type}

def Property1 (D : Family τ E) (e : ℕ) :=
  ∀ i v, v ≠ 0 → finrank F E ≤ rk (D i v) + e

def Property2 [Fintype E] (D : Family τ E) :=
  ∀ i j, i ≠ j → ∀ T : E ≃ₗ[F] E, (near (D i) (D j) T).card ^ 2 ≤ 2 ^ finrank F E

theorem property1_iff_real {D : Family τ E} :
    Property1 D ⌊(finrank F E : ℝ) ^ ((3 : ℝ) / 4)⌋₊ ↔
      ∀ i v, v ≠ 0 → (finrank F E : ℝ) - (finrank F E : ℝ) ^ ((3 : ℝ) / 4) ≤
        rk (D i v) := by
  have h (n k : ℕ) {r : ℝ} (hr : 0 ≤ r) : n ≤ k + ⌊r⌋₊ ↔ (n : ℝ) - r ≤ k := by
    rw [Nat.add_comm k, ← Nat.floor_add_natCast hr, Nat.le_floor_iff (by positivity),
      add_comm r, sub_le_iff_le_add]
  have he : 0 ≤ (finrank F E : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  simp only [Property1, h _ _ he]

theorem property2_iff_real [Fintype E] {D : Family τ E} :
    Property2 D ↔ ∀ i j, i ≠ j → ∀ T : E ≃ₗ[F] E,
      ((near (D i) (D j) T).card : ℝ) ≤ (2 : ℝ) ^ ((finrank F E : ℝ) / 2) := by
  have h (n : ℕ) : n ^ 2 ≤ 2 ^ finrank F E ↔
      (n : ℝ) ≤ (2 : ℝ) ^ ((finrank F E : ℝ) / 2) := by
    rw [← sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) n) (by positivity),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    norm_cast
  simp only [Property2, h]

def scaled (D : Family τ E) (f : ι → τ) (l : ι → E ≃ₗ[F] E) : Family ι E :=
  fun i => (D (f i)).comp (l i).toLinearMap

theorem Property1.scaled {D : Family τ E} {e : ℕ} (h : Property1 D e)
    (f : ι → τ) (l : ι → E ≃ₗ[F] E) : Property1 (scaled D f l) e := by
  intro i v hv
  exact h (f i) (l i v) ((map_ne_zero_iff (l i) (l i).injective).mpr hv)

theorem Property2.scaled [Fintype E] {D : Family τ E} (h : Property2 D)
    {f g : ι → τ} (l u : ι → E ≃ₗ[F] E) {i j : ι} (hne : f i ≠ g j)
    (T : E ≃ₗ[F] E) :
    (near (scaled D f l i) (scaled D g u j) T).card ^ 2 ≤ 2 ^ finrank F E := by
  refine le_trans (Nat.pow_le_pow_left ?_ 2) (h _ _ hne T)
  refine card_le_card_of_injOn (l i) ?_ (l i).injective.injOn
  intro v hv
  obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _, u j w, hw⟩

def mismatch [Fintype ι] (f g : ι → τ) (σ : Equiv.Perm ι) : Finset ι :=
  univ.filter fun i => f i ≠ g (σ i)

variable [Fintype ι] [DecidableEq ι] [Fintype E] [Fintype Y]
  [FiniteDimensional F E] [FiniteDimensional F X] [FiniteDimensional F Y]

variable (D : Family τ E) (f g : ι → τ) (l u : ι → E ≃ₗ[F] E)
    (a o : X →ₗ[F] (ι → E)) (p q : Y →ₗ[F] (ι → E))
    {m e R : ℕ} (hm : Fintype.card ι ≤ m) (hr : m ≤ R) (hb : R ≤ finrank F E * m)
    (he : e * m ≤ R) (h₁ : Property1 D e) (h₂ : Property2 D)
    (ha : finrank F E * Fintype.card ι ≤ rk a + R)
    (hp : finrank F E * Fintype.card ι ≤ rk p + R)
    {G : Finset Y} (hG : Dense R G)
    (h₆ : ∀ y ∈ G, rk (pencil (scaled D f l) (scaled D g u) a o p q y) ≤ R)

include hm hb h₂ in
/-- The pre-completion cuts survive restriction to the original spaces.
The same permutation is used in the type comparison on the extensions. -/
theorem diagonal_pencils_of_extension
    {U V : Submodule F (ι → E)} {s : (ι → E) →ₗ[F] X × U} {t : (ι → E) →ₗ[F] Y × V}
    {G' : Finset (Y × V)}
    (H : Full (scaled D f l) (scaled D g u)
      (a.coprod U.subtype) (o.comp (LinearMap.fst F X U))
      (p.coprod V.subtype) (q.comp (LinearMap.fst F Y V)) s t G' R) :
    ∃ (σ : Equiv.Perm ι) (T W : ι → E ≃ₗ[F] E),
      AlignedCuts a o p q σ R ∧
      (rk (discrepancy a o σ T) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (rk (discrepancy p q σ W) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (finrank F E : ℝ) * (mismatch f g σ).card ≤ 2 ^ 30 * budget R (finrank F E) m := by
  obtain ⟨σ, hσ⟩ := H.precompletion
  obtain ⟨T, W, hx, hy⟩ := H.complete hm hb hσ
  have hk := H.type_matching σ T (mismatch f g σ)
    (fun i hi => h₂.scaled (f := f) (g := g) l u (i := i) (j := σ i)
      (mem_filter.mp hi).2 (T i))
  refine ⟨σ, T, W, ?_, le_trans ?_ hx, le_trans ?_ hy, type_budget H.size hb hx hk⟩
  · exact fun J => ⟨(restrict_anchoredCut a o U _ _).trans (hσ J).1,
      (restrict_anchoredCut p q V _ _).trans (hσ J).2⟩
  · exact_mod_cast restrict_discrepancy a o U σ T
  · exact_mod_cast restrict_discrepancy p q V σ W

include hm hr hb he h₁ h₂ ha hp hG h₆

theorem diagonal_pencils_bits_with_cuts :
    ∃ (σ : Equiv.Perm ι) (T W : ι → E ≃ₗ[F] E),
      AlignedCuts a o p q σ R ∧
      (rk (discrepancy a o σ T) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (rk (discrepancy p q σ W) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (finrank F E : ℝ) * (mismatch f g σ).card ≤ 2 ^ 30 * budget R (finrank F E) m := by
  obtain ⟨U, hu, s, hs⟩ := anchor_extension a ha
  obtain ⟨V, hv, t, ht⟩ := anchor_extension p hp
  have H := extend_full (h₁.scaled f l) (h₁.scaled g u) hm hr he hG h₆ hu hv hs ht
  exact diagonal_pencils_of_extension D f g l u a o p q hm hb h₂ H

theorem diagonal_pencils_bits :
    ∃ (σ : Equiv.Perm ι) (T W : ι → E ≃ₗ[F] E),
      (rk (discrepancy a o σ T) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (rk (discrepancy p q σ W) : ℝ) ≤ 2 ^ 22 * budget R (finrank F E) m ∧
      (finrank F E : ℝ) * (mismatch f g σ).card ≤ 2 ^ 30 * budget R (finrank F E) m := by
  obtain ⟨σ, T, W, _, h⟩ :=
    diagonal_pencils_bits_with_cuts D f g l u a o p q hm hr hb he h₁ h₂ ha hp hG h₆
  exact ⟨σ, T, W, h⟩

end Catalogue

section RealBounds

def alpha (ρ : ℝ) (d : ℕ) := ρ + (d : ℝ) ^ (-(1 : ℝ) / 4)

def R₀ (ρ : ℝ) (d m : ℕ) := alpha ρ d * d * m

theorem R₀_eq (ρ : ℝ) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    R₀ ρ d m = ρ * d * m + (d : ℝ) ^ ((3 : ℝ) / 4) * m := by
  rw [R₀, alpha, add_mul, add_mul, ← Real.rpow_add_one (by positivity : (d : ℝ) ≠ 0),
    show -(1 : ℝ) / 4 + 1 = 3 / 4 by norm_num]

/-- For a nonempty system the polar deficiency allowance pays for the
fractional bit lost by flooring. In particular the density is not rounded up. -/
theorem bit_budget {ρ : ℝ} {d : ℕ} (m : ℕ) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hα : alpha ρ d ≤ 1) :
    m ≤ ⌊R₀ ρ d m⌋₊ ∧ ⌊R₀ ρ d m⌋₊ ≤ d * m ∧
    ⌊(d : ℝ) ^ ((3 : ℝ) / 4)⌋₊ * m ≤ ⌊R₀ ρ d m⌋₊ ∧
    ρ * d * m ≤ (⌊R₀ ρ d m⌋₊ : ℝ) := by
  have hq : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hm : (m : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 4) * m :=
    le_mul_of_one_le_left (by positivity) hq
  have he : (d : ℝ) ^ ((3 : ℝ) / 4) * m ≤ R₀ ρ d m := by
    rw [R₀_eq ρ hd]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨Nat.le_floor (hm.trans he), Nat.floor_le_of_le ?_, Nat.le_floor ?_, ?_⟩
  · rw [R₀, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hα) (by positivity)
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans he
  · rcases m.eq_zero_or_pos with rfl | h
    · simp
    · have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast h
      linarith only [hm, hm₁, Nat.lt_floor_add_one (R₀ ρ d m), R₀_eq ρ hd m]

theorem budget_floor {ρ : ℝ} (hρ : 0 ≤ ρ) (d m : ℕ) :
    budget ⌊R₀ ρ d m⌋₊ d m ≤ Real.sqrt (alpha ρ d) * d * m := by
  have ha : 0 ≤ alpha ρ d := by unfold alpha; positivity
  have hr : 0 ≤ R₀ ρ d m := by unfold R₀; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt ha]
  calc
    _ ≤ R₀ ρ d m * d * m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.floor_le hr) (by positivity)) (by positivity)
    _ = _ := by unfold R₀; ring

variable {κ τ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype E] [Fintype Y] [FiniteDimensional F E] [FiniteDimensional F X]
  [FiniteDimensional F Y]

variable (D : Family τ E) (f g : ι → τ) (l u : ι → E ≃ₗ[F] E) (j : ι ↪ κ)
    (a o : X →ₗ[F] (κ → E)) (p q : Y →ₗ[F] (κ → E))
    {ρ : ℝ} {m : ℕ} (hm : Fintype.card κ ≤ m) (hd : 0 < finrank F E)
    (hρ : 0 ≤ ρ) (hα : alpha ρ (finrank F E) ≤ 1)
    (h₁ : ∀ i v, v ≠ 0 → (finrank F E : ℝ) - (finrank F E : ℝ) ^ ((3 : ℝ) / 4) ≤
      rk (D i v))
    (h₂ : ∀ i k, i ≠ k → ∀ T : E ≃ₗ[F] E,
      ((near (D i) (D k) T).card : ℝ) ≤ (2 : ℝ) ^ ((finrank F E : ℝ) / 2))
    (ha : (finrank F E : ℝ) * Fintype.card κ ≤ rk a + ρ * finrank F E * m)
    (hp : (finrank F E : ℝ) * Fintype.card κ ≤ rk p + ρ * finrank F E * m)
    {G : Finset Y}
    (hG : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-(ρ * finrank F E * m)) ≤ G.card)
    (h₆ : ∀ y ∈ G, (rk (pencil (scaled D f l) (scaled D g u)
      (ports j a) (ports j o) (ports j p) (ports j q) y) : ℝ) ≤ ρ * finrank F E * m)

private theorem cast_loss {r : ℝ} (hr : 0 ≤ r) {b n k : ℕ}
    (h : b ≤ n + k * ⌊r⌋₊) : (b : ℝ) ≤ n + k * r := by
  exact le_trans (by exact_mod_cast h : (b : ℝ) ≤ n + k * (⌊r⌋₊ : ℝ))
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by positivity)) _)

include hm hd hρ hα h₁ ha hp hG h₆

omit [FiniteDimensional F Y] in
/-- Keep the actual density and rank costs separate from the larger polar
budget. The two sections are fixed before selecting any good differences. -/
theorem pencil_extension :
    let c := ρ * finrank F E * m
    ∃ (U V : Submodule F (ι → E)) (s : (ι → E) →ₗ[F] X × U) (t : (ι → E) →ₗ[F] Y × V),
      (finrank F U : ℝ) ≤ c ∧ (finrank F V : ℝ) ≤ c ∧
      (Fintype.card (Y × V) : ℝ) * (2 : ℝ) ^ (-(2 * c)) ≤
        (G.image (LinearMap.inl F Y V)).card ∧
      (∀ y, Difference (G.image (LinearMap.inl F Y V)) y →
        (rk (pencil (scaled D f l) (scaled D g u)
          ((ports j a).coprod U.subtype) ((ports j o).comp (LinearMap.fst F X U))
          ((ports j p).coprod V.subtype) ((ports j q).comp (LinearMap.fst F Y V)) y) : ℝ) ≤ 6 * c) ∧
      Full (scaled D f l) (scaled D g u)
        ((ports j a).coprod U.subtype) ((ports j o).comp (LinearMap.fst F X U))
        ((ports j p).coprod V.subtype) ((ports j q).comp (LinearMap.fst F Y V))
        s t (G.image (LinearMap.inl F Y V)) ⌊R₀ ρ (finrank F E) m⌋₊ := by
  let c := ρ * finrank F E * m
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨hr, _, he, hρR⟩ := bit_budget m hd hρ hα
  have hcR : ⌊c⌋₊ ≤ ⌊R₀ ρ (finrank F E) m⌋₊ := Nat.floor_le_of_le hρR
  have cap {n : ℕ} (h : (finrank F E : ℝ) * Fintype.card κ ≤ n + c) :
      finrank F E * Fintype.card κ ≤ n + ⌊c⌋₊ := by
    rw [Nat.add_comm n, ← Nat.floor_add_natCast hc]
    exact Nat.le_floor (by rw [Nat.cast_mul, add_comm c]; exact h)
  obtain ⟨U, hu, s, hs⟩ := anchor_extension (ports j a) (project_anchors j a (cap ha))
  obtain ⟨V, hv, t, ht⟩ := anchor_extension (ports j p) (project_anchors j p (cap hp))
  have hv' := (Nat.le_floor_iff hc).mp hv
  have h₆' := fun y hy => Nat.le_floor (h₆ y hy)
  have h₁' := property1_iff_real.mpr h₁
  refine ⟨U, V, s, t, (Nat.le_floor_iff hc).mp hu, hv', extend_density_real V hv' hG, ?_,
    extend_full (h₁'.scaled f l) (h₁'.scaled g u) ((Fintype.card_le_of_embedding j).trans hm)
      hr he (Dense.of_real hG hρR) (fun y hy => (h₆' y hy).trans hcR)
      (hu.trans hcR) (hv.trans hcR) hs ht⟩
  intro y hy
  have h := extend_difference_rank U V hu h₆' y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (by norm_num : (0 : ℝ) ≤ 6))
  exact_mod_cast h

omit [FiniteDimensional F Y] in
/-- The same sections work for all `J`. Each witness is a difference of
original points with zero vertical parameter in the second section. -/
theorem pencil_squares :
    let d := finrank F E
    let R := R₀ ρ d m
    ∃ (U V : Submodule F (ι → E)) (s : (ι → E) →ₗ[F] X × U) (t : (ι → E) →ₗ[F] Y × V),
      ((ports j a).coprod U.subtype).comp s = LinearMap.id ∧
      ((ports j p).coprod V.subtype).comp t = LinearMap.id ∧
      (∀ J : Finset ι, ∃ y, Difference G y ∧ t (ports j p y) = (y, 0) ∧
        supp (ports j p y) ⊆ J ∧ (d : ℝ) * (J \ supp (ports j p y)).card ≤ 3 * R) ∧
      (d : ℝ) * Fintype.card ι ≤ rk ((ports j o).comp ((LinearMap.fst F X U).comp s)) + 10 * R ∧
      (d : ℝ) * Fintype.card ι ≤ rk ((ports j q).comp ((LinearMap.fst F Y V).comp t)) + 30 * R := by
  obtain ⟨U, V, s, t, _, _, _, _, H⟩ :=
    pencil_extension D f g l u j a o p q hm hd hρ hα h₁ ha hp hG h₆
  have hR : 0 ≤ R₀ ρ (finrank F E) m := by unfold R₀ alpha; positivity
  refine ⟨U, V, s, t, H.ax, H.ay, ?_, ?_, ?_⟩
  · intro J
    obtain ⟨z, hz, ht, hj, hc⟩ := H.witness J
    obtain ⟨y, hy, rfl⟩ := (difference_image G (LinearMap.inl F Y V)).mp hz
    have he := LinearMap.congr_fun ((ports j p).coprod_inl V.subtype) y
    rw [comp_apply] at he
    rw [he] at ht hj hc
    refine ⟨y, hy, ht, hj, ?_⟩
    have h : finrank F E * (J \ supp (ports j p y)).card ≤ 3 * ⌊R₀ ρ (finrank F E) m⌋₊ := by
      rw [card_sdiff_of_subset hj, Nat.mul_sub, Nat.sub_le_iff_le_add, Nat.add_comm]
      exact hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by norm_num : (0 : ℝ) ≤ 3))
    exact_mod_cast h
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, LinearMap.comp_assoc] using
      cast_loss hR H.first_deficiency
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, LinearMap.comp_assoc] using
      cast_loss hR H.second_deficiency

omit [FiniteDimensional F Y] in
/-- Before Property 2, every original good difference satisfies both the
support comparison and (8), on the entire kernel of its supported anchors. -/
theorem pencil_differences (y : Y) (hy : Difference G y) :
    let d := finrank F E
    let J' := supp (ports j p y)
    let K := supp (ports j q y)
    |(d : ℝ) * K.card - (d : ℝ) * J'.card| ≤ 27 * R₀ ρ d m ∧
      (anchoredCut (ports j a) (ports j o) K J' : ℝ) ≤ 17 * R₀ ρ d m := by
  obtain ⟨U, V, s, t, _, _, _, _, H⟩ :=
    pencil_extension D f g l u j a o p q hm hd hρ hα h₁ ha hp hG h₆
  have hy' := (difference_image G (LinearMap.inl F Y V) (z := LinearMap.inl F Y V y)).mpr
    ⟨y, hy, rfl⟩
  have he : (ports j p).coprod V.subtype (LinearMap.inl F Y V y) = ports j p y :=
    LinearMap.congr_fun ((ports j p).coprod_inl V.subtype) y
  have hq : ((ports j q).comp (LinearMap.fst F Y V)) (LinearMap.inl F Y V y) = ports j q y := rfl
  have hs := H.support_discrepancy hy'
  have hk := H.equation_eight hy'
  rw [he, hq] at hs hk
  have hR : 0 ≤ R₀ ρ (finrank F E) m := by unfold R₀ alpha; positivity
  constructor
  · have h₁' := cast_loss hR hs.1
    have h₂' := cast_loss hR hs.2
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h₁' h₂'
    rw [abs_le]
    constructor <;> linarith only [h₁', h₂', hR]
  · have h := (restrict_anchoredCut (ports j a) (ports j o) U _ _).trans hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by norm_num : (0 : ℝ) ≤ 17))
    exact_mod_cast h

include h₂

/-- broadcast core §§3.2–3.3. The embedding `j` selects the changed ports among
the active ones. Only outputs are projected; the forms keep the full input
spaces. A single permutation works for both cuts, both shores and the types. -/
theorem diagonal_pencils_with_cuts :
    ∃ (σ : Equiv.Perm ι) (T W : ι → E ≃ₗ[F] E),
      (∀ J : Finset ι,
        (anchoredCut (ports j a) (ports j o) (J.image σ) J : ℝ) ≤ 2 ^ 19 * R₀ ρ (finrank F E) m ∧
        (anchoredCut (ports j p) (ports j q) (J.image σ) J : ℝ) ≤ 2 ^ 21 * R₀ ρ (finrank F E) m) ∧
      (rk (discrepancy (ports j a) (ports j o) σ T) : ℝ) ≤
        2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m ∧
      (rk (discrepancy (ports j p) (ports j q) σ W) : ℝ) ≤
        2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m ∧
      ((mismatch f g σ).card : ℝ) ≤ 2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * m := by
  obtain ⟨U, V, s, t, _, _, _, _, H⟩ :=
    pencil_extension D f g l u j a o p q hm hd hρ hα h₁ ha hp hG h₆
  have hb := (bit_budget m hd hρ hα).2.1
  obtain ⟨σ, T, W, hσ, hx, hy, hk⟩ := diagonal_pencils_of_extension D f g l u
    (ports j a) (ports j o) (ports j p) (ports j q)
    ((Fintype.card_le_of_embedding j).trans hm) hb (property2_iff_real.mpr h₂) H
  have hs := budget_floor hρ (finrank F E) m
  have hc : 2 ^ 22 * budget ⌊R₀ ρ (finrank F E) m⌋₊ (finrank F E) m ≤
      2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m := by
    calc
      _ ≤ 2 ^ 30 * (Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m) :=
        mul_le_mul (by norm_num) hs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have lift {n k : ℕ} (h : n ≤ 2 ^ k * ⌊R₀ ρ (finrank F E) m⌋₊) :
      (n : ℝ) ≤ 2 ^ k * R₀ ρ (finrank F E) m := by
    have hR : 0 ≤ R₀ ρ (finrank F E) m := by unfold R₀ alpha; positivity
    exact le_trans (by exact_mod_cast h : (n : ℝ) ≤ 2 ^ k * (⌊R₀ ρ (finrank F E) m⌋₊ : ℝ))
      (mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by positivity))
  refine ⟨σ, T, W, fun J => ⟨lift (hσ J).1, lift (hσ J).2⟩, hx.trans hc, hy.trans hc, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (finrank F E : ℝ) by exact_mod_cast hd)
  exact hk.trans ((mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ 30)).trans_eq
    (by ring))

theorem diagonal_pencils :
    ∃ (σ : Equiv.Perm ι) (T W : ι → E ≃ₗ[F] E),
      (rk (discrepancy (ports j a) (ports j o) σ T) : ℝ) ≤
        2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m ∧
      (rk (discrepancy (ports j p) (ports j q) σ W) : ℝ) ≤
        2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * finrank F E * m ∧
      ((mismatch f g σ).card : ℝ) ≤ 2 ^ 30 * Real.sqrt (alpha ρ (finrank F E)) * m := by
  obtain ⟨σ, T, W, _, h⟩ :=
    diagonal_pencils_with_cuts D f g l u j a o p q hm hd hρ hα h₁ h₂ ha hp hG h₆
  exact ⟨σ, T, W, h⟩

end RealBounds

#print axioms dense_outputs
#print axioms rk_blocks
#print axioms type_count
#print axioms pencil_extension
#print axioms pencil_squares
#print axioms pencil_differences
#print axioms Full.extra_columns
#print axioms Full.equation_eight
#print axioms Full.second_cuts
#print axioms Full.precompletion
#print axioms Full.type_matching
#print axioms diagonal_pencils_of_extension
#print axioms diagonal_pencils_bits_with_cuts

/-- info: 'K2.Pencil.diagonal_pencils_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diagonal_pencils_bits

/-- info: 'K2.Pencil.diagonal_pencils_with_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diagonal_pencils_with_cuts

#print axioms diagonal_pencils

end K2.Pencil
