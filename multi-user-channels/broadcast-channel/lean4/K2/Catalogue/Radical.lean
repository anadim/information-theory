module

public import Mathlib

@[expose] public section

/-! Counting alternating polars over the binary field. We sample unrestricted
bilinear tensors and polarize. Repeated orientations and diagonal coefficients
are harmless: they give the same number of preimages to every polar. -/

noncomputable section
open Finset Module
open scoped Classical

namespace K2.Catalogue

set_option synthInstance.maxSize 1024

abbrev F := ZMod 2
-- Use the additive group underlying the field, not the simple-group instance.
scoped instance binaryGroup : AddCommGroup F := (ZMod.commRing 2).toAddCommGroup

abbrev Form (E : Type) [AddCommGroup E] [Module F E] := E →ₗ[F] Dual F E
abbrev Tensor (E : Type) [AddCommGroup E] [Module F E] := E →ₗ[F] Form E

variable {E X Y : Type} [AddCommGroup E] [Module F E]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

scoped instance linearMapFintype [Fintype X] [Fintype Y] : Fintype (X →ₗ[F] Y) :=
  Fintype.ofInjective (fun f : X →ₗ[F] Y => (f : X → Y)) DFunLike.coe_injective

def rk (B : Form E) : ℕ := finrank F (LinearMap.range B)

def symmForm : Form E →ₗ[F] Form E where
  toFun B := B + B.flip
  map_add' A B := by ext x y; simp; abel
  map_smul' a B := by ext x y; simp

@[simp] theorem symmForm_apply (B : Form E) (x y : E) :
    symmForm B x y = B x y + B y x := rfl

theorem symmForm_symmetric (B : Form E) (x y : E) :
    symmForm B x y = symmForm B y x := add_comm _ _

theorem symmForm_alt (B : Form E) (x : E) : symmForm B x x = 0 := by
  rw [symmForm_apply, ← two_mul, show (2 : F) = 0 by decide, zero_mul]

def pull (B : Form E) (T : X →ₗ[F] E) : Form X := T.dualMap.comp (B.comp T)

@[simp] theorem pull_apply (B : Form E) (T : X →ₗ[F] E) (x y : X) :
    pull B T x y = B (T x) (T y) := rfl

theorem symmForm_pull (B : Form E) (T : X →ₗ[F] E) :
    symmForm (pull B T) = pull (symmForm B) T := by ext; rfl

/-- Any linear prescription on independent inputs can be filled simultaneously. -/
theorem interpolate {ι : Type} {v : ι → E} (hv : LinearIndependent F v) (u : ι → X) :
    ∃ A : E →ₗ[F] X, ∀ i, A (v i) = u i := by
  obtain ⟨r,hr⟩ := (Finsupp.linearCombination F v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hv)
  refine ⟨(Finsupp.linearCombination F u).comp r, fun i => ?_⟩
  have h := LinearMap.congr_fun hr (Finsupp.single i 1)
  simp [Finsupp.linearCombination_single] at h
  simp [h, Finsupp.linearCombination_single]

theorem count_union {Ω ι : Type*} [Fintype ι] {k m : ℕ} (A : Finset Ω) (B : ι → Finset Ω)
    (h : ∀ x ∈ A, ∃ i, x ∈ B i) (hB : ∀ i, (B i).card * k ≤ m) :
    A.card * k ≤ Fintype.card ι * m := by
  have sub : A ⊆ univ.biUnion B := fun x hx =>
    (h x hx).elim fun i hi => mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  calc
    _ ≤ (∑ i, (B i).card) * k := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _ : ι, m := by rw [sum_mul]; exact sum_le_sum fun i _ => hB i
    _ = _ := by simp

theorem binary_card [FiniteDimensional F E] [Fintype E] :
    Fintype.card E = 2 ^ finrank F E := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

theorem onto_of_rank [FiniteDimensional F X] [FiniteDimensional F Y]
    (hd : finrank F Y ≤ finrank F X) :
    ∃ L : X →ₗ[F] Y, Function.Surjective L := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hd
  let b := Module.finBasis F Y
  obtain ⟨L,hL⟩ := (b.constr F v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (b.injective_constr_of_linearIndependent hv))
  exact ⟨L, fun y => ⟨_, LinearMap.congr_fun hL y⟩⟩

variable [FiniteDimensional F E]

def coordinates (s : Set (Fin (finrank F E))) : Submodule F E :=
  Submodule.span F ((Module.finBasis F E) '' s)

/-- One coordinate subspace of dimension equal to the rank spans all rows.
The choice of this subspace costs only `d` bits. -/
theorem row_selection (A : Form E) :
    ∃ s : Set (Fin (finrank F E)), finrank F (coordinates (E := E) s) = rk A ∧
      (coordinates s).map A = LinearMap.range A := by
  let b := Module.finBasis F E
  obtain ⟨κ,f,hf,hsp,hli⟩ := exists_linearIndependent' F (A ∘ b)
  let _ : Fintype κ := Fintype.ofInjective f hf
  have htop : Submodule.span F (Set.range (A ∘ b)) = LinearMap.range A := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  have he : coordinates (E := E) (Set.range f) = Submodule.span F (Set.range (b ∘ f)) := by
    rw [coordinates, ← Set.range_comp]
  refine ⟨Set.range f, ?_, ?_⟩
  · rw [he, finrank_span_eq_card (b.linearIndependent.comp f hf), rk, ← htop,
      ← hsp, finrank_span_eq_card hli]
  · rw [he, Submodule.map_span, ← Set.range_comp]
    exact hsp.trans htop

omit [FiniteDimensional F E] in
/-- A symmetric form is uniquely determined by a spanning family of rows. -/
theorem spanning_rows_ext {U : Submodule F E} {A B : Form E}
    (hA : U.map (symmForm A) = LinearMap.range (symmForm A))
    (hB : U.map (symmForm B) = LinearMap.range (symmForm B))
    (eq : ∀ x ∈ U, ∀ y, symmForm A x y = symmForm B x y) :
    symmForm A = symmForm B := by
  ext x y
  obtain ⟨u,hu,eu⟩ := Submodule.mem_map.mp (show symmForm A x ∈ U.map (symmForm A)
    from hA.symm ▸ LinearMap.mem_range_self _ _)
  obtain ⟨v,hv,ev⟩ := Submodule.mem_map.mp (show symmForm B y ∈ U.map (symmForm B)
    from hB.symm ▸ LinearMap.mem_range_self _ _)
  have eq' (z : E) : symmForm A z v = symmForm B z v := by
    rw [symmForm_symmetric _ z, symmForm_symmetric B z, eq _ hv]
  calc
    symmForm A x y = symmForm A u y := by rw [eu]
    _ = symmForm B u y := eq _ hu _
    _ = symmForm B u v := by rw [symmForm_symmetric _ u, symmForm_symmetric _ u v, ev]
    _ = symmForm A x v := by rw [← eq', eu]
    _ = symmForm B x v := eq' _
    _ = symmForm B x y := by rw [symmForm_symmetric _ x v, ev, symmForm_symmetric]

abbrev Bits (k : ℕ) := Fin k → F

/-- Within a fixed row chart of codimension at least `2*k`, an arbitrary
`k × k` off-diagonal block in the quotient is recoverable. This avoids
enumerating the Grassmannian. -/
theorem row_pack (U : Submodule F E) {k : ℕ} (hd : finrank F U + 2 * k ≤ finrank F E) :
    ∃ shift : Form (Bits k) → Form E,
      (∀ R, ∀ x ∈ U, ∀ y, symmForm (shift R) x y = 0) ∧
      Function.Injective (fun R => symmForm (shift R)) := by
  have hdim : finrank F (Bits k × Bits k) ≤ finrank F (E ⧸ U) := by
    have := U.finrank_quotient_add_finrank
    simp only [Bits, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨L,hL⟩ := onto_of_rank hdim
  let π := L.comp U.mkQ
  have surj : Function.Surjective π := hL.comp U.mkQ_surjective
  let a := (LinearMap.fst F (Bits k) (Bits k)).comp π
  let b := (LinearMap.snd F (Bits k) (Bits k)).comp π
  let shift (R : Form (Bits k)) := b.dualMap.comp (R.comp a)
  have eval (R : Form (Bits k)) (x y : E) : shift R x y = R (π x).1 (π y).2 := rfl
  refine ⟨shift, ?_, ?_⟩
  · intro R x hx y
    have hz : π x = 0 := by simp [π, (Submodule.Quotient.mk_eq_zero U).mpr hx]
    simp [eval, hz]
  · intro A B he
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    obtain ⟨x,hx⟩ := surj (u, 0)
    obtain ⟨y,hy⟩ := surj (0, v)
    simpa [eval, hx, hy] using congrArg (fun M : Form E => M x y) he

variable [Fintype E]

def low (E : Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E] [Fintype E]
    (k : ℕ) : Finset (Form E) :=
  univ.filter fun A => rk (symmForm A) + 2*k ≤ finrank F E

/-- Radical dimension at least `2k` has probability at most `2^(d-k^2)`.
This weaker-than-Gaussian-binomial estimate still gives both printed ranks. -/
theorem radical_bound (k : ℕ) :
    (low E k).card * 2^(k*k) ≤ 2 ^ finrank F E * Fintype.card (Form E) := by
  let B (s : Set (Fin (finrank F E))) := (univ : Finset (Form E)).filter fun A =>
    finrank F (coordinates (E := E) s) + 2*k ≤ finrank F E ∧
    (coordinates s).map (symmForm A) = LinearMap.range (symmForm A)
  have hcover (A) (hA : A ∈ low E k) : ∃ s, A ∈ B s := by
    obtain ⟨s,hs,hm⟩ := row_selection (symmForm A)
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs.symm ▸ (mem_filter.mp hA).2, hm⟩⟩
  have hcnt (s) : (B s).card * 2^(k*k) ≤ Fintype.card (Form E) := by
    by_cases hn : (B s).Nonempty
    · obtain ⟨A,hA⟩ := hn
      obtain ⟨shift,h0,hinj⟩ := row_pack (coordinates (E := E) s) (mem_filter.mp hA).2.1
      let pack : ↥(B s) × Form (Bits k) → Form E := fun p => p.1.val + shift p.2
      have inj : Function.Injective pack := by
        rintro ⟨⟨M,hM⟩,R⟩ ⟨⟨N,hN⟩,T⟩ he
        change M + shift R = N + shift T at he
        have hh := congrArg symmForm he
        rw [map_add, map_add] at hh
        have heq : symmForm M = symmForm N := by
          apply spanning_rows_ext (mem_filter.mp hM).2.2 (mem_filter.mp hN).2.2
          intro x hx y
          have hxy := congrArg (fun a : Form E => a x y) hh
          simp only [LinearMap.add_apply, h0 _ _ hx, add_zero] at hxy
          exact hxy
        rw [heq] at hh
        have eq : R = T := by
          apply hinj
          refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
          exact add_left_cancel (congrArg (fun a : Form E => a x y) hh)
        subst T
        refine Prod.ext (Subtype.ext ?_) rfl
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        exact add_right_cancel (congrArg (fun a : Form E => a x y) he)
      have hcard : Fintype.card (Form (Bits k)) = 2 ^ (k*k) := by
        rw [binary_card]
        simp [Form, Dual, Bits, Module.finrank_linearMap]
      simpa only [Fintype.card_prod, Fintype.card_coe, hcard] using
        Fintype.card_le_of_injective pack inj
    · simp [not_nonempty_iff_eq_empty.mp hn]
  simpa using count_union (low E k) B hcover hcnt

#print axioms radical_bound

end K2.Catalogue
