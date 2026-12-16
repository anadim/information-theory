module

public import K2.Catalogue.Radical

@[expose] public section

/-! The quadratic catalogue. Distinct types may share an index; no joint
independence assumption is made about all the pair sums. -/

open Finset Module
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

abbrev Kind (I : Type) := {s : Finset I // s.card = 2}

variable {E I : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

def quadratic (A : Tensor E) (x : E) : E :=
  (Module.finBasis F E).toDualEquiv.symm ((A.flip x).flip x)

def pair (A : I → Tensor E) (s : Finset I) : Tensor E := ∑ i ∈ s, A i

def pencil (A : I → Tensor E) (t : Kind I) : Tensor E := symmForm.comp (pair A t.val)

theorem quadratic_pair (A : I → Tensor E) (t : Kind I) (x : E) :
    quadratic (pair A t.val) x = ∑ i ∈ t.val, quadratic (A i) x := by
  apply (Module.finBasis F E).toDualEquiv.injective
  rw [map_sum]
  ext v
  simp [quadratic, pair, LinearMap.sum_apply]

theorem polar_identity (A : I → Tensor E) (t : Kind I) (v x y : E) :
    (Module.finBasis F E).toDualEquiv
        (quadratic (pair A t.val) (x+y) - quadratic (pair A t.val) x -
          quadratic (pair A t.val) y) v = pencil A t v x y := by
  simp only [map_sub, quadratic, LinearEquiv.apply_symm_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, pencil, LinearMap.comp_apply, symmForm_apply, map_add, LinearMap.add_apply]
  abel

theorem polar_pair [DecidableEq I] (A : I → Tensor E) (i j : I) (h : i ≠ j) (v x y : E) :
    let q := fun z => quadratic (A i) z + quadratic (A j) z
    (Module.finBasis F E).toDualEquiv (q (x+y) - q x - q y) v =
      pencil A ⟨{i,j}, by simp [h]⟩ v x y := by
  have he (z : E) : quadratic (pair A {i,j}) z = quadratic (A i) z + quadratic (A j) z :=
    (quadratic_pair A ⟨{i,j}, by simp [h]⟩ z).trans (sum_pair h)
  simpa only [he] using polar_identity A ⟨{i,j}, by simp [h]⟩ v x y

def Property1 (A : I → Tensor E) (e : ℕ) : Prop :=
  ∀ (t : Kind I) (v : E), v ≠ 0 → finrank F E ≤ rk (pencil A t v) + e

variable [Fintype E]

local instance tensorFintype : Fintype (Tensor E) :=
  Fintype.ofInjective (fun A : Tensor E => (A : E → Form E)) DFunLike.coe_injective

def witnesses (A : I → Tensor E) (i j : Kind I) (T : E →ₗ[F] E) : Finset E :=
  univ.filter fun v => ∃ w, 10 * rk (pencil A i v + pull (pencil A j w) T) ≤ finrank F E

def Property2 (A : I → Tensor E) : Prop :=
  ∀ i j : Kind I, i ≠ j → ∀ T : E ≃ₗ[F] E,
    (witnesses A i j T.toLinearMap).card ^ 2 ≤ 2 ^ finrank F E

/-- Uniformity by translation, with no probability library or conditioning. -/
theorem uniform_preimage {Ω X : Type} [Add Ω] [Add X]
    [Fintype Ω] [Fintype X] (f : Ω → X) (translate : ∀ y, ∃ a, ∀ x, f (x+a) = f x + y)
    (cancelΩ : ∀ x y a : Ω, x + a = y + a → x = y)
    (cancelX : ∀ x y a : X, a + x = a + y → x = y)
    (S : Finset Ω) (B : Finset X) (h : ∀ x ∈ S, f x ∈ B) :
    S.card * Fintype.card X ≤ Fintype.card Ω * B.card := by
  choose lift hl using translate
  let g : ↥S × X → Ω × ↥B := fun p =>
    (p.1.val + lift p.2, ⟨f p.1.val, h _ p.1.prop⟩)
  have hi : Function.Injective g := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have hx : x.val + lift u = y.val + lift v := congrArg Prod.fst he
    have hf : f x.val = f y.val := congrArg (fun p => p.2.val) he
    have heq := congrArg f hx
    rw [hl, hl, hf] at heq
    have huv := cancelX _ _ _ heq
    subst v
    exact Prod.ext (Subtype.ext (cancelΩ _ _ _ hx)) rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hi

def observations {l : ℕ} (s t : Finset I) (T : E →ₗ[F] E) (v w : Fin l → E)
    (A : I → Tensor E) (r : Fin l) :=
  pair A s (v r) + pull (pair A t (w r)) T

omit [FiniteDimensional F E] [Fintype E] in
theorem observations_translate {l : ℕ} {s t : Finset I} (diff : ∃ i ∈ s, i ∉ t)
    (T : E →ₗ[F] E) {v : Fin l → E} (hv : LinearIndependent F v) (w : Fin l → E)
    (Y : Fin l → Form E) :
    ∃ H, ∀ A, observations s t T v w (A + H) = observations s t T v w A + Y := by
  obtain ⟨i,hs,ht⟩ := diff
  obtain ⟨B,hB⟩ := interpolate hv Y
  let H : I → Tensor E := fun j => if i = j then B else 0
  refine ⟨H, fun A => ?_⟩
  have e₁ : pair (A + H) s = pair A s + B := by simp [pair, H, sum_add_distrib, hs]
  have e₂ : pair (A + H) t = pair A t := by simp [pair, H, sum_add_distrib, ht]
  funext r
  simp only [observations, Pi.add_apply, e₁, e₂, LinearMap.add_apply, hB]
  abel

variable [Fintype I]

/-- Prescribed independent contractions pay the radical cost multiplicatively,
even after arbitrary congruences and arbitrary repeated witnesses on type `t`. -/
theorem observations_bound {l k r : ℕ} {s t : Finset I} (diff : ∃ i ∈ s, i ∉ t)
    (T : E →ₗ[F] E) {v : Fin l → E} (hv : LinearIndependent F v) (w : Fin l → E)
    (hr : finrank F E + r ≤ k*k) (S : Finset (I → Tensor E))
    (hS : ∀ A ∈ S, ∀ i, observations s t T v w A i ∈ low E k) :
    S.card * 2^(r*l) ≤ Fintype.card (I → Tensor E) := by
  have cost : (low E k).card * 2^r ≤ Fintype.card (Form E) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ finrank F E by positivity)
    calc
      _ = (low E k).card * 2^(finrank F E + r) := by rw [pow_add]; ring
      _ ≤ (low E k).card * 2^(k*k) := by gcongr
      _ ≤ _ := radical_bound k
  let B := Fintype.piFinset fun _ : Fin l => low E k
  have ca (a b c : I → Tensor E) (h : a + c = b + c) : a = b := by
    funext i
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    have he := congrArg (fun f : I → Tensor E => f i x y z) h
    simp only [Pi.add_apply, LinearMap.add_apply] at he
    exact add_right_cancel he
  have cb (a b c : Fin l → Form E) (h : c + a = c + b) : a = b := by
    funext i
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have he := congrArg (fun f : Fin l → Form E => f i x y) h
    simp only [Pi.add_apply, LinearMap.add_apply] at he
    exact add_left_cancel he
  have h := uniform_preimage _ (observations_translate diff T hv w) ca cb S B
    (fun A hA => Fintype.mem_piFinset.mpr (hS A hA))
  have hB : B.card = (low E k).card ^ l := by simp [B, Fintype.card_piFinset]
  rw [hB, Fintype.card_fun (α := Fin l), Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Form E)) l)
  calc
    _ = S.card * Fintype.card (Form E) ^ l * 2^(r*l) := by ring
    _ ≤ Fintype.card (I → Tensor E) * (low E k).card ^ l * 2^(r*l) :=
      Nat.mul_le_mul_right _ h
    _ = Fintype.card (I → Tensor E) * ((low E k).card * 2^r) ^ l := by
      rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost _)

omit [FiniteDimensional F E] in
theorem independent_sublist (S : Finset E) {l : ℕ} (h : 2^l < S.card) :
    ∃ v : Fin l → E, LinearIndependent F v ∧ ∀ i, v i ∈ S := by
  obtain ⟨U,hU,hspan,hli⟩ := exists_linearIndependent F (S : Set E)
  let W := Submodule.span F (S : Set E)
  let _ := Fintype.ofFinite W
  have hdim : l ≤ Fintype.card U := by
    have hcard : S.card ≤ 2 ^ finrank F W := by
      rw [← binary_card]
      let f : ↥S → W := fun x => ⟨x.val, Submodule.subset_span x.prop⟩
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
        (show Function.Injective f from fun _ _ e =>
          Subtype.ext (congrArg (fun w : W => w.val) e))
    have hdu : finrank F W = Fintype.card U := by
      unfold W
      rw [← hspan]
      have hcard' := finrank_span_eq_card hli
      rw [show Set.range (Subtype.val : {x // x ∈ U} → E) = U by ext; simp] at hcard'
      exact hcard'
    rw [hdu] at hcard
    by_contra! hl
    exact h.not_ge (hcard.trans (Nat.pow_le_pow_right (by decide) hl.le))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l) ≤ Fintype.card U by rw [Fintype.card_fin]; exact hdim)
  exact ⟨_, hli.comp e e.injective, fun i => hU (e i).prop⟩

/-- A counting union bound with an explicit two-bit margin. -/
theorem quarter_union {Ω ι : Type} [Fintype Ω] [Fintype ι] {n m : ℕ}
    (hn : Fintype.card ι ≤ 2^n) (hm : n + 2 ≤ m)
    (A : Finset Ω) (B : ι → Finset Ω) (h : ∀ x ∈ A, ∃ i, x ∈ B i)
    (hb : ∀ i, (B i).card * 2^m ≤ Fintype.card Ω) :
    A.card * 4 ≤ Fintype.card Ω := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^n by positivity)
  calc
    _ = A.card * 2^(n + 2) := by rw [pow_add]; ring
    _ ≤ A.card * 2^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
    _ ≤ _ := (count_union A B h hb).trans ((Nat.mul_le_mul_right _ hn).trans_eq (mul_comm _ _))

theorem fail_one {e : ℕ} (he : 4 * finrank F E ≤ e/2 * (e/2))
    (hd : 2 ≤ finrank F E) (hi : Fintype.card (Kind I) ≤ 2 ^ finrank F E) :
    (univ.filter fun A : I → Tensor E => ¬Property1 A e).card * 4 ≤
      Fintype.card (I → Tensor E) := by
  let d := finrank F E
  let B (p : Kind I × E) := (univ : Finset (I → Tensor E)).filter fun A =>
    p.2 ≠ 0 ∧ rk (pencil A p.1 p.2) + e < d
  have hcnt : Fintype.card (Kind I × E) ≤ 2^(d+d) := by
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hi binary_card.le
  refine quarter_union (m := 3*d*1) hcnt (by unfold d; omega) _ B ?_ ?_
  · intro A hA
    have h := (mem_filter.mp hA).2
    unfold Property1 at h
    push Not at h
    obtain ⟨t,v,hv,hlt⟩ := h
    exact ⟨(t,v), mem_filter.mpr ⟨mem_univ _, hv, hlt⟩⟩
  · rintro ⟨t,v⟩
    by_cases hv : v = 0
    · simp [B,hv]
    obtain ⟨i,hit⟩ := card_pos.mp (show 0 < t.val.card by rw [t.prop]; decide)
    have hli : LinearIndependent F (fun _ : Fin 1 => v) := linearIndependent_unique_iff.mpr hv
    apply observations_bound (k := e/2) (s := t.val) (t := ∅)
      ⟨i,hit,notMem_empty _⟩ 0 hli 0 (by unfold d; omega)
    intro A hA j
    have heq : observations t.val ∅ 0 (fun _ : Fin 1 => v) 0 A j = pair A t.val v := by
      ext; simp [observations, pair]
    have hlt : rk (symmForm (pair A t.val v)) + e < finrank F E := (mem_filter.mp hA).2.2
    rw [heq]
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem fail_two (hd : 256 ≤ finrank F E)
    (hi : Fintype.card (Kind I) ≤ 2 ^ finrank F E) :
    (univ.filter fun A : I → Tensor E => ¬Property2 A).card * 4 ≤
      Fintype.card (I → Tensor E) := by
  let d := finrank F E
  let l := d/2
  let B (p : Kind I × Kind I × (E →ₗ[F] E) × (Fin l → E) × (Fin l → E)) :=
    (univ : Finset (I → Tensor E)).filter fun A =>
      p.1 ≠ p.2.1 ∧ LinearIndependent F p.2.2.2.1 ∧
      ∀ a, 10 * rk (pencil A p.1 (p.2.2.2.1 a) +
        pull (pencil A p.2.1 (p.2.2.2.2 a)) p.2.2.1) ≤ d
  have hl : d ≤ 2*l+1 ∧ 2*l ≤ d := by unfold l; omega
  change 256 ≤ d at hd
  have hmargin : d + (d + (d*d + (d*l+d*l))) + 2 ≤ 6*d*l := by
    nlinarith [Nat.mul_le_mul_left d hl.1]
  refine quarter_union ?_ hmargin _ B ?_ ?_
  · have hT : Fintype.card (E →ₗ[F] E) = 2^(d*d) := by rw [binary_card, finrank_linearMap]
    have hv : Fintype.card (Fin l → E) = 2^(d*l) := by
      rw [Fintype.card_fun, binary_card (E := E), Fintype.card_fin, ← pow_mul]
    simp only [Fintype.card_prod, hT, hv, pow_add]
    exact Nat.mul_le_mul hi (Nat.mul_le_mul hi le_rfl)
  · intro A hA
    have h := (mem_filter.mp hA).2
    unfold Property2 at h
    push Not at h
    obtain ⟨i,j,hij,T,hbig⟩ := h
    have hh : 2^l < (witnesses A i j T.toLinearMap).card := by
      by_contra! hh
      apply hbig.not_ge
      apply (Nat.pow_le_pow_left hh 2).trans
      rw [← pow_mul, mul_comm l]
      exact Nat.pow_le_pow_right (by decide) hl.2
    obtain ⟨v,hv,hmem⟩ := independent_sublist _ hh
    choose w hw using fun a => (mem_filter.mp (hmem a)).2
    exact ⟨(i,j,T.toLinearMap,v,w),mem_filter.mpr ⟨mem_univ _,hij,hv,hw⟩⟩
  · rintro ⟨i,j,T,v,w⟩
    by_cases hn : (B (i,j,T,v,w)).Nonempty
    · obtain ⟨A,hA⟩ := hn
      obtain ⟨hij,hv,_⟩ := (mem_filter.mp hA).2
      have diff : ∃ a ∈ i.val, a ∉ j.val := by
        by_contra! h
        exact hij (Subtype.ext (eq_of_subset_of_card_le h (by rw [i.prop,j.prop])))
      have hcost : d + 6*d ≤ d/4 * (d/4) := by
        have h₁ : 64 ≤ d/4 := by omega
        have h₂ : d ≤ 4*(d/4)+3 := by omega
        nlinarith
      apply observations_bound diff T hv w hcost
      intro A hA a
      have hlt : 10 * rk (pencil A i (v a) + pull (pencil A j (w a)) T) ≤ d :=
        (mem_filter.mp hA).2.2.2 a
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [observations, map_add, symmForm_pull]
      change rk (pencil A i (v a) + pull (pencil A j (w a)) T) + 2*(d/4) ≤ d
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn]

theorem exists_quadratics {e : ℕ} (he : 4 * finrank F E ≤ e/2 * (e/2))
    (hd : 256 ≤ finrank F E) (hi : Fintype.card (Kind I) ≤ 2 ^ finrank F E) :
    ∃ A : I → Tensor E, Property1 A e ∧ Property2 A := by
  by_contra! h
  have h₁ := fail_one he (by omega) hi
  have h₂ := fail_two hd hi
  have hsub : (univ : Finset (I → Tensor E)) ⊆
      (univ.filter fun A => ¬Property1 A e) ∪ (univ.filter fun A => ¬Property2 A) := by
    intro A _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact or_iff_not_imp_left.mpr fun ha => h A (not_not.mp ha)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ] at hu
  have := Fintype.card_pos (α := I → Tensor E)
  omega

#print axioms polar_identity
#print axioms exists_quadratics

end K2.Catalogue
