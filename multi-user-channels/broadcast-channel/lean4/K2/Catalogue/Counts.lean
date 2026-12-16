module

public import K2.Catalogue.Colour
public import K2.Catalogue.Radical

@[expose] public section

/-! The exact free-label count and the alternating-matrix tail in Broadcast core, §§1–2. -/

open Finset Module
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 1024

section Labels

variable {G V C : Type*} [Fintype G] [Fintype V] (P : G → Equiv.Perm V)
    (J : Finset (G × V)) {D : ℕ} (z : V → C)

private def fillChart (f : ↥(slots J D) → C) (i : V) : Word G → C
  | [] => z i
  | l :: w =>
    if covered P J l i then fillChart f (move P l i) w
    else
      let e := (l.1, if l.2 then (P l.1).symm i else i)
      if h : (e, l.2, w) ∈ slots J D then f ⟨_, h⟩ else z i

/-- Before imposing predicates every choice of omitted directed suffix entries
gives a different full label word, including on loops and inverse ports. -/
theorem eligible_card_eq [Fintype C] {b : ℕ} (hc : Fintype.card C = 2 ^ b) :
    (eligible P J (D := D) (fun _ => True) z).card =
      2 ^ (b * (2 * (Fintype.card G * Fintype.card V - J.card) * (short G D).card)) := by
  refine le_antisymm (eligible_card P J _ z hc) ?_
  let code := fun f : ↥(slots J D) → C => labels D (fillChart P J z f)
  have legalCode (f) : code f ∈ eligible P J (D := D) (fun _ => True) z := by
    refine mem_filter.mpr ⟨mem_univ _, fillChart P J z f, ⟨fun i => ?_, ?_⟩, fun _ => trivial, rfl⟩
    · rw [fillChart]
    · intro l i hi w _
      rw [fillChart, ite_eq_left hi]
  have inj : Function.Injective code := by
    intro f g h
    funext p
    obtain ⟨⟨⟨a,i⟩,t,w⟩,hp⟩ := p
    have hj : (a,i) ∉ J := mem_compl.mp (mem_product.mp hp).1
    let u : ↥(short G D) := ⟨w, (mem_product.mp (mem_product.mp hp).2).2⟩
    cases t with
    | false =>
      have e := congrArg (fun L => (L (a,false) i).2.2 u) h
      simpa [code, labels, fillChart, covered, hj, u, hp] using e
    | true =>
      have e := congrArg (fun L => (L (a,true) (P a i)).2.1 u) h
      simpa [code, labels, fillChart, covered, hj, u, hp] using e
  have h := card_le_card_of_injOn (s := univ) code (fun f _ => legalCode f) inj.injOn
  simpa only [card_univ, Fintype.card_fun, Fintype.card_coe, hc, ← pow_mul, slots_card] using h

/-- Counting a letter and its suffix together saves another factor of `s`. -/
theorem partial_bounds [Fintype C] {s b : ℕ} (test : (↥(words G D) → Prop) → Prop)
    (hc : Fintype.card C = 2^b) (hs : 0 < s) (hw : (words G D).card ≤ s)
    (hJ : (Fintype.card G * Fintype.card V - J.card) * s^10 ≤
      2 * Fintype.card G * Fintype.card V) :
    (unsafeRoots P J D).card * s^9 ≤ 2 * Fintype.card V ∧
    ∀ z : V → C, ((eligible P J test z).card : ℝ) ≤
      (2:ℝ) ^ (2 * (b:ℝ) * Fintype.card V / (s:ℝ)^9) := by
  have count : 2 * Fintype.card G * (short G D).card ≤ s := by
    have h : ((univ : Finset (Letter G)) ×ˢ short G D).card ≤ (words G D).card := by
      apply card_le_card_of_injOn (fun p : Letter G × Word G => p.1 :: p.2)
      · intro p hp
        exact (mem_words _).mpr ((mem_short _).mp (mem_product.mp hp).2)
      · rintro ⟨l,w⟩ _ ⟨l',w'⟩ _ h
        simpa using h
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm _ 2] at h
    exact h.trans hw
  have budget : (slots J D).card * s^9 ≤ 2 * Fintype.card V := by
    rw [slots_card]
    apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ = 2 * ((Fintype.card G * Fintype.card V - J.card) * s^10) * (short G D).card := by ring
      _ ≤ 2 * (2 * Fintype.card G * Fintype.card V) * (short G D).card := by gcongr
      _ = 2 * Fintype.card V * (2 * Fintype.card G * (short G D).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
  refine ⟨(Nat.mul_le_mul_right _ (show (unsafeRoots P J D).card ≤ (slots J D).card from
    card_image_le)).trans budget, fun z => ?_⟩
  have hz := eligible_card P J test z hc
  rw [← slots_card] at hz
  apply (show ((eligible P J test z).card : ℝ) ≤ (2:ℝ)^(b * (slots J D).card)
    by exact_mod_cast hz).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show b * (slots J D).card * s^9 ≤ 2*b*Fintype.card V by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ budget).trans_eq (by ring))

end Labels

section Collisions

variable {V : Type*} [Fintype V] (K : Type*) [Field K] (p : V → V) (S : Finset V)

def collisionMap : (V → K) →ₗ[K] (↥S → K) where
  toFun z i := z i.val - z (p i.val)
  map_add' x y := by ext i; simp; abel
  map_smul' a x := by ext i; simp [mul_sub]

theorem collision_card_eq [Fintype K] :
    (collisions K p S).card =
      Fintype.card K ^ finrank K (LinearMap.ker (collisionMap K p S)) := by
  let L := collisionMap K p S
  have h (z : V → K) : z ∈ LinearMap.ker L ↔ ∀ i ∈ S, z i = z (p i) := by
    rw [LinearMap.mem_ker]
    exact ⟨fun e i hi => sub_eq_zero.mp (congrFun e ⟨i,hi⟩),
      fun e => funext fun i => sub_eq_zero.mpr (e i.val i.prop)⟩
  let _ := Fintype.ofFinite (LinearMap.ker L)
  rw [← Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L)]
  change _ = Fintype.card {z : V → K // z ∈ LinearMap.ker L}
  rw [Fintype.card_subtype]
  simp only [collisions, h]

/-- A permutation gives paths and cycles. Choosing the larger downhill
forest in `collision_half` also proves this rank bound for arbitrary maps. -/
theorem collision_rank [Fintype K] (hm : ∀ i ∈ S, p i ≠ i) :
    S.card ≤ 2 * finrank K (LinearMap.range (collisionMap K p S)) := by
  obtain ⟨k,hk,hs,hc⟩ := collision_half (C := K) p S hm
  rw [collision_card_eq, Nat.pow_le_pow_iff_right Fintype.one_lt_card] at hc
  have h := (collisionMap K p S).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega

end Collisions

section Radical

variable {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E] [Fintype E]

private def frames (B : Form E) (k : ℕ) : Finset (Fin k → E) :=
  univ.filter fun v => LinearIndependent F v ∧ ∀ i, B (v i) = 0

omit [FiniteDimensional F E] in
private theorem frames_lower (B : Form E) {k : ℕ} (hk : k ≤ finrank F (LinearMap.ker B)) :
    2^(k*k) ≤ (frames B k).card * 2^k := by
  let U := LinearMap.ker B
  let f : {v : Fin k → U // LinearIndependent F v} → ↥(frames B k) := fun v =>
    ⟨U.subtype ∘ v.val, mem_filter.mpr ⟨mem_univ _, v.prop.map' U.subtype U.ker_subtype,
      fun i => LinearMap.mem_ker.mp (v.val i).prop⟩⟩
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have h := Nat.card_le_card_of_injective f inj
  rw [card_linearIndependent hk, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  calc
    2^(k*k) = ∏ _ : Fin k, 2^k := by rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
    _ ≤ ∏ i : Fin k, (2^finrank F U - 2^i.val) * 2 := by
      apply prod_le_prod
      intro i _
      have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val+1 ≤ k from i.isLt)
      rw [pow_succ] at hi
      have hu : 2^k ≤ 2^finrank F U := Nat.pow_le_pow_right (by decide) hk
      omega
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ h

variable (S : Finset (Form E)) (P : Form E →ₗ[F] Form E)
    (shift : ∀ B, ∃ H, P H = symmForm B ∧ ∀ A ∈ S, A + H ∈ S)

private def vanishing {k : ℕ} (v : Fin k → E) :=
  S.filter fun A => ∀ i, P A (v i) = 0

include shift in
/-- Releasing the first row of a prescribed radical frame makes available
every functional annihilating the frame, while keeping the other rows zero. -/
private theorem release_row {k : ℕ} {v : Fin (k+1) → E} (hv : LinearIndependent F v) :
    (vanishing S P v).card * 2^finrank F E ≤
      (vanishing S P (v ∘ Fin.succ)).card * 2^(k+1) := by
  let U := Submodule.span F (Set.range v)
  let _ : Fintype U.dualAnnihilator := Fintype.ofFinite _
  have hc : Fintype.card U.dualAnnihilator * 2^(k+1) = 2^finrank F E := by
    have hu : finrank F U = k+1 := by simpa only [Fintype.card_fin] using finrank_span_eq_card hv
    rw [binary_card, ← pow_add, add_comm, ← hu, Subspace.finrank_add_finrank_dualAnnihilator_eq]
  obtain ⟨φ,hφ⟩ := interpolate hv (fun i => if i = 0 then (1:F) else 0)
  choose H hH hS using fun l : U.dualAnnihilator => shift (φ.smulRight l.val)
  let pack := fun p : ↥(vanishing S P v) × U.dualAnnihilator => p.1.val + H p.2
  have row (p) (i) : P (pack p) (v i) = if i = 0 then p.2.val else 0 := by
    have hz : p.2.val (v i) = 0 := (Submodule.mem_dualAnnihilator _).mp p.2.prop _
      (Submodule.subset_span (Set.mem_range_self i))
    unfold pack
    rw [map_add, LinearMap.add_apply, (mem_filter.mp p.1.prop).2, zero_add, hH]
    ext x
    simp only [symmForm_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, hz, smul_zero,
      add_zero, hφ]
    split <;> simp
  have inj : Function.Injective pack := by
    intro p q h
    have he : p.2 = q.2 := by
      apply Subtype.ext
      simpa only [row, ite_true] using congrArg (fun A => P A (v 0)) h
    unfold pack at h
    rw [he] at h
    refine Prod.ext (Subtype.ext ?_) he
    ext x y
    exact add_right_cancel (congrArg (fun A : Form E => A x y) h)
  have bound : (univ : Finset (↥(vanishing S P v) × U.dualAnnihilator)).card ≤
      (vanishing S P (v ∘ Fin.succ)).card := by
    apply card_le_card_of_injOn pack _ inj.injOn
    intro p _
    refine mem_filter.mpr ⟨hS _ _ (mem_filter.mp p.1.prop).1, fun i => ?_⟩
    rw [Function.comp_apply, row, ite_eq_right (Fin.succ_ne_zero _)]
  rw [card_univ, Fintype.card_prod, Fintype.card_coe] at bound
  rw [← hc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

include shift in
private theorem frame_cost {k : ℕ} {v : Fin k → E} (hv : LinearIndependent F v) :
    (vanishing S P v).card * 2^(finrank F E * k) ≤ S.card * 2^((k+1).choose 2) := by
  induction k with
  | zero => simp [vanishing]
  | succ k ih =>
    have ht := ih (hv.comp Fin.succ (Fin.succ_injective _))
    rw [Nat.mul_succ, pow_add, Nat.choose_succ_succ (k+1) 1, Nat.choose_one_right, pow_add]
    calc
      _ = (vanishing S P v).card * 2^finrank F E * 2^(finrank F E * k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (release_row S P shift hv)
      _ = (vanishing S P (v ∘ Fin.succ)).card * 2^(finrank F E * k) * 2^(k+1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

include shift in
private theorem radical_count (k : ℕ) :
    (S.filter fun A => k ≤ finrank F (LinearMap.ker (P A))).card * 2^(k*(k-3)/2) ≤ S.card := by
  have total : (∑ A ∈ S, (frames (P A) k).card) ≤ S.card * 2^((k+1).choose 2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(finrank F E * k) by positivity)
    simp only [frames, card_filter]
    rw [sum_comm, sum_mul]
    calc
      _ ≤ ∑ _ : Fin k → E, S.card * 2^((k+1).choose 2) := by
        apply sum_le_sum
        intro v _
        by_cases hv : LinearIndependent F v
        · simp only [hv, true_and, ← card_filter]
          exact frame_cost S P shift hv
        · simp [hv]
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, binary_card (E := E),
          ← pow_mul, smul_eq_mul, mul_comm]
  by_cases hk : k < 3
  · simpa only [Nat.sub_eq_zero_of_le hk.le, mul_zero, Nat.zero_div, pow_zero, mul_one]
      using card_filter_le S (fun A => k ≤ finrank F (LinearMap.ker (P A)))
  have budget : k*(k-3)/2 + ((k+1).choose 2 + k) ≤ k*k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_sub, Nat.add_mul, one_mul, Nat.mul_comm k 3]
    have h : 3*k ≤ k*k := Nat.mul_le_mul_right _ (by omega)
    omega
  let bad := S.filter fun A => k ≤ finrank F (LinearMap.ker (P A))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^((k+1).choose 2 + k) by positivity)
  calc
    _ ≤ bad.card * 2^(k*k) := by
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) budget)
    _ ≤ ∑ A ∈ bad, (frames (P A) k).card * 2^k := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun A hA => frames_lower _ (mem_filter.mp hA).2
    _ ≤ _ := by
      rw [← sum_mul, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (filter_subset _ _)).trans total)

/-- The broadcast core tail for a uniform alternating matrix. Natural subtraction only
strengthens the vacuous bound for `k < 3`. -/
theorem alternating_radical_bound (k : ℕ) :
    let S := univ.filter fun A : Form E => ∀ x, A x x = 0
    (S.filter fun A => k ≤ finrank F (LinearMap.ker A)).card * 2^(k*(k-3)/2) ≤ S.card := by
  intro S
  refine radical_count S LinearMap.id (fun B => ⟨symmForm B, rfl, ?_⟩) k
  intro A hA
  refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, (mem_filter.mp hA).2, symmForm_alt, add_zero]

/-- Same bound in the catalogue's actual sample space of unrestricted
bilinear coefficients, before polarizing each contraction. -/
theorem polar_radical_bound (k : ℕ) :
    (univ.filter fun A : Form E => k ≤ finrank F (LinearMap.ker (symmForm A))).card *
      2^(k*(k-3)/2) ≤ Fintype.card (Form E) := by
  rw [← card_univ]
  exact radical_count univ symmForm (fun B => ⟨B, rfl, fun _ _ => mem_univ _⟩) k

end Radical

#print axioms eligible_card_eq
#print axioms partial_bounds
#print axioms collision_card_eq
#print axioms collision_rank
#print axioms alternating_radical_bound
#print axioms polar_radical_bound

end K2.Catalogue
