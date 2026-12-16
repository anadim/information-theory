module

public import K2.FourierShear
public import K2.BlockPencils2

@[expose] public section

/-! Broadcast core, section 4.2. Physical slots are in the order
`((u₀,w₀),(u₁,w₁))`. Only the *output* coordinates of the four
linear maps in the pencil are restricted to the changed ports. -/

noncomputable section

open Finset Module
open scoped Classical

namespace K2.FourierPFR

abbrev Word (P E : Type) := P → (E × E) × (E × E)
abbrev Upper (P E : Type) := P → E × E
abbrev Index (L J : Type) := L × J × Bool
abbrev Kind (L J : Type) := {t : Finset (Index L J) // t.card = 2}

variable {P E L J : Type} [AddCommGroup E] [Module F E]

def upper : Word P E →ₗ[F] Upper P E where
  toFun x i := ((x i).1.1,(x i).2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slots (s : P → Bool) : Upper P E →ₗ[F] (P → E) :=
  LinearMap.pi fun i => (if s i then LinearMap.snd F E E else LinearMap.fst F E E).comp
    (LinearMap.proj i)

def opp (s : P → Bool) (i : P) := !(s i)

@[simp] theorem opp_opp (s : P → Bool) : opp (opp s) = s := by funext i; simp [opp]

def coords (s : P → Bool) (H : Submodule F (Word P E)) := ((slots s).comp upper).domRestrict H

def originalW (s : P → Bool) (x : Word P E) (i : P) :=
  if s i then (x i).2.2 else (x i).1.2

def Anchored (s : P → Bool) (A : Finset (Word P E)) :=
  ∀ x ∈ A, ∀ y ∈ A, slots s (upper x) = slots s (upper y) →
    originalW s x = originalW s y → x = y

abbrev Shifts (P E : Type) := P → Bool → E → E

def shift (q : Shifts P E) (x : Upper P E) : Word P E :=
  fun i => ((0,q i true (x i).2), (0,q i false (x i).1))

theorem vertical (q : Shifts P E) (x : Upper P E) : upper (shift q x) = 0 := rfl

def chart (q : Shifts P E) := shear upper (shift q)

theorem chart_involutive (q : Shifts P E) : Function.Involutive (chart q) :=
  shear_involutive (upper (P := P) (E := E)) (shift q) (vertical q)

theorem chart_change (q t : Shifts P E) (x : Word P E) : chart (q+t) (chart q x) = chart t x := by
  have hadd (u : Upper P E) : shift (q+t) u = shift q u + shift t u := by
    funext i
    simp [shift]
  have he : chart (q+t) (chart q x) = chart q (chart q x) + shift t (upper x) := by
    simp [chart, shear, vertical, hadd, add_assoc]
  rw [he, chart_involutive q x]
  rfl

theorem chart_change_image [DecidableEq (Word P E)] (q t : Shifts P E) (A : Finset (Word P E)) :
    (A.image (chart q)).image (chart (q+t)) = A.image (chart t) := by
  rw [image_image]
  simp only [Function.comp_def, chart_change]

variable [Fintype P] [Fintype E]

def volume (P E : Type) [Fintype P] [AddCommGroup E] [Module F E] : ℝ :=
  2^(2 * (finrank F E * Fintype.card P))

omit [Fintype E] in
theorem volume_pos : 0 < volume P E := by unfold volume; positivity

theorem word_card [DecidableEq P] : (Fintype.card (Word P E) : ℝ) = volume P E ^ 2 := by
  simp only [Word, Fintype.card_fun, Fintype.card_prod, binary_card (X := E), volume,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul]
  congr 1
  ring

theorem anchored_size [DecidableEq (Word P E)] {s : P → Bool} {A : Finset (Word P E)}
    (hA : Anchored s A)
    (q : Shifts P E) : ((A.image (chart q)).card : ℝ) ≤ volume P E := by
  let f : ↥A → (P → E) × (P → E) := fun x => (slots s (upper x.val), originalW s x.val)
  have hi : Function.Injective f := fun x y h => Subtype.ext
    (hA _ x.prop _ y.prop (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, binary_card (X := E),
    ← pow_mul, ← pow_add, ← two_mul] at hc
  rw [card_image_of_injective _ (chart_involutive q).injective, volume]
  exact_mod_cast hc

theorem chart_anchors [DecidableEq (Word P E)] {s : P → Bool} {A R : Finset (Word P E)}
    (hA : Anchored s A)
    (q : Shifts P E) (hR : R ⊆ A.image (chart q)) {a : Word P E} {H : Submodule F (Word P E)}
    {u : ℕ} (ha : InPatch (volume P E) R a H) (hs : volume P E / 2^u ≤ R.card) :
    finrank F E * Fintype.card P ≤ rk (coords s H) + u := by
  apply anchor_rank R ha hs _ ((slots s).comp upper) (originalW s ∘ chart q)
  · intro x hx y hy he hw
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hR hx)
    obtain ⟨y,hy',rfl⟩ := mem_image.mp (hR hy)
    rw [Function.comp_apply, Function.comp_apply, chart_involutive q x,
      chart_involutive q y] at hw
    simp only [LinearMap.comp_apply, chart, shear, map_add, vertical, map_zero, add_zero] at he
    exact congrArg (chart q) (hA _ hx' _ hy' he hw)
  · rw [Fintype.card_fun, binary_card (X := E), ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_add, ← two_mul]
    exact le_rfl

section Pair

omit [Fintype E]

variable (d : E ≃ₗ[F] Dual F E) (l : P → E ≃ₗ[F] E)

def cross (x y : Word P E) (i : P) : F :=
  d (x i).1.2 (l i (y i).1.1) + d (x i).2.2 (l i (y i).2.1)

def phase : Word P E →ₗ[F] Word P E →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ∑ i, (cross d l x y i + cross d l y x i))
    (by intros; rw [← sum_add_distrib]; apply sum_congr rfl; intros; simp [cross]; abel)
    (by intros; rw [Finset.smul_sum]; apply sum_congr rfl; intros; simp [cross, mul_add])
    (by intros; rw [← sum_add_distrib]; apply sum_congr rfl; intros; simp [cross]; abel)
    (by intros; rw [Finset.smul_sum]; apply sum_congr rfl; intros; simp [cross, mul_add])

theorem phase_symm : (phase d l).flip = phase d l := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [phase, LinearMap.flip_apply, LinearMap.mk₂_apply]
  exact sum_congr rfl fun _ _ => add_comm _ _

theorem phase_injective : Function.Injective (phase d l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  have he (v : (E × E) × (E × E)) :
      d (x i).1.2 (l i v.1.1) + d (x i).2.2 (l i v.2.1) +
        (d v.1.2 (l i (x i).1.1) + d v.2.2 (l i (x i).2.1)) = 0 := by
    have h := LinearMap.congr_fun hx (Pi.single i v)
    simp only [phase, LinearMap.mk₂_apply, LinearMap.zero_apply] at h
    rw [sum_eq_single i (fun j _ hj => by simp [cross, Pi.single_eq_of_ne hj])
      (by simp)] at h
    simpa [cross] using h
  have hw (w : E) (hh : ∀ v, d w (l i v) = 0) : w = 0 := by
    apply d.injective
    rw [map_zero]
    ext v
    obtain ⟨v,rfl⟩ := (l i).surjective v
    exact hh v
  have hu (u : E) (hh : ∀ v, d v (l i u) = 0) : u = 0 := by
    apply (l i).injective
    rw [map_zero]
    apply (Module.forall_dual_apply_eq_zero_iff F _).mp
    intro f
    obtain ⟨v,rfl⟩ := d.surjective f
    exact hh v
  exact Prod.ext (Prod.ext (hu _ fun v => by simpa using he ((0,v),(0,0)))
    (hw _ fun v => by simpa using he ((v,0),(0,0))))
    (Prod.ext (hu _ fun v => by simpa using he ((0,0),(0,v)))
    (hw _ fun v => by simpa using he ((0,0),(v,0))))

end Pair

def pairKind (a : L) {j k : J} (h : j ≠ k) (s : Bool) : Kind L J :=
  ⟨{(a,j,s),(a,k,s)},by simp [h]⟩

theorem kind_equal {a b : L} {j k j' k' : J} {h : j ≠ k} {h' : j' ≠ k'} {s t : Bool}
    (he : pairKind a h s = pairKind b h' t) : a = b ∧ s = t := by
  have hm : (a,j,s) ∈ (pairKind b h' t).val := by rw [← he]; simp [pairKind]
  simp only [pairKind, mem_insert, mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨e,_,e'⟩|⟨e,_,e'⟩ <;> exact ⟨e,e'⟩

structure Catalogue (L J E : Type) [AddCommGroup E] [Module F E] where
  Q : Index L J → E → E
  d : E ≃ₗ[F] Dual F E
  D : Pencil.Family (Kind L J) E
  polar : ∀ a (j k : J) (h : j ≠ k) s v x y,
    let q := fun z => Q (a,j,s) z + Q (a,k,s) z
    d (q (x+y) - q x - q y) v = D (pairKind a h s) v x y

namespace Catalogue

variable (C : Catalogue L J E) (label : P → L) (τ α : P → J)

def pattern : Shifts P E := fun i s => C.Q (label i,τ i,s)

def changed (τ α : P → J) := univ.filter fun i => τ i ≠ α i

def kinds (s : P → Bool) (i : ↥(changed τ α)) :=
  pairKind (label i) (mem_filter.mp i.prop).2 (s i)

def incl (S : Finset P) : ↥S ↪ P := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype E] in
theorem mixed (a : L) {j k : J} (h : j ≠ k) (s : Bool) (v b x y : E) :
    let q := fun z => C.Q (a,j,s) z + C.Q (a,k,s) z
    C.d (q (b+(y+x)) - q (b+y) - (q (b+x) - q b)) v = C.D (pairKind a h s) v x y := by
  dsimp only
  have e₁ := C.polar a j k h s v x (b+y)
  have e₂ := C.polar a j k h s v x b
  dsimp only at e₁ e₂
  rw [show b+(y+x) = x+(b+y) by abel, add_comm b x]
  rw [map_add (C.D _ v x)] at e₁
  rw [← add_left_cancel_iff (a := C.D (pairKind a h s) v x b), ← e₁, ← e₂]
  simp only [map_sub, LinearMap.sub_apply]
  abel

variable (s : P → Bool) (l : P → E ≃ₗ[F] E)

def form (H K : Submodule F (Word P E)) (k : K) : Pencil.Form H :=
  let j := incl (changed τ α)
  Pencil.pencil (Pencil.scaled C.D (kinds label τ α s) (l ∘ j))
    (Pencil.scaled C.D (kinds label τ α (opp s)) (l ∘ j))
    (Pencil.ports j (coords s H)) (Pencil.ports j (coords (opp s) H))
    (Pencil.ports j (coords (opp s) K)) (Pencil.ports j (coords s K)) k

omit [Fintype P] [Fintype E] in
theorem shift_cross (b h x y : Word P E) (i : P) :
    let t := C.pattern label τ + C.pattern label α
    let δ := shearPolar upper (shift t) b h x
    let term := fun s : P → Bool =>
      let u := fun z => slots s (upper z) i
      C.d (t i (s i) (u b + (u x + u h)) - t i (s i) (u b + u x) -
        (t i (s i) (u b + u h) - t i (s i) (u b))) (l i (slots (opp s) (upper y) i))
    cross C.d l δ y i + cross C.d l y δ i = term s + term (opp s) := by
  dsimp only
  cases he : s i <;> simp [cross, shearPolar, shift, slots, upper, opp, he]
  exact add_comm _ _

omit [Fintype E] in
set_option maxHeartbeats 600000 in
theorem form_identity (b : Word P E) (H K : Submodule F (Word P E)) (k : K) (h x : H) :
    phase C.d l (shearPolar upper (shift (C.pattern label τ + C.pattern label α)) b h x) k =
      C.form label τ α s l H K k h x := by
  let t := C.pattern label τ + C.pattern label α
  let term (s : P → Bool) (i : P) :=
    let u := fun z => slots s (upper z) i
    C.d (t i (s i) (u b + (u x + u h)) - t i (s i) (u b + u x) -
      (t i (s i) (u b + u h) - t i (s i) (u b))) (l i (slots (opp s) (upper k) i))
  have he (s : P → Bool) :
      ∑ i, term s i = ∑ i : ↥(changed τ α),
        C.D (kinds label τ α s i) (l i (coords (opp s) K k i))
          (coords s H h i) (coords s H x i) := by
    rw [← sum_subset (subset_univ (changed τ α)) (f := term s) (by
      intro i _ hi
      have ei : τ i = α i := by simpa [changed] using hi
      have et (z : E) : t i (s i) z = 0 := by
        simp [t,pattern,ei,← ZModModule.sub_eq_add]
      simp [term,et])]
    rw [← sum_attach]
    exact sum_congr rfl fun i _ => C.mixed (label i) (mem_filter.mp i.prop).2 (s i) _ _ _ _
  rw [phase, LinearMap.mk₂_apply, form, Pencil.pencil_apply]
  calc
    _ = ∑ i, (term s i + term (opp s) i) := sum_congr rfl fun i _ =>
      C.shift_cross label τ α s l b h x k i
    _ = _ := by rw [sum_add_distrib, he, he, opp_opp]; rfl

theorem equation_six [DecidableEq (Word P E)] (A : Finset (Word P E)) {a b : Word P E}
    {H J' K : Submodule F (Word P E)} {N : ℝ} {u : ℕ} (hu : 1 ≤ u) (hN : 0 < N)
    (hA : InPatch N A a H)
    (hJ : InPatch N (A.image (chart (C.pattern label τ + C.pattern label α))) b J')
    (hsize : N / 2^u ≤ A.card) (hr : rk (restrictPair (phase C.d l) H K) ≤ 2*u) :
    ∃ T : Finset K, Pencil.Dense (6*u) T ∧
      ∀ k ∈ T, rk (C.form label τ α s l H K k) ≤ 4*u := by
  obtain ⟨T,ht,hr'⟩ := two_chart (phase C.d l) upper _ (vertical _) A hu hN hA hJ hsize hr
    (C.form label τ α s l H K) (C.form_identity label τ α s l a H K)
  rw [Nat.card_eq_fintype_card] at ht
  exact ⟨T,ht,hr'⟩

def errorMap (S : Finset P) (s : P → Bool) (H : Submodule F (Word P E))
    (σ : Equiv.Perm S) (T : S → E ≃ₗ[F] E) :=
  Pencil.discrepancy (Pencil.ports (incl S) (coords s H))
    (Pencil.ports (incl S) (coords (opp s) H)) σ T

def Compared (S : Finset P) (label : P → L) (s : P → Bool)
    (H K : Submodule F (Word P E)) (w : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm S) (T W : S → E ≃ₗ[F] E) (bad : Finset S),
    (rk (errorMap S s H σ T) : ℝ) ≤ w ∧
    (rk (errorMap S (opp s) K σ W) : ℝ) ≤ w ∧
    (finrank F E : ℝ) * bad.card ≤ w ∧
    ∀ i ∉ bad, label i = label (σ i) ∧ s i ≠ s (σ i)

omit [Fintype P] [Fintype E] in
theorem Compared.swap {S : Finset P} {label : P → L} {s : P → Bool}
    {H K : Submodule F (Word P E)} {w : ℝ} (h : Compared S label (opp s) K H w) :
    Compared S label s H K w := by
  obtain ⟨σ,T,W,B,hx,hy,hb,hk⟩ := h
  rw [opp_opp] at hy
  exact ⟨σ,W,T,B,hy,hx,hb,fun i hi => ⟨(hk i hi).1,fun he =>
    (hk i hi).2 (congrArg Bool.not he)⟩⟩

structure Parameters (d m u e R : ℕ) : Prop where
  lower : m ≤ R
  upper : R ≤ d * m
  defect : e * m ≤ R
  density : 6*u ≤ R

set_option maxHeartbeats 600000 in
theorem compare_chart [DecidableEq (Word P E)] (A : Finset (Word P E)) {a b : Word P E}
    {H J' K : Submodule F (Word P E)} {N : ℝ} {u e R : ℕ} (hu : 1 ≤ u) (hN : 0 < N)
    (hA : InPatch N A a H)
    (hJ : InPatch N (A.image (chart (C.pattern label τ + C.pattern label α))) b J')
    (hsize : N / 2^u ≤ A.card) (hr : rk (restrictPair (phase C.d l) H K) ≤ 2*u)
    (ha : finrank F E * Fintype.card P ≤ rk (coords s H) + u)
    (hp : finrank F E * Fintype.card P ≤ rk (coords (opp s) K) + u)
    (h₁ : Pencil.Property1 C.D e) (h₂ : Pencil.Property2 C.D)
    (hR : Parameters (finrank F E) (Fintype.card P) u e R) :
    Compared (changed τ α) label s H K (2^30 * Pencil.budget R (finrank F E) (Fintype.card P)) := by
  obtain ⟨G,hG,h₆⟩ := C.equation_six label τ α s l A hu hN hA hJ hsize hr
  let j := incl (changed τ α)
  let f := kinds label τ α s
  let g := kinds label τ α (opp s)
  have hd := hR.density
  have hg : Pencil.Dense R G := hG.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd))
  obtain ⟨σ,T,W,hx,hy,hb⟩ := Pencil.diagonal_pencils_bits C.D f g (l ∘ j) (l ∘ j)
    (Pencil.ports j (coords s H)) (Pencil.ports j (coords (opp s) H))
    (Pencil.ports j (coords (opp s) K)) (Pencil.ports j (coords s K))
    (Fintype.card_le_of_embedding j) hR.lower hR.upper hR.defect h₁ h₂
    (Pencil.project_anchors j _ (ha.trans (Nat.add_le_add_left (by omega) _)))
    (Pencil.project_anchors j _ (hp.trans (Nat.add_le_add_left (by omega) _)))
    hg (fun y hy => (h₆ y hy).trans (by omega))
  have hw : 2^22 * Pencil.budget R (finrank F E) (Fintype.card P) ≤
      2^30 * Pencil.budget R (finrank F E) (Fintype.card P) :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨σ,T,W,Pencil.mismatch f g σ,hx.trans hw,?_,hb,?_⟩
  · rw [errorMap, opp_opp]
    exact hy.trans hw
  · intro i hi
    have he : f i = g (σ i) := by simpa [Pencil.mismatch] using hi
    obtain ⟨hl,hs⟩ := kind_equal he
    exact ⟨hl,by rw [hs]; simp [opp]⟩

end Catalogue
end K2.FourierPFR

#print axioms K2.FourierPFR.phase_injective
#print axioms K2.FourierPFR.chart_anchors
#print axioms K2.FourierPFR.Catalogue.equation_six
#print axioms K2.FourierPFR.Catalogue.compare_chart
