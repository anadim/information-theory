module

public import K2.FourierPorts
public import K2.FourierRouting

@[expose] public section

/-! Turn a permutation of changed ports into a common partial assignment
on the original positive ports, then use both lists of chart comparisons. -/

noncomputable section

open Finset Module
open scoped Classical

namespace K2.FourierPFR

open Catalogue

variable {P I E L J κ : Type} [Fintype P] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module F E] [Fintype E]

def signSlot (site : P ↪ I × Bool) (p : P) := (site p).2

def active (site : P ↪ I × Bool) (b : Bool) (S : Finset P) : Finset I :=
  (S.filter fun p => (site p).2 = b).image fun p => (site p).1

omit [Fintype I] [Fintype P] in
theorem mem_active {site : P ↪ I × Bool} {b : Bool} {S : Finset P} {i : I} :
    i ∈ active site b S ↔ ∃ p ∈ S, site p = (i,b) := by
  rw [active, mem_image]
  simp only [mem_filter, Prod.ext_iff]
  grind

def pad (site : P ↪ I × Bool) (b : Bool) : (P → E) →ₗ[F] (I → E) :=
  LinearMap.pi fun i => if h : ∃ p, site p = (i,b) then LinearMap.proj h.choose else 0

omit [Fintype I] [Fintype E] in
theorem pad_apply {site : P ↪ I × Bool} {b : Bool} {i : I} {p : P}
    (h : site p = (i,b)) (x : P → E) : pad site b x i = x p := by
  have he : ∃ p, site p = (i,b) := ⟨p,h⟩
  simp only [pad, LinearMap.pi_apply, dite_eq_left he, LinearMap.proj_apply,
    site.injective (he.choose_spec.trans h.symm)]

def raw (site : P ↪ I × Bool) (s : P → Bool) : Shore I E (Upper P E) where
  anc := (pad site false).comp (slots s)
  other := (pad site true).comp (slots (opp s))
  src := active site false univ
  tgt := active site true univ

/-- Neither player needs the chart producing the space, only its U projection. -/
def coarse (site : P ↪ I × Bool) (s : P → Bool) (V : Submodule F (Upper P E)) : Shore I E V where
  anc := (raw site s).anc.domRestrict V
  other := (raw site s).other.domRestrict V
  src := active site false univ
  tgt := active site true univ

omit [Fintype I] [DecidableEq I] [Fintype E] [Fintype P] in
theorem map_rank (H : Submodule F (Word P E)) (L : Upper P E →ₗ[F] (I → E)) :
    rk (L.domRestrict (H.map upper)) = rk ((L.comp upper).domRestrict H) := by
  rw [rk, rk, LinearMap.range_domRestrict, LinearMap.range_domRestrict, Submodule.map_comp]

theorem coarse_ready (site : P ↪ I × Bool) (s : P → Bool)
    (H : Submodule F (Word P E)) {r : ℕ}
    (hmiss : finrank F E * (active site false univ)ᶜ.card ≤ r)
    (ha : finrank F E * Fintype.card P ≤ rk (coords s H) + r) :
    (coarse site s (H.map upper)).Ready r := by
  refine ⟨hmiss,?_,?_⟩
  · let T := univ.filter fun p => (site p).2 = false
    let a := (raw site s (E := E)).anc
    have h := rank_control ((a.comp upper).domRestrict H) (coords s H) T (by
      intro x hx _ i hi
      have he : site i = ((site i).1,false) := Prod.ext rfl (mem_filter.mp hi).2
      have hz : pad site false (coords s H x) (site i).1 = 0 := congrFun hx _
      rwa [pad_apply he] at hz)
    have hc : (active site false univ).card ≤ T.card := card_image_le
    change finrank F E * (active site false univ).card ≤ rk (a.domRestrict (H.map upper)) + r
    rw [map_rank]
    apply (Nat.mul_le_mul_left _ hc).trans
    omega
  · intro x i hi
    have hn : ¬∃ p, site p = (i,false) := fun ⟨p,hp⟩ => hi (mem_active.mpr ⟨p,mem_univ _,hp⟩)
    simp [coarse,raw,pad,hn]

def Transfer (I : Type) (H : Submodule F (Word P E)) (V : Submodule F (Upper P E)) (u : ℕ) :=
  ∀ L : Upper P E →ₗ[F] (I → E), rk (L.domRestrict V) ≤ rk ((L.comp upper).domRestrict H) + u

omit [Fintype I] [DecidableEq I] in
theorem chart_transfer [DecidableEq (Word P E)] (I : Type)
    {A R : Finset (Word P E)} (q t : Shifts P E)
    {N : ℝ} {u : ℕ} {a b : Word P E} {H V : Submodule F (Word P E)}
    (hN : 0 < N) (hR : R ⊆ A.image (chart q))
    (ha : InPatch N R a H) (hs : N / 2^u ≤ R.card)
    (hb : InPatch N (A.image (chart t)) b V) : Transfer I H (V.map upper) u := by
  intro L
  rw [map_rank]
  apply projected_rank upper (shift (q+t)) (vertical _) R hN ha (b := b) _ hs
  refine ⟨hb.1,fun x hx => hb.2 _ ?_⟩
  rw [← chart_change_image q t A]
  exact image_mono (chart (q+t)) hR hx

omit [Fintype I] in
theorem link_cost (site : P ↪ I × Bool) (s : P → Bool)
    {H : Submodule F (Word P E)} {V : Submodule F (Upper P E)} {u : ℕ}
    (htransfer : Transfer I H V u) {S : Finset P} (σ : Equiv.Perm S) (T : S → E ≃ₗ[F] E)
    (C : Finset I) (f : I → I) (U : I → E ≃ₗ[F] E)
    (hl : ∀ i ∈ C, ∃ p : S, site p = (i,false) ∧ site (σ p) = (f i,true) ∧ U i = T p) :
    rk ((coarse site s V).errors C f U) ≤ rk (errorMap S s H σ T) + u := by
  let a := (raw site s (E := E)).errors C f U
  have he : (coarse site s V).errors C f U = a.domRestrict V := by
    refine LinearMap.ext fun x => funext fun i => ?_
    by_cases hi : i ∈ C
    · rw [Shore.errors_apply _ hi, LinearMap.domRestrict_apply]
      exact ((raw site s).errors_apply hi f U x.val).symm
    · simp [a,Shore.errors,hi]
  rw [he]
  apply (htransfer a).trans
  apply Nat.add_le_add_right
  apply rk_of_kernel
  intro x hx
  funext i
  by_cases hi : i ∈ C
  · obtain ⟨p,hp,hq,hU⟩ := hl i hi
    change (raw site s).errors C f U (upper x.val) i = 0
    rw [Shore.errors_apply _ hi,hU]
    have he := congrFun hx p
    rw [errorMap, Pencil.discrepancy_apply] at he
    simp only [raw,LinearMap.comp_apply,pad_apply hp,pad_apply hq]
    exact he
  · simp [a,Shore.errors,hi]

omit [Fintype I] in
theorem comparison_links (site : P ↪ I × Bool) (label : I × Bool → L) (name : I → κ)
    (hname : ∀ i j, label (i,false) = label (j,true) → name j = name i)
    {H K : Submodule F (Word P E)} {V W : Submodule F (Upper P E)} {u : ℕ}
    (ha : Transfer I H V u) (hb : Transfer I K W u) {S : Finset P} {w : ℝ}
    (h : Compared S (label ∘ site) (signSlot site) H K w) :
    ∃ links : Links I E, TagBound links (coarse site (signSlot site) V)
      (coarse site (opp (signSlot site)) W) name (fun i => label (i,false))
        (fun i => label (i,true)) (active site false S) (w+u) := by
  obtain ⟨σ,T,U,bad,hx,hy,hw,ht⟩ := h
  let C := (active site false S).filter fun i => ∃ p : S, site p = (i,false) ∧ p ∉ bad
  have hc (i : I) (hi : i ∈ C) : ∃ p : S, site p = (i,false) ∧ p ∉ bad :=
    (mem_filter.mp hi).2
  let p (i : I) (hi : i ∈ C) := (hc i hi).choose
  let f (i : I) := if hi : i ∈ C then (site (σ (p i hi))).1 else i
  let lift (T : S → E ≃ₗ[F] E) (i : I) :=
    if hi : i ∈ C then T (p i hi) else LinearEquiv.refl F E
  have hsrc (i : I) (hi : i ∈ C) : site (p i hi) = (i,false) := (hc i hi).choose_spec.1
  have htgt (i : I) (hi : i ∈ C) : site (σ (p i hi)) = (f i,true) := by
    have hn := (ht (p i hi) (hc i hi).choose_spec.2).2
    simp only [signSlot,hsrc i hi] at hn
    exact Prod.ext (by simp [f,hi]) (by simpa using Ne.symm hn)
  have hl (i : I) (hi : i ∈ C) : label (i,false) = label (f i,true) := by
    rw [← hsrc i hi,← htgt i hi]
    exact (ht (p i hi) (hc i hi).choose_spec.2).1
  have hsa (i : I) (hi : i ∈ C) : i ∈ active site false univ :=
    mem_active.mpr ⟨_,mem_univ _,hsrc i hi⟩
  have hta (i : I) (hi : i ∈ C) : f i ∈ active site true univ :=
    mem_active.mpr ⟨_,mem_univ _,htgt i hi⟩
  have hs : active site false S \ C ⊆ bad.image (fun p => (site p.val).1) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨x,hx,hxi⟩ := mem_active.mp hi
    refine mem_image.mpr ⟨⟨x,hx⟩,?_,congrArg Prod.fst hxi⟩
    exact by_contra fun h' => hn (mem_filter.mpr ⟨hi,⟨x,hx⟩,hxi,h'⟩)
  have hlift (T : S → E ≃ₗ[F] E) (i : I) (hi : i ∈ C) :
      ∃ r : S, site r = (i,false) ∧ site (σ r) = (f i,true) ∧ lift T i = T r :=
    ⟨p i hi,hsrc i hi,htgt i hi,by simp [lift,hi]⟩
  refine ⟨⟨C,f,lift T,lift U⟩,
    ⟨fun i => hsa i,fun i => hsa i,hta,hta,fun i hi => hname _ _ (hl i hi),hl⟩,?_,?_,?_⟩
  · have hcard := (card_le_card hs).trans card_image_le
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity))
      (hw.trans (le_add_of_nonneg_right (by positivity)))
  · have he := link_cost site (signSlot site) ha σ T C f (lift T) (hlift T)
    exact le_trans (by exact_mod_cast he) (add_le_add_left hx (u:ℝ))
  · have he := link_cost site (opp (signSlot site)) hb σ U C f (lift U) (hlift U)
    exact le_trans (by exact_mod_cast he) (add_le_add_left hy (u:ℝ))

def frozen [DecidableEq J] (L : List (P → J)) : Finset P :=
  univ.filter fun i => ∀ a ∈ L, ∀ b ∈ L, a i = b i

variable [DecidableEq J] [DecidableEq P]

omit [Fintype I] in
theorem cover_frozen (site : P ↪ I × Bool) (τ : P → J) (A B : List (P → J)) :
    (active site false univ \ univ.biUnion (fun t : ↥(A++B).toFinset =>
      active site false (changed τ t.val))).card ≤ (frozen A ∩ frozen B).card := by
  apply le_trans _ (card_image_le (s := frozen A ∩ frozen B) (f := fun p => (site p).1))
  apply card_le_card
  intro i hi
  obtain ⟨hs,hm⟩ := mem_sdiff.mp hi
  obtain ⟨p,_,hp⟩ := mem_active.mp hs
  have he (α : P → J) (ha : α ∈ A ++ B) : α p = τ p := by
    by_contra hn
    apply hm
    refine mem_biUnion.mpr ⟨⟨α,List.mem_toFinset.mpr ha⟩,mem_univ _,?_⟩
    exact mem_active.mpr ⟨p,by simpa [changed] using Ne.symm hn,hp⟩
  exact mem_image.mpr ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun a ha b hb =>
    (he a (List.mem_append_left B ha)).trans (he b (List.mem_append_left B hb)).symm⟩,
    mem_filter.mpr ⟨mem_univ _,fun a ha b hb =>
    (he a (List.mem_append_right A ha)).trans (he b (List.mem_append_right A hb)).symm⟩⟩,
    congrArg Prod.fst hp⟩

theorem both_lists [DecidableEq L] (site : P ↪ I × Bool) (label : I × Bool → L)
    (name : I → κ) (hname : ∀ i j, label (i,false) = label (j,true) → name j = name i)
    (τ : P → J) (A B : List (P → J)) (hne : A ≠ [])
    {H K : Submodule F (Word P E)} {V W : Submodule F (Upper P E)} {u r : ℕ} {w : ℝ}
    (ha : Transfer I H V u) (hb : Transfer I K W u)
    (hA : (coarse site (signSlot site) V).Ready r)
    (hB : (coarse site (opp (signSlot site)) W).Ready r)
    (hf : finrank F E * (frozen A ∩ frozen B).card ≤ r)
    (hw : 0 ≤ w) (hbudget : ⌊((A.length+B.length : ℕ) : ℝ) * (w+u)⌋₊ ≤ r)
    (hc : ∀ α ∈ A ++ B, Compared (changed τ α) (label ∘ site) (signSlot site) H K w) :
    finrank F E * Fintype.card I ≤ finrank F E *
      (goodLinks ((coarse site (signSlot site) V).predict name)
        ((coarse site (opp (signSlot site)) W).predict name)
          (fun i => label (i,false)) (fun i => label (i,true))).card + 55*r := by
  let T := (A++B).toFinset
  have : Nonempty ↥T := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hne
    exact ⟨⟨a,List.mem_toFinset.mpr (List.mem_append_left B ha)⟩⟩
  apply tagged_agreement _ _ _ _ _ hA hB
    (fun t : ↥T => active site false (changed τ t.val)) _ _ (w := w+u)
  · exact fun t => comparison_links site label name hname ha hb (hc _ (List.mem_toFinset.mp t.prop))
  · exact (Nat.mul_le_mul_left _ (cover_frozen site τ A B)).trans hf
  · apply le_trans _ hbudget
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe, Nat.cast_le, ← List.length_append]
    exact List.toFinset_card_le _

end K2.FourierPFR

#print axioms K2.FourierPFR.coarse_ready
#print axioms K2.FourierPFR.comparison_links
#print axioms K2.FourierPFR.both_lists
