module

public import K2.FourierWalk

@[expose] public section

/-! Broadcast core, section 4.3. Each shore prices a permutation solely on the
coarse space. The label-dependent witnesses are used to compare prices. -/

noncomputable section

open Finset Module

namespace K2.FourierPFR

variable {I E X Y Z κ : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup Z] [Module F Z]

section Routing

omit [Fintype I] in
theorem complete_links (name : I → κ) (C : Finset I) (f : I → I)
    (hi : Set.InjOn f C) (hn : ∀ i ∈ C, name (f i) = name i) :
    ∃ p : Equiv.Perm I, (∀ i, name (p i) = name i) ∧ ∀ i ∈ C, p i = f i := by
  induction C using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun _ => rfl, by simp⟩
  | @insert i C hiC ih =>
    obtain ⟨p,hp,he⟩ := ih (hi.mono (by simp)) (fun j hj => hn j (mem_insert_of_mem hj))
    refine ⟨p.trans (Equiv.swap (p i) (f i)), ?_, ?_⟩
    · intro j
      have hn' := hn i (mem_insert_self _ _)
      rw [Equiv.trans_apply, ← hp j]
      by_cases hj : p j = p i
      · rw [hj, Equiv.swap_apply_left, hp, hn']
      by_cases hj' : p j = f i
      · rw [hj', Equiv.swap_apply_right, hp, hn']
      rw [Equiv.swap_apply_of_ne_of_ne hj hj']
    · intro j hj
      rw [Equiv.trans_apply]
      rcases mem_insert.mp hj with rfl | h
      · exact Equiv.swap_apply_left _ _
      have hji : j ≠ i := fun e => hiC (e ▸ h)
      have hf : p j ≠ f i := by
        rw [he j h]
        exact fun h' => hji (hi hj (mem_insert_self _ _) h')
      rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne hji) hf, he j h]

omit [Fintype I] in
theorem distinct_targets (C : Finset I) (f : I → I) :
    ∃ T ⊆ C, Set.InjOn f T ∧ ∀ i ∈ C, ∃ j ∈ T, f i = f j := by
  classical
  let choices := C.powerset.filter fun T : Finset I => Set.InjOn f T
  have hne : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨T,hT,hmax⟩ := choices.exists_max_image Finset.card hne
  obtain ⟨ht,hi⟩ := mem_filter.mp hT
  have htc := mem_powerset.mp ht
  refine ⟨T,htc,hi,fun i hic => ?_⟩
  by_contra! hm
  have hin : i ∉ T := fun h => hm i h rfl
  have hu : insert i T ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hic htc),?_⟩
    intro j hj k hk h
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · rfl
    · exact (hm _ hk' h).elim
    · exact (hm _ hj' h.symm).elim
    · exact hi hj' hk' h
  simpa [card_insert_of_notMem hin] using hmax _ hu

/-- A maximal collection of disjoint predecessor pairs loses a factor three.
This avoids spanning forests; the smaller comparison rank below recovers
the same total error budget. -/
theorem disjoint_predecessors (C : Finset I) (f : I → I)
    (hi : Set.InjOn f C) (hne : ∀ i ∈ C, f i ≠ i) :
    ∃ T ⊆ C, C.card ≤ 3*T.card ∧ ∀ i ∈ T, f i ∉ T := by
  let choices := C.powerset.filter fun T => ∀ i ∈ T, f i ∉ T
  have hn : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨T,hT,hmax⟩ := choices.exists_max_image Finset.card hn
  obtain ⟨ht,hd⟩ := mem_filter.mp hT
  have htc := mem_powerset.mp ht
  let U := C.filter fun i => f i ∈ T
  have hU : U.card ≤ T.card := card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
    (hi.mono (filter_subset _ _))
  have hsub : C ⊆ T ∪ T.image f ∪ U := by
    intro i hiC
    by_contra hm
    have hin : i ∉ T := fun h => hm (mem_union_left _ (mem_union_left _ h))
    have hout : f i ∉ T := fun h => hm (mem_union_right _ (mem_filter.mpr ⟨hiC,h⟩))
    have hprev : ∀ j ∈ T, f j ≠ i := fun j hj he =>
      hm (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,hj,he⟩)))
    have hu : insert i T ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hiC htc),fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact fun h => (mem_insert.mp h).elim (hne _ hiC) hout
      · exact fun h => (mem_insert.mp h).elim (hprev _ hj) (hd _ hj)
    have := hmax _ hu
    rw [card_insert_of_notMem hin] at this
    omega
  refine ⟨T,htc,?_,hd⟩
  have h := card_le_card hsub
  have h₁ := card_union_le (T ∪ T.image f) U
  have h₂ := card_union_le T (T.image f)
  have h₃ : (T.image f).card ≤ T.card := card_image_le
  omega

theorem rank_control (r : X →ₗ[F] Z) (a : X →ₗ[F] (I → E)) (T : Finset I)
    (h : ∀ x, r x = 0 → (∀ j ∉ T, a x j = 0) → ∀ i ∈ T, a x i = 0) :
    rk a + finrank F E * T.card ≤ finrank F E * Fintype.card I + rk r := by
  let rest : X →ₗ[F] (↥(Tᶜ) → E) := LinearMap.pi fun i => (LinearMap.proj i.1).comp a
  let L := r.rangeRestrict.prod rest
  have hk : LinearMap.ker L ≤ LinearMap.ker a := by
    intro x hx
    have hr : r x = 0 := congrArg (fun t => t.1.val) (LinearMap.mem_ker.mp hx)
    have he : rest x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    have hout : ∀ j ∉ T, a x j = 0 :=
      fun j hj => congrFun he ⟨j,mem_compl.mpr hj⟩
    apply LinearMap.mem_ker.mpr
    ext i
    by_cases hi : i ∈ T
    · exact h x hr hout i hi
    · exact hout i hi
  have hle : rk a ≤ rk L := by
    have hh := Submodule.finrank_mono hk
    have h₁ := L.finrank_range_add_finrank_ker
    have h₂ := a.finrank_range_add_finrank_ker
    unfold rk
    omega
  have hr : rk L ≤ rk r + finrank F E * Tᶜ.card := by
    apply (Submodule.finrank_le (LinearMap.range L)).trans
    simp [rk, finrank_prod, finrank_pi_fintype, Nat.mul_comm]
  have he : finrank F E * T.card + finrank F E * Tᶜ.card = finrank F E * Fintype.card I := by
    rw [← Nat.mul_add, card_add_card_compl]
  omega

end Routing

structure Shore (I E X : Type*) [AddCommGroup E] [Module F E] [AddCommGroup X] [Module F X] where
  anc : X →ₗ[F] (I → E)
  other : X →ₗ[F] (I → E)
  src : Finset I
  tgt : Finset I

namespace Shore

variable (A : Shore I E X)

def errors (C : Finset I) (f : I → I) (T : I → E ≃ₗ[F] E) : X →ₗ[F] (I → E) :=
  LinearMap.pi fun i => if i ∈ C then (LinearMap.proj (f i)).comp A.other +
    (T i).toLinearMap.comp ((LinearMap.proj i).comp A.anc) else 0

omit [Fintype I] [FiniteDimensional F E] [FiniteDimensional F X] in
theorem errors_apply {C : Finset I} {i : I} (hi : i ∈ C)
    (f : I → I) (T : I → E ≃ₗ[F] E) (x : X) :
    A.errors C f T x i = A.other x (f i) + T i (A.anc x i) := by
  simp [errors, hi]

def live (p : Equiv.Perm I) := A.src.filter fun i => p i ∈ A.tgt

def cost (p : Equiv.Perm I) (T : I → E ≃ₗ[F] E) := rk (A.errors (A.live p) p T)

omit [FiniteDimensional F E] [FiniteDimensional F X] in
theorem minimum (name : I → κ) :
    ∃ p : Equiv.Perm I, ∃ T : I → E ≃ₗ[F] E, (∀ i, name (p i) = name i) ∧
      ∀ q : Equiv.Perm I, (∀ i, name (q i) = name i) → ∀ U, A.cost p T ≤ A.cost q U := by
  classical
  let HasCost (n : ℕ) := ∃ p : Equiv.Perm I, ∃ T : I → E ≃ₗ[F] E,
    (∀ i, name (p i) = name i) ∧ A.cost p T = n
  have h : ∃ n, HasCost n :=
    ⟨_, Equiv.refl _, fun _ => LinearEquiv.refl _ _, fun _ => rfl, rfl⟩
  obtain ⟨p,T,hp,he⟩ := Nat.find_spec h
  exact ⟨p,T,hp,fun q hq U => he.le.trans (Nat.find_min' h ⟨q,U,hq,rfl⟩)⟩

def predict (name : I → κ) : Equiv.Perm I := (A.minimum name).choose

omit [FiniteDimensional F E] [FiniteDimensional F X] in
theorem predict_name (name : I → κ) (i : I) : name (A.predict name i) = name i :=
  (A.minimum name).choose_spec.choose_spec.1 i

/-- Zero-padding is only for the *linear parameterization*, not the game
answers. All costs and deficiencies below are integral numbers of bits. -/
structure Ready (r : ℕ) : Prop where
  missing : finrank F E * A.srcᶜ.card ≤ r
  deficiency : finrank F E * A.src.card ≤ rk A.anc + r
  inactive : ∀ x i, i ∉ A.src → A.anc x i = 0

variable {A} {r : ℕ} {C T : Finset I} {f : I → I} {U : I → E ≃ₗ[F] E}

theorem Ready.lost (hA : A.Ready r) (R : X →ₗ[F] Z) (hT : T ⊆ A.src)
    (h : ∀ x, R x = 0 → (∀ j ∈ A.src, j ∉ T → A.anc x j = 0) → ∀ i ∈ T, A.anc x i = 0) :
    finrank F E * T.card ≤ r + rk R := by
  have h' := rank_control R A.anc (T ∪ A.srcᶜ) fun x hx ho i hi => by
    rcases mem_union.mp hi with h₁|h₁
    · exact h x hx (fun j hj hn => ho j (by simp [hj,hn])) i h₁
    · exact hA.inactive x i (mem_compl.mp h₁)
  have hd : Disjoint T A.srcᶜ := disjoint_left.mpr fun _ hi hj => mem_compl.mp hj (hT hi)
  rw [card_union_of_disjoint hd, Nat.mul_add, ← card_add_card_compl A.src, Nat.mul_add] at h'
  have := hA.deficiency
  omega

theorem Ready.prune_stars (hA : A.Ready r) (hC : C ⊆ A.src)
    (hc : rk (A.errors C f U) ≤ r) (hT : T ⊆ C)
    (hrep : ∀ i ∈ C, ∃ j ∈ T, f i = f j) :
    finrank F E * C.card ≤ finrank F E * T.card + 2*r := by
  have hcut : finrank F E * (C \ T).card ≤ r + rk (A.errors C f U) := by
    apply hA.lost _ (sdiff_subset.trans hC)
    intro x hx ho i hi
    obtain ⟨hiC,_⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,he⟩ := hrep i hiC
    have hj0 := ho j (hC (hT hj)) (fun h => (mem_sdiff.mp h).2 hj)
    have ha := congrFun hx i
    have hb := congrFun hx j
    rw [errors_apply _ hiC, he, Pi.zero_apply] at ha
    rw [errors_apply _ (hT hj), hj0, map_zero, add_zero, Pi.zero_apply] at hb
    rw [hb, zero_add] at ha
    exact (U i).injective (ha.trans (map_zero _).symm)
  have hh : (C \ T).card + T.card = C.card := by
    rw [card_sdiff_of_subset hT, Nat.sub_add_cancel (card_le_card hT)]
  rw [← hh,Nat.mul_add]
  omega

theorem cheap_completion (name : I → κ) (hC : C ⊆ A.src) (ht : ∀ i ∈ C, f i ∈ A.tgt)
    (hT : T ⊆ C) (hi : Set.InjOn f T) (hn : ∀ i ∈ C, name (f i) = name i)
    (hcost : rk (A.errors C f U) ≤ r)
    (hmissing : finrank F E * Fintype.card I ≤ finrank F E * T.card + 5*r) :
    ∃ V, A.cost (A.predict name) V ≤ 6*r := by
  obtain ⟨p,hp,he⟩ := complete_links name T f hi fun i hi => hn i (hT hi)
  have h : A.cost p U + finrank F E * T.card ≤
      finrank F E * Fintype.card I + rk (A.errors C f U) := by
    apply rank_control
    intro x hx _ i hi
    have hm : i ∈ A.live p := mem_filter.mpr ⟨hC (hT hi), (he i hi).symm ▸ ht i (hT hi)⟩
    rw [A.errors_apply hm, he i hi, ← A.errors_apply (hT hi) f U x, hx, Pi.zero_apply]
  let V := (A.minimum name).choose_spec.choose
  have hopt : A.cost (A.predict name) V ≤ A.cost p U :=
    (A.minimum name).choose_spec.choose_spec.2 p hp U
  exact ⟨V, by omega⟩

theorem Ready.predecessors (hA : A.Ready r) (p : Equiv.Perm I)
    (V : I → E ≃ₗ[F] E) (hp : A.cost p V ≤ 6*r)
    (hC : C ⊆ A.src) (ht : ∀ i ∈ C, f i ∈ A.tgt)
    (hT : T ⊆ C) (hi : Set.InjOn f T) (hc : rk (A.errors C f U) ≤ r) :
    finrank F E * (T.filter fun i => p i ≠ f i).card ≤ 25*r := by
  let g := fun i => p.symm (f i)
  let W := T.filter fun i => p i ≠ f i
  let D := W.filter fun i => g i ∈ A.src
  have hDT : D ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
  have hgi : Set.InjOn g T := fun _ hx _ hy he => hi hx hy (p.symm.injective he)
  have hex : (W \ D).card ≤ A.srcᶜ.card := by
    apply card_le_card_of_injOn g _ (hgi.mono (sdiff_subset.trans (filter_subset _ _)))
    intro i hi
    obtain ⟨hw,hd⟩ := mem_sdiff.mp hi
    exact mem_compl.mpr fun h => hd (mem_filter.mpr ⟨hw,h⟩)
  have hdne : ∀ i ∈ D, g i ≠ i := by
    intro i hi he
    have hn := (mem_filter.mp (mem_filter.mp hi).1).2
    exact hn ((congrArg p he.symm).trans (p.apply_symm_apply (f i)))
  obtain ⟨J,hJ,hcard,hout⟩ := disjoint_predecessors D g (hgi.mono hDT) hdne
  let b := A.errors C f U
  let c := A.errors (A.live p) p V
  let R := b.rangeRestrict.prod c.rangeRestrict
  have hr : rk R ≤ rk b + rk c := by
    apply (Submodule.finrank_le (LinearMap.range R)).trans
    rw [finrank_prod]
    exact le_rfl
  have hcut : finrank F E * J.card ≤ r + rk R := by
    apply hA.lost _ (hJ.trans (hDT.trans (hT.trans hC)))
    intro x hx hzero i hi
    have hb : b x = 0 := congrArg (fun z => z.1.val) hx
    have hc' : c x = 0 := congrArg (fun z => z.2.val) hx
    have his := (mem_filter.mp (hJ hi)).2
    have him := hT (hDT (hJ hi))
    have he : p (g i) = f i := p.apply_symm_apply _
    have hm : g i ∈ A.live p := mem_filter.mpr ⟨his, by rw [he]; exact ht i him⟩
    have hz := congrFun hc' (g i)
    dsimp only [c] at hz
    rw [A.errors_apply hm, he, hzero _ his (hout i hi), map_zero, add_zero, Pi.zero_apply] at hz
    have hrow := congrFun hb i
    dsimp only [b] at hrow
    rw [A.errors_apply him, hz, zero_add, Pi.zero_apply] at hrow
    exact (U i).injective (hrow.trans (map_zero _).symm)
  have hD : finrank F E * D.card ≤ 24*r := by
    have hh := Nat.mul_le_mul_left (finrank F E) hcard
    rw [Nat.mul_left_comm] at hh
    change rk b ≤ r at hc
    change rk c ≤ 6*r at hp
    omega
  have hrest := (Nat.mul_le_mul_left (finrank F E) hex).trans hA.missing
  have hw : (W \ D).card + D.card = W.card := by
    have hsub : D ⊆ W := filter_subset _ _
    rw [card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
  change finrank F E * W.card ≤ 25*r
  rw [← hw, Nat.mul_add]
  omega

end Shore

section Agreement

variable {Λ : Type*} [DecidableEq Λ]

def goodLinks (p q : Equiv.Perm I) (left right : I → Λ) :=
  univ.filter fun i => p i = q i ∧ left i = right (p i)

theorem coarse_agreement_bits (A : Shore I E X) (D : Shore I E Y)
    (name : I → κ) (left right : I → Λ) {r : ℕ}
    (hA : A.Ready r) (hD : D.Ready r)
    (C : Finset I) (f : I → I) (U V : I → E ≃ₗ[F] E)
    (hmiss : finrank F E * Fintype.card I ≤ finrank F E * C.card + 3*r)
    (hsa : C ⊆ A.src) (hsd : C ⊆ D.src)
    (hta : ∀ i ∈ C, f i ∈ A.tgt) (htd : ∀ i ∈ C, f i ∈ D.tgt)
    (hn : ∀ i ∈ C, name (f i) = name i) (hl : ∀ i ∈ C, left i = right (f i))
    (ha : rk (A.errors C f U) ≤ r) (hd : rk (D.errors C f V) ≤ r) :
    finrank F E * Fintype.card I ≤
      finrank F E * (goodLinks (A.predict name) (D.predict name) left right).card + 55*r := by
  obtain ⟨T,hT,hi,hrep⟩ := distinct_targets C f
  have hprune := hA.prune_stars hsa ha hT hrep
  have hmissing : finrank F E * Fintype.card I ≤ finrank F E * T.card + 5*r := by omega
  obtain ⟨U',hu⟩ := A.cheap_completion name hsa hta hT hi hn ha hmissing
  obtain ⟨V',hv⟩ := D.cheap_completion name hsd htd hT hi hn hd hmissing
  have hu' := hA.predecessors _ U' hu hsa hta hT hi ha
  have hv' := hD.predecessors _ V' hv hsd htd hT hi hd
  let P := A.predict name
  let Q := D.predict name
  let B := T.filter fun i => P i ≠ f i
  let B' := T.filter fun i => Q i ≠ f i
  let J := goodLinks P Q left right
  have hs : T ⊆ J ∪ B ∪ B' := by
    intro i hi
    by_cases h : P i = f i
    · by_cases h' : Q i = f i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, h.trans h'.symm, by rw [h]; exact hl _ (hT hi)⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
  have hc : T.card ≤ J.card + B.card + B'.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hd' := Nat.mul_le_mul_left (finrank F E) hc
  rw [Nat.mul_add,Nat.mul_add] at hd'
  change finrank F E * B.card ≤ 25*r at hu'
  change finrank F E * B'.card ≤ 25*r at hv'
  change finrank F E * Fintype.card I ≤ finrank F E * J.card + 55*r
  omega

theorem agreement_threshold {d r n j : ℕ} {s M : ℝ} (hd : 0 < d)
    (hs : 65536 ≤ s) (hr : (r : ℝ)*s^15 ≤ d*M)
    (h : d*n ≤ d*j + 55*r) : (n : ℝ) - M/s^10 ≤ j := by
  have hs' : 0 < s := by linarith
  have hp : 55 * s^10 ≤ s^15 := by
    rw [show (15:ℕ) = 5+10 by rfl, pow_add]
    gcongr
    exact le_trans (by norm_num : (55:ℝ) ≤ 65536^5) (by gcongr)
  have ht : 55*(r:ℝ) ≤ d*(M/s^10) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm 55, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hr
  have hb : (d:ℝ)*n ≤ d*j + 55*r := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  linarith

end Agreement

omit [FiniteDimensional F Y] in
theorem rk_of_kernel (a : X →ₗ[F] Z) (b : X →ₗ[F] Y)
    (h : ∀ x, b x = 0 → a x = 0) : rk a ≤ rk b := by
  have hk : LinearMap.ker b ≤ LinearMap.ker a := fun x hx => h x hx
  have hh := Submodule.finrank_mono hk
  have h₁ := a.finrank_range_add_finrank_ker
  have h₂ := b.finrank_range_add_finrank_ker
  unfold rk
  omega

section Tags

variable {τ Λ : Type*} [Fintype τ]

omit [Fintype I] [FiniteDimensional F E] in
theorem tagged_rank (A : Shore I E X) (C : Finset I)
    (S : τ → Finset I) (f : τ → I → I) (T : τ → I → E ≃ₗ[F] E)
    (tag : I → τ) (h : ∀ i ∈ C, i ∈ S (tag i)) :
    rk (A.errors C (fun i => f (tag i) i) (fun i => T (tag i) i)) ≤
      ∑ t, rk (A.errors (S t) (f t) (T t)) := by
  let b := fun t => A.errors (S t) (f t) (T t)
  let B := LinearMap.pi fun t => (b t).rangeRestrict
  apply le_trans (b := rk B)
  · apply rk_of_kernel
    intro x hx
    ext i
    by_cases hi : i ∈ C
    · have hzero : b (tag i) x = 0 := congrArg Subtype.val (congrFun hx (tag i))
      rw [A.errors_apply hi, ← A.errors_apply (h i hi)]
      exact congrFun hzero i
    · simp [Shore.errors,hi]
  · apply (Submodule.finrank_le (LinearMap.range B)).trans
    rw [finrank_pi_fintype]
    exact le_rfl

structure Links (I E : Type*) [AddCommGroup E] [Module F E] where
  dom : Finset I
  target : I → I
  U : I → E ≃ₗ[F] E
  V : I → E ≃ₗ[F] E

structure Links.Valid (L : Links I E) (A : Shore I E X) (D : Shore I E Y)
    (name : I → κ) (left right : I → Λ) : Prop where
  srcA : L.dom ⊆ A.src
  srcD : L.dom ⊆ D.src
  tgtA : ∀ i ∈ L.dom, L.target i ∈ A.tgt
  tgtD : ∀ i ∈ L.dom, L.target i ∈ D.tgt
  names : ∀ i ∈ L.dom, name (L.target i) = name i
  labels : ∀ i ∈ L.dom, left i = right (L.target i)

structure TagBound (L : Links I E) (A : Shore I E X) (D : Shore I E Y)
    (name : I → κ) (left right : I → Λ) (changed : Finset I) (w : ℝ) : Prop where
  valid : L.Valid A D name left right
  lost : (finrank F E : ℝ) * (changed \ L.dom).card ≤ w
  alice : (rk (A.errors L.dom L.target L.U) : ℝ) ≤ w
  bob : (rk (D.errors L.dom L.target L.V) : ℝ) ≤ w

theorem tag_sum (g : τ → ℕ) {w : ℝ} {r : ℕ} (h : ∀ i, (g i : ℝ) ≤ w)
    (hr : ⌊(Fintype.card τ : ℝ) * w⌋₊ ≤ r) : ∑ i, g i ≤ r := by
  have h' : (∑ i, (g i : ℝ)) ≤ ∑ _i : τ, w := sum_le_sum fun i _ => h i
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum] at h'
  exact (Nat.le_floor h').trans hr

/-- Each selected source uses one and the same chart comparison on both shores. -/
theorem tagged_agreement [DecidableEq Λ] [Nonempty τ] (A : Shore I E X) (D : Shore I E Y)
    (name : I → κ) (left right : I → Λ) {r : ℕ} {w : ℝ}
    (hA : A.Ready r) (hD : D.Ready r) (changed : τ → Finset I)
    (hcover : finrank F E * (A.src \ univ.biUnion changed).card ≤ r)
    (hweight : ⌊(Fintype.card τ : ℝ) * w⌋₊ ≤ r)
    (ht : ∀ t, ∃ L : Links I E, TagBound L A D name left right (changed t) w) :
    finrank F E * Fintype.card I ≤
      finrank F E * (goodLinks (A.predict name) (D.predict name) left right).card + 55*r := by
  classical
  let L := fun t => (ht t).choose
  have hL (t : τ) : TagBound (L t) A D name left right (changed t) w := (ht t).choose_spec
  let S := fun t => (L t).dom
  let C := univ.biUnion S
  let tag (i : I) := if h : i ∈ C then (mem_biUnion.mp h).choose else Classical.arbitrary τ
  have htag : ∀ i ∈ C, i ∈ S (tag i) := by
    intro i hi
    simp only [tag, dite_eq_left hi]
    exact (mem_biUnion.mp hi).choose_spec.2
  let lost (t : τ) := changed t \ S t
  have hmiss : finrank F E * Fintype.card I ≤ finrank F E * C.card + 3*r := by
    have hu : univ.biUnion changed ⊆ C ∪ univ.biUnion lost := by
      intro i hi
      obtain ⟨t,ht',hi'⟩ := mem_biUnion.mp hi
      by_cases h : i ∈ S t
      · exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht',h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht',mem_sdiff.mpr ⟨hi',h⟩⟩)
    have hl : finrank F E * (univ.biUnion lost).card ≤ r := by
      apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
      rw [mul_sum]
      exact tag_sum _ (fun t => by exact_mod_cast (hL t).lost) hweight
    have he := (card_le_card hu).trans (card_union_le _ _)
    have hc := card_le_card_sdiff_add_card (s := A.src) (t := univ.biUnion changed)
    have ha := card_add_card_compl A.src
    have hsum : Fintype.card I ≤ C.card + (univ.biUnion lost).card +
        (A.src \ univ.biUnion changed).card + A.srcᶜ.card := by omega
    have hh := Nat.mul_le_mul_left (finrank F E) hsum
    simp only [Nat.mul_add] at hh
    have := hA.missing
    omega
  let f := fun t => (L t).target
  let U := fun t => (L t).U
  let V := fun t => (L t).V
  apply coarse_agreement_bits A D name left right hA hD C
    (fun i => f (tag i) i) (fun i => U (tag i) i) (fun i => V (tag i) i) hmiss
  · exact fun i hi => (hL (tag i)).valid.srcA (htag i hi)
  · exact fun i hi => (hL (tag i)).valid.srcD (htag i hi)
  · exact fun i hi => (hL (tag i)).valid.tgtA i (htag i hi)
  · exact fun i hi => (hL (tag i)).valid.tgtD i (htag i hi)
  · exact fun i hi => (hL (tag i)).valid.names i (htag i hi)
  · exact fun i hi => (hL (tag i)).valid.labels i (htag i hi)
  · exact (tagged_rank A C S f U tag htag).trans (tag_sum _ (fun t => (hL t).alice) hweight)
  · exact (tagged_rank D C S f V tag htag).trans (tag_sum _ (fun t => (hL t).bob) hweight)

end Tags

end K2.FourierPFR

#print axioms K2.FourierPFR.coarse_agreement_bits
#print axioms K2.FourierPFR.tagged_agreement
