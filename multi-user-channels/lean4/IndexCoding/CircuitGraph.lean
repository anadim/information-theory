module

public import IndexCoding.StorageDuality

/-!
# The single-unicast circuit-and-share graph

One vertex is a main symbol for each element, and one is a share for each
element-circuit incidence. All information quantities below are in units of
one block. The distribution is uniform on a nonempty storage set, not on the
set of distinct projections to its main symbols.

At `γ = D`, the normalized main profiles of any choice of maximum storage
sets converge uniformly to the rank profile along all blocklengths.
On an independent set, the main entropy loss and the sum of sibling-removal
costs share one deficit. In fact `I(Z_A; Z_B) ≥ r(A) + r(B) - r(A ∪ B) - δ`
for all sets of mains. Conditioning on their intersection gives a two-sided
error of at most `δ` in the submodularity inequality's slack.
If `ρ ≥ 1` and `|A| ≤ ρ r(A)` for all
`A ⊆ W`, then `H(Z_W) ≤ r(W) + (ρ - 1)δ` on the original storage set.
A cover by `q + 1` independent sets gives `d / q ≤ β - k`.
At finite width, a decoder without siblings errs on at most half the number
of missing rows of a determining list. Under the density bound on the whole
ground set, deleting at most `ρ` rows per missing row makes every circuit
recovery exact simultaneously. At `k * t` broadcast bits, joint error below
`2^(-t*r) / (m - r + 2)` therefore forces a full main-only circuit family.

For the asymptotic converse, a separate thinning argument works even at
low density. The resulting rank loss is monotone and constant on spans. Centering
its layers with shared bits gives `(2L - 1)d ≤ (L - 1)(β - k)` with
`L = choose m (min (r - 1) (m / 2))`. Thus `2d < β - k` whenever `β > k`.
-/

@[expose] public section

noncomputable section

namespace IndexCoding

open Finset

variable {m t v : ℕ}

section Graph

variable (M : FiniteMatroid m)

def incidences : Finset (Fin m × Finset (Fin m)) :=
  univ.filter fun p => p.2 ∈ M.circuits ∧ p.1 ∈ p.2

@[simp] theorem mem_incidences {p : Fin m × Finset (Fin m)} :
    p ∈ incidences M ↔ p.2 ∈ M.circuits ∧ p.1 ∈ p.2 := by
  simp [incidences]

abbrev Incidence := ↥(incidences M)

def incidenceCount := (incidences M).card

def circuitD := incidenceCount M - m + M.rank univ

def circuitK := 2 * m - M.rank univ

def vertexEquiv : (Fin m ⊕ Incidence M) ≃ Fin (m + incidenceCount M) :=
  (Equiv.sumCongr (Equiv.refl _) (incidences M).equivFin).trans finSumFinEquiv

def main (e : Fin m) := vertexEquiv M (.inl e)

def share (p : Incidence M) := vertexEquiv M (.inr p)

theorem main_injective : Function.Injective (main M) :=
  fun _ _ h => Sum.inl.inj ((vertexEquiv M).injective h)

theorem share_injective : Function.Injective (share M) :=
  fun _ _ h => Sum.inr.inj ((vertexEquiv M).injective h)

@[simp] theorem main_ne_share (e : Fin m) (p : Incidence M) : main M e ≠ share M p := by
  intro h
  cases (vertexEquiv M).injective h

@[simp] theorem share_ne_main (p : Incidence M) (e : Fin m) : share M p ≠ main M e :=
  (main_ne_share M e p).symm

theorem vertex_cases (i : Fin (m + incidenceCount M)) :
    (∃ e, i = main M e) ∨ (∃ p, i = share M p) := by
  obtain ⟨e | p, rfl⟩ := (vertexEquiv M).surjective i
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

def mains (C : Finset (Fin m)) := C.image (main M)

def bundle (e : Fin m) :=
  (univ.filter (fun p : Incidence M => p.val.1 = e)).image (share M)

def siblings (p : Incidence M) := (bundle M p.val.1).erase (share M p)

@[simp] theorem mem_mains {C : Finset (Fin m)} {e : Fin m} :
    main M e ∈ mains M C ↔ e ∈ C := by
  simp [mains, mem_image, (main_injective M).eq_iff]

@[simp] theorem card_mains (C : Finset (Fin m)) : (mains M C).card = C.card :=
  card_image_of_injective _ (main_injective M)

theorem mains_mono {S T : Finset (Fin m)} (h : S ⊆ T) : mains M S ⊆ mains M T :=
  image_subset_image h

theorem mains_union (A B : Finset (Fin m)) :
    mains M (A ∪ B) = mains M A ∪ mains M B := image_union _ _

@[simp] theorem share_not_mem_mains (p : Incidence M) (C : Finset (Fin m)) :
    share M p ∉ mains M C := by
  simp [mains, mem_image]

@[simp] theorem mem_bundle {e : Fin m} {p : Incidence M} :
    share M p ∈ bundle M e ↔ p.val.1 = e := by
  simp [bundle, mem_image, (share_injective M).eq_iff]

@[simp] theorem main_not_mem_bundle (e f : Fin m) : main M e ∉ bundle M f := by
  simp [bundle, mem_image]

@[simp] theorem mem_siblings {p q : Incidence M} :
    share M q ∈ siblings M p ↔ q ≠ p ∧ q.val.1 = p.val.1 := by
  simp [siblings, (share_injective M).eq_iff]

theorem sum_card_bundle : ∑ e, (bundle M e).card = incidenceCount M := by
  simp only [bundle, card_image_of_injective _ (share_injective M)]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [incidenceCount]

theorem bundle_nonempty (hM : M.Reduced) (e : Fin m) : (bundle M e).Nonempty := by
  obtain ⟨C, hC, he⟩ := hM.incident e
  let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, he⟩⟩
  exact ⟨share M p, (mem_bundle M).mpr rfl⟩

theorem sum_card_bundle_sub_one (hM : M.Reduced) :
    ∑ e, ((bundle M e).card - 1) = incidenceCount M - m := by
  rw [sum_tsub_distrib _ (fun e _ => card_pos.mpr (bundle_nonempty M hM e)), sum_card_bundle]
  simp

def circuitSide : (Fin m ⊕ Incidence M) → Finset (Fin (m + incidenceCount M))
  | .inl e => bundle M e
  | .inr p => siblings M p ∪ mains M (p.val.2.erase p.val.1)

/-- Each vertex has exactly one receiver, and no vertex knows its own symbol. -/
def circuitGraph : IndexInstance (m + incidenceCount M) where
  side i := circuitSide M ((vertexEquiv M).symm i)
  no_self i := by
    rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · rw [show (vertexEquiv M).symm (main M e) = .inl e from
        (vertexEquiv M).symm_apply_apply _]
      exact main_not_mem_bundle M e e
    · rw [show (vertexEquiv M).symm (share M p) = .inr p from
        (vertexEquiv M).symm_apply_apply _]
      simp [circuitSide]

@[simp] theorem side_main (e : Fin m) :
    (circuitGraph M).side (main M e) = bundle M e := by
  simp [circuitGraph, main, circuitSide]

@[simp] theorem side_share (p : Incidence M) :
    (circuitGraph M).side (share M p) = siblings M p ∪ mains M (p.val.2.erase p.val.1) := by
  simp [circuitGraph, share, circuitSide]

end Graph

section DeterminingList

variable {M : FiniteMatroid m} {B : Finset (Fin m)}

/-- The omitted share for an element outside the basis must use a circuit
whose other elements all belong to the basis. -/
structure Omission (M : FiniteMatroid m) (B : Finset (Fin m)) where
  pick : Fin m → Incidence M
  first : ∀ e, (pick e).val.1 = e
  off : ∀ e, e ∉ B → (pick e).val.2.erase e ⊆ B

theorem Omission.injective (o : Omission M B) : Function.Injective o.pick :=
  Function.LeftInverse.injective (g := fun p : Incidence M => p.val.1) o.first

theorem circuit_over_basis (M : FiniteMatroid m) {I S : Finset (Fin m)} {e : Fin m}
    (hI : M.Indep I) (hIS : I ⊆ S) (hr : I.card = M.rank S) (he : e ∈ S) (hne : e ∉ I) :
    ∃ C ∈ M.circuits, e ∈ C ∧ C.erase e ⊆ I := by
  have hd : ¬ M.Indep (insert e I) := by
    intro h
    have hle := M.rank_mono (insert_subset_iff.mpr ⟨he, hIS⟩)
    rw [show M.rank (insert e I) = (insert e I).card from h,
      card_insert_of_notMem hne, ← hr] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨C, hC, heC, hCI⟩ := M.exists_circuit_insert hI hd
  exact ⟨C, hC, heC, subset_insert_iff.mp hCI⟩

theorem exists_omission (hM : M.Reduced) (hB : M.IsBasis B) :
    Nonempty (Omission M B) := by
  have h : ∀ e : Fin m, ∃ p : Incidence M,
      p.val.1 = e ∧ (e ∉ B → p.val.2.erase e ⊆ B) := by
    intro e
    by_cases he : e ∈ B
    · obtain ⟨C, hC, heC⟩ := hM.incident e
      exact ⟨⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩, rfl, fun h => (h he).elim⟩
    · obtain ⟨C, hC, heC, hsub⟩ :=
        circuit_over_basis M hB.1 (subset_univ B) hB.2 (mem_univ e) he
      exact ⟨⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩, rfl, fun _ => hsub⟩
  choose f hf hg using h
  exact ⟨f, hf, hg⟩

def Omission.set (o : Omission M B) (p : Incidence M)
    (hp : p.val.1 ∉ B → p.val.2.erase p.val.1 ⊆ B) : Omission M B where
  pick e := if e = p.val.1 then p else o.pick e
  first e := by
    split
    · exact Eq.symm ‹_›
    · exact o.first e
  off e he := by
    split
    · subst e
      exact hp he
    · exact o.off e he

/-- Extend `C.erase f` to a basis. At `e` we are free to omit the share for
`C`; at `f` the same circuit is forced by uniqueness of the fundamental circuit. -/
theorem exists_omission_pair (hM : M.Reduced) (p : Incidence M) {f : Fin m}
    (hf : f ∈ p.val.2) (hfe : f ≠ p.val.1) :
    ∃ (B : Finset (Fin m)) (o : Omission M B), M.IsBasis B ∧ p.val.2.erase f ⊆ B ∧
      f ∉ B ∧ o.pick p.val.1 = p ∧ (o.pick f).val.2 = p.val.2 := by
  obtain ⟨hC, he⟩ := (mem_incidences M).mp p.property
  have hc := M.mem_circuits.mp hC
  obtain ⟨B, hB, hsub⟩ := M.exists_basis_extension (hc.erase_indep hf)
  have heb : p.val.1 ∈ B := hsub (mem_erase.mpr ⟨hfe.symm, he⟩)
  have hfb : f ∉ B := by
    intro h
    apply hc.1
    apply hB.1.subset
    rw [← insert_erase hf]
    exact insert_subset h hsub
  obtain ⟨base⟩ := exists_omission hM hB
  let o := base.set p (fun h => (h heb).elim)
  refine ⟨B, o, hB, hsub, hfb, by simp [o, Omission.set], ?_⟩
  exact (hB.existsUnique_fundamentalCircuit hfb).unique
    ⟨((mem_incidences M).mp (o.pick f).property).1, subset_insert_iff.mpr (o.off f hfb)⟩
    ⟨hC, subset_insert_iff.mpr hsub⟩

theorem le_incidenceCount (M : FiniteMatroid m) (hM : M.Reduced) :
    m ≤ incidenceCount M := by
  obtain ⟨B, _, hi, hr⟩ := M.exists_basis_subset univ
  obtain ⟨o⟩ := exists_omission hM (B := B) ⟨hi, hr⟩
  simpa [incidenceCount] using Fintype.card_le_of_injective _ o.injective

theorem rank_lt_groundSize (M : FiniteMatroid m) (hM : M.Reduced) : M.rank univ < m := by
  have hr : M.rank univ ≤ m := by simpa using M.rank_le_card univ
  refine hr.lt_of_ne fun heq => ?_
  have hi : M.Indep univ := by simpa [FiniteMatroid.Indep] using heq
  obtain ⟨C, hC, _⟩ := hM.incident ⟨0, hM.pos⟩
  exact ((M.mem_circuits).mp hC).1 (hi.subset (subset_univ C))

theorem circuitK_pos (M : FiniteMatroid m) (hM : M.Reduced) : 0 < circuitK M := by
  have := rank_lt_groundSize M hM
  unfold circuitK
  omega

theorem circuitK_add_circuitD (M : FiniteMatroid m) (hM : M.Reduced) :
    circuitK M + circuitD M = m + incidenceCount M := by
  have hr := rank_lt_groundSize M hM
  have := le_incidenceCount M hM
  unfold circuitD circuitK
  omega

def determiningList (o : Omission M B) :=
  mains M B ∪ (univ.image (share M) \ univ.image (share M ∘ o.pick))

theorem card_determiningList (o : Omission M B) (hB : M.IsBasis B) :
    (determiningList o).card = circuitD M := by
  have hsub : univ.image (share M ∘ o.pick) ⊆ univ.image (share M) := by
    rw [image_comp]
    exact image_subset_image (subset_univ _)
  have hd : Disjoint (mains M B) (univ.image (share M) \ univ.image (share M ∘ o.pick)) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨p, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hj).1
    exact share_not_mem_mains M p B hi
  rw [determiningList, card_union_of_disjoint hd, card_mains, hB.2, card_sdiff_of_subset hsub,
    card_image_of_injective _ (share_injective M),
    card_image_of_injective _ ((share_injective M).comp o.injective), card_univ, card_univ,
    Fintype.card_coe, Fintype.card_fin, Nat.add_comm]
  rfl

theorem Omission.siblings_subset (o : Omission M B) (e : Fin m) :
    siblings M (o.pick e) ⊆ determiningList o := by
  intro i hi
  obtain ⟨hne, hb⟩ := mem_erase.mp hi
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  have hqe := (mem_filter.mp hq).2.trans (o.first e)
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ q), ?_⟩)
  intro h
  obtain ⟨f, _, hf⟩ := mem_image.mp h
  have heq : o.pick f = q := share_injective M hf
  have hfe : f = e := by rw [← o.first f, heq, hqe]
  subst f
  exact hne hf.symm

/-- The retained shares in the bundles indexed by `J`. -/
def Omission.siblingList (o : Omission M B) (J : Finset (Fin m)) :=
  J.biUnion fun e => siblings M (o.pick e)

theorem Omission.siblingList_subset (o : Omission M B) (J : Finset (Fin m)) :
    o.siblingList J ⊆ determiningList o :=
  biUnion_subset.mpr fun e _ => o.siblings_subset e

theorem Omission.mains_subset_outside (o : Omission M B) (J : Finset (Fin m)) :
    mains M B ⊆ determiningList o \ o.siblingList J := by
  intro i hi
  refine mem_sdiff.mpr ⟨mem_union_left _ hi, ?_⟩
  obtain ⟨e, _, rfl⟩ := mem_image.mp hi
  intro h
  obtain ⟨_, _, hi⟩ := mem_biUnion.mp h
  exact main_not_mem_bundle M e _ (mem_erase.mp hi).2

theorem Omission.siblings_disjoint (o : Omission M B) {e : Fin m} {J : Finset (Fin m)}
    (he : e ∉ J) : Disjoint (siblings M (o.pick e)) (o.siblingList J) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨f, hf, hif⟩ := mem_biUnion.mp hj
  obtain ⟨p, _, rfl⟩ := mem_image.mp (mem_erase.mp hi).2
  have hef := ((mem_siblings M).mp hi).2.symm.trans ((mem_siblings M).mp hif).2
  rw [o.first, o.first] at hef
  exact he (hef.symm ▸ hf)

/-- A basis element can use any incident circuit. For elements of `J` spanned
by `A`, choose the omissions so the other circuit mains all lie in `A`. -/
theorem exists_omission_of_span (hM : M.Reduced) (hB : M.IsBasis B)
    {J A : Finset (Fin m)} (hJB : J ⊆ B) (hspan : M.rank (J ∪ A) = M.rank A) :
    ∃ o : Omission M B, ∀ e ∈ J \ A, (o.pick e).val.2.erase e ⊆ A := by
  obtain ⟨base⟩ := exists_omission hM hB
  obtain ⟨I, hIA, hi, hr⟩ := M.exists_basis_subset A
  have h : ∀ e, ∃ p : Incidence M, p.val.1 = e ∧
      (e ∉ B → p.val.2.erase e ⊆ B) ∧ (e ∈ J \ A → p.val.2.erase e ⊆ A) := by
    intro e
    by_cases he : e ∈ J \ A
    · obtain ⟨hej, hea⟩ := mem_sdiff.mp he
      obtain ⟨C, hC, heC, hCI⟩ := circuit_over_basis M hi (hIA.trans subset_union_right)
        (hr.trans hspan.symm) (mem_union_left A hej) (fun h => hea (hIA h))
      exact ⟨⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩, rfl,
        fun hn => (hn (hJB hej)).elim, fun _ => hCI.trans hIA⟩
    · exact ⟨base.pick e, base.first e, base.off e, fun h => (he h).elim⟩
  choose p hp hoff hA using h
  exact ⟨⟨p, hp, hoff⟩, hA⟩

end DeterminingList

section Recovery

def Agrees (x y : Tuples v t) (A : Finset (Fin v)) : Prop :=
  ∀ i ∈ A, x i = y i

def Determines (S : Finset (Tuples v t)) (A B : Finset (Fin v)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Agrees x y A → Agrees x y B

theorem Determines.eq_of_agrees {S : Finset (Tuples v t)} {A : Finset (Fin v)}
    (h : Determines S A univ) : ∀ x ∈ S, ∀ y ∈ S, Agrees x y A → x = y :=
  fun x hx y hy hxy => funext fun i => h x hx y hy hxy i (mem_univ i)

theorem Determines.restrict_injective {S : Finset (Tuples v t)} {A : Finset (Fin v)}
    (h : Determines S A univ) : Function.Injective (fun x : S => A.restrict x.val) :=
  fun x y hxy => Subtype.ext (h.eq_of_agrees x x.property y y.property
    (fun i hi => congrFun hxy ⟨i, hi⟩))

theorem Determines.card_le_pow {S : Finset (Tuples v t)} {A : Finset (Fin v)}
    (h : Determines S A univ) : S.card ≤ 2 ^ (t * A.card) := by
  have hc := Fintype.card_le_of_injective _ h.restrict_injective
  rwa [Fintype.card_coe, Fintype.card_fun, card_bits, Fintype.card_coe, ← pow_mul] at hc

theorem Agrees.mono {x y : Tuples v t} {A B : Finset (Fin v)}
    (h : Agrees x y B) (hAB : A ⊆ B) : Agrees x y A :=
  fun i hi => h i (hAB hi)

theorem agrees_union {x y : Tuples v t} {A B : Finset (Fin v)} :
    Agrees x y (A ∪ B) ↔ Agrees x y A ∧ Agrees x y B := by
  refine ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩, ?_⟩
  rintro ⟨hA, hB⟩ i hi
  exact (mem_union.mp hi).elim (hA i) (hB i)

variable {M : FiniteMatroid m} {B : Finset (Fin m)}
  {S : Finset (Tuples (m + incidenceCount M) t)}

theorem agrees_mains {x y : Tuples (m + incidenceCount M) t} {C : Finset (Fin m)} :
    Agrees x y (mains M C) ↔ ∀ e ∈ C, x (main M e) = y (main M e) := by
  refine ⟨fun h e he => h _ ((mem_mains M).mpr he), ?_⟩
  intro h i hi
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  exact h e he

/-- First decode the missing share, then use the complete bundle to decode the main. -/
theorem recover_incidence (hS : StorageSet (circuitGraph M) S) (p : Incidence M)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (hu : Agrees x y (siblings M p))
    (hz : Agrees x y (mains M (p.val.2.erase p.val.1))) :
    x (share M p) = y (share M p) ∧ x (main M p.val.1) = y (main M p.val.1) := by
  have hp := hS x hx y hy (share M p) (by
    rw [side_share]
    exact agrees_union.mpr ⟨hu, hz⟩)
  refine ⟨hp, hS x hx y hy (main M p.val.1) ?_⟩
  rw [side_main]
  intro i hi
  by_cases h : i = share M p
  · exact h ▸ hp
  · exact hu i (mem_erase.mpr ⟨h, hi⟩)

/-- Recovering the mains uses no shares from basis bundles. -/
private theorem recover_main (hS : StorageSet (circuitGraph M) S) (o : Omission M B)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (hB : Agrees x y (mains M B))
    (hu : ∀ e ∉ B, Agrees x y (siblings M (o.pick e))) (e : Fin m) :
    x (main M e) = y (main M e) := by
  by_cases he : e ∈ B
  · exact agrees_mains.mp hB e he
  have hsub : (o.pick e).val.2.erase (o.pick e).val.1 ⊆ B := by
    rw [o.first]
    exact o.off e he
  simpa only [o.first] using
    (recover_incidence hS _ hx hy (hu e he) (hB.mono (mains_mono M hsub))).2

/-- No independence hypothesis on the stored coordinates is needed. -/
theorem determiningList_determines (hS : StorageSet (circuitGraph M) S)
    (o : Omission M B) : Determines S (determiningList o) univ := by
  intro x hx y hy hxy
  have hu (e : Fin m) := hxy.mono (o.siblings_subset e)
  have hz := recover_main hS o hx hy (hxy.mono subset_union_left) (fun e _ => hu e)
  intro i _
  rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
  · exact hz e
  · by_cases hp : p = o.pick p.val.1
    · exact (recover_incidence hS p hx hy (by rw [hp]; exact hu _)
        (agrees_mains.mpr (fun f _ => hz f))).1
    · exact hu p.val.1 _ ((mem_siblings M).mpr ⟨hp, (o.first _).symm⟩)

/-- Discard all retained shares of a basis sublist at once. The complement
still determines every main, not just those in a single circuit. -/
theorem outside_siblingList_determines (hS : StorageSet (circuitGraph M) S)
    (o : Omission M B) {J : Finset (Fin m)} (hJB : J ⊆ B) (W : Finset (Fin m)) :
    Determines S (determiningList o \ o.siblingList J) (mains M W) := by
  intro x hx y hy hxy
  have hb := hxy.mono (o.mains_subset_outside J)
  have hu (e : Fin m) (he : e ∉ B) : Agrees x y (siblings M (o.pick e)) := by
    intro i hi
    have hd := o.siblings_disjoint (show e ∉ J from fun hj => he (hJB hj))
    exact hxy _ (mem_sdiff.mpr ⟨o.siblings_subset e hi, disjoint_left.mp hd hi⟩)
  exact agrees_mains.mpr (fun e _ => recover_main hS o hx hy hb hu e)

/-- In the determining list chosen for `p`, its siblings can be discarded
without losing any main coordinate in its circuit. -/
theorem outside_siblings_determines (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (p : Incidence M) :
    ∃ (B : Finset (Fin m)) (o : Omission M B), M.IsBasis B ∧
      siblings M p ⊆ determiningList o ∧
      Determines S (determiningList o \ siblings M p) (mains M p.val.2) := by
  obtain ⟨hC, he⟩ := (mem_incidences M).mp p.property
  obtain ⟨f, hf, hfe⟩ := exists_mem_ne (hM.size _ hC) p.val.1
  obtain ⟨B, o, hB, hsub, _, hop, _⟩ := exists_omission_pair hM p hf hfe
  have heb : p.val.1 ∈ B := hsub (mem_erase.mpr ⟨hfe.symm, he⟩)
  refine ⟨B, o, hB, by simpa only [hop] using o.siblings_subset p.val.1, ?_⟩
  simpa [Omission.siblingList, hop] using
    outside_siblingList_determines hS o (singleton_subset_iff.mpr heb) p.val.2

/-- Choose one list on which `Z_A` and the siblings at `J` recover `Z_J`.
Since `J ⊆ B`, the complementary sublist also recovers all these mains. -/
theorem exists_sibling_recovery (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    {J A : Finset (Fin m)} (hJ : M.Indep J) (hspan : M.rank (J ∪ A) = M.rank A) :
    ∃ (B : Finset (Fin m)) (o : Omission M B), M.IsBasis B ∧ J ⊆ B ∧
      Determines S (o.siblingList J ∪ mains M A) (mains M (J ∪ A)) := by
  obtain ⟨B, hB, hJB⟩ := M.exists_basis_extension hJ
  obtain ⟨o, ho⟩ := exists_omission_of_span hM hB hJB hspan
  refine ⟨B, o, hB, hJB, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hu, hz⟩ := agrees_union.mp hxy
  apply agrees_mains.mpr
  intro e he
  by_cases hea : e ∈ A
  · exact agrees_mains.mp hz e hea
  have hej := (mem_union.mp he).resolve_right hea
  have hsib : siblings M (o.pick e) ⊆ o.siblingList J :=
    fun _ hi => mem_biUnion.mpr ⟨e, hej, hi⟩
  have hsub : (o.pick e).val.2.erase (o.pick e).val.1 ⊆ A := by
    rw [o.first]
    exact ho e (mem_sdiff.mpr ⟨hej, hea⟩)
  simpa only [o.first] using
    (recover_incidence hS _ hx hy (hu.mono hsib) (hz.mono (mains_mono M hsub))).2

end Recovery

/-! ## Shannon bounds for uniform samples

Use the actual projection fibers, including their multiplicities. The only
analytic inequality needed is `log x ≤ x - 1`, applied to the ratio of a
comparison law to the observed law on its support.
-/

section UniformEntropy

open scoped Classical

variable {Ω α β γ : Type} [Fintype Ω]

private def mass (X : Ω → α) (a : α) : ℝ :=
  ∑ _ ∈ univ.filter (fun i => X i = a), (Fintype.card Ω : ℝ)⁻¹

private def H (X : Ω → α) : ℝ :=
  -∑ i, (Fintype.card Ω : ℝ)⁻¹ * Real.logb 2 (mass X (X i))

private theorem mass_nonneg (X : Ω → α) (a : α) : 0 ≤ mass X a :=
  sum_nonneg fun _ _ => by positivity

private theorem mass_pos (X : Ω → α) (i : Ω) : 0 < mass X (X i) := by
  have : Nonempty Ω := ⟨i⟩
  exact sum_pos (fun _ _ => by positivity) ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem mass_total [Nonempty Ω] [Fintype α] (X : Ω → α) :
    ∑ a, mass X a = 1 := by
  unfold mass
  rw [sum_fiberwise univ X]
  simp [Fintype.card_ne_zero]

private theorem mass_snd [Fintype α] (X : Ω → α) (Z : Ω → γ) (c : γ) :
    ∑ a, mass (fun i => (X i, Z i)) (a, c) = mass Z c := by
  unfold mass
  rw [← sum_fiberwise (univ.filter fun i => Z i = c) X]
  simp only [filter_filter, Prod.mk.injEq, and_comm]

private theorem mass_sum [Fintype α] (X : Ω → α) (g : α → ℝ) :
    ∑ i, (Fintype.card Ω : ℝ)⁻¹ * g (X i) = ∑ a, mass X a * g a := by
  simp only [mass, sum_mul]
  exact (sum_fiberwise_of_maps_to' (fun i _ => mem_univ (X i))
    (fun a => (Fintype.card Ω : ℝ)⁻¹ * g a)).symm

private theorem H_cross [Nonempty Ω] [Fintype α] (X : Ω → α) (q : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a ≤ 1) (hx : ∀ i, 0 < q (X i)) :
    H X ≤ -∑ i, (Fintype.card Ω : ℝ)⁻¹ * Real.logb 2 (q (X i)) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [H, neg_le_neg_iff, mass_sum X (fun a => Real.logb 2 (q a)),
    mass_sum X (fun a => Real.logb 2 (mass X a)), ← sub_nonpos, ← sum_sub_distrib]
  refine le_trans (b := ∑ a, (q a - mass X a) / Real.log 2) (sum_le_sum ?_) ?_
  · intro a _
    by_cases hp : mass X a = 0
    · simp only [hp, zero_mul, sub_zero]
      exact div_nonneg (hq a) hl.le
    have hp' := (mass_nonneg X a).lt_of_ne (Ne.symm hp)
    have hq' : 0 < q a := by
      by_contra hn
      apply hp
      refine sum_eq_zero fun i hi => ?_
      exact (hn ((mem_filter.mp hi).2 ▸ hx i)).elim
    rw [← mul_sub, ← Real.logb_div hq'.ne' hp, Real.logb, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl.le
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp'.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hp, mul_one]
  · rw [← sum_div, sum_sub_distrib, mass_total]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hl.le

private theorem H_le_card [Nonempty Ω] [Fintype α] (X : Ω → α) :
    H X ≤ Real.logb 2 (Fintype.card α) := by
  have : Nonempty α := Nonempty.map X inferInstance
  refine (H_cross X (fun _ => (Fintype.card α : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [Fintype.card_ne_zero]) (fun _ => by positivity)).trans_eq ?_
  simp [Real.logb_inv, Fintype.card_ne_zero]

private theorem H_injective [Nonempty Ω] {X : Ω → α} (hX : Function.Injective X) :
    H X = Real.logb 2 (Fintype.card Ω) := by
  have hm (i : Ω) : mass X (X i) = (Fintype.card Ω : ℝ)⁻¹ := by
    have hi : univ.filter (fun j => X j = X i) = {i} := by ext; simp [hX.eq_iff]
    rw [mass, hi, sum_singleton]
  simp [H, hm, Real.logb_inv, Fintype.card_ne_zero]

private theorem H_mono {X : Ω → α} {Y : Ω → β}
    (h : ∀ i j, X i = X j → Y i = Y j) : H Y ≤ H X := by
  apply neg_le_neg
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.logb_le_logb_of_le (by norm_num) (mass_pos X i) ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, h j i (mem_filter.mp hj).2⟩

private theorem H_congr {X : Ω → α} {Y : Ω → β}
    (h : ∀ i j, X i = X j ↔ Y i = Y j) : H X = H Y :=
  le_antisymm (H_mono fun i j => (h i j).mpr) (H_mono fun i j => (h i j).mp)

/-- Compare the joint law to `P(X | Z) P(Y)` when `Z` is a function of `Y`.
Empty conditioning fibers are harmless: the comparison mass is at most one. -/
private theorem H_cond_mono [Nonempty Ω] [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (h : ∀ i j, Y i = Y j → Z i = Z j) :
    H (fun i => (X i, Y i)) - H Y ≤ H (fun i => (X i, Z i)) - H Z := by
  have : Nonempty γ := Nonempty.map Z inferInstance
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff (f := Y) Z).mp (fun {i j} => h i j)
  let XZ := fun i => (X i, Z i)
  let q : α × β → ℝ := fun p => mass XZ (p.1, g p.2) * mass Y p.2 / mass Z (g p.2)
  have hq (p) : 0 ≤ q p :=
    div_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (mass_nonneg _ _)
  have hs : ∑ p, q p ≤ 1 := by
    rw [Fintype.sum_prod_type_right]
    refine le_trans (b := ∑ b, mass Y b) (sum_le_sum ?_) (mass_total Y).le
    intro b _
    simp only [q, XZ, ← sum_div, ← sum_mul, mass_snd]
    by_cases hz : mass Z (g b) = 0
    · simpa [hz] using mass_nonneg Y b
    · rw [mul_div_cancel_left₀ _ hz]
  have hobs (i) : q (X i, Y i) = mass XZ (XZ i) * mass Y (Y i) / mass Z (Z i) := by
    have hi : g (Y i) = Z i := (congrFun hg i).symm
    simp only [q, hi, XZ]
  have hpos (i) : 0 < q (X i, Y i) := by
    rw [hobs]
    exact div_pos (mul_pos (mass_pos _ _) (mass_pos _ _)) (mass_pos _ _)
  have hlog (i) : Real.logb 2 (q (X i, Y i)) =
      Real.logb 2 (mass XZ (XZ i)) + Real.logb 2 (mass Y (Y i)) -
      Real.logb 2 (mass Z (Z i)) := by
    rw [hobs, Real.logb_div (mul_ne_zero (mass_pos XZ i).ne' (mass_pos Y i).ne')
      (mass_pos Z i).ne', Real.logb_mul (mass_pos XZ i).ne' (mass_pos Y i).ne']
  have hc := H_cross (fun i => (X i, Y i)) q hq hs hpos
  simp only [hlog, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hc
  change _ ≤ H XZ - H Z
  unfold H at hc ⊢
  linarith only [hc]

private def observe (X : Ω → Fin v → α) (A : Finset (Fin v)) (x : Ω) (i : A) : α :=
  X x i.val

omit [Fintype Ω] in
private theorem observe_eq {X : Ω → Fin v → α} {A : Finset (Fin v)} {x y : Ω} :
    observe X A x = observe X A y ↔ ∀ i ∈ A, X x i = X y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

private theorem H_observe (X : Ω → Fin v → α) (A : Finset (Fin v)) :
    H (observe X A) = uniformProfile X A := by
  unfold H mass uniformProfile entropyProfile
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  refine congrArg ((Fintype.card Ω : ℝ)⁻¹ * ·) (congrArg (Real.logb 2) ?_)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [mem_filter]
  exact and_congr_right fun _ => observe_eq

end UniformEntropy

section StorageEntropy

/-- Normalized joint entropy on a uniform storage tuple. -/
def storageEntropy (S : Finset (Tuples v t)) (A : Finset (Fin v)) : ℝ :=
  uniformProfile (fun x : S => x.val) A / (t : ℝ)

def storageMutualInfo (S : Finset (Tuples v t)) (A B : Finset (Fin v)) : ℝ :=
  storageEntropy S A + storageEntropy S B - storageEntropy S (A ∪ B)

variable {S : Finset (Tuples v t)} {A B C : Finset (Fin v)}

theorem storageEntropy_le_of_determines (h : Determines S A B) :
    storageEntropy S B ≤ storageEntropy S A := by
  rw [storageEntropy, storageEntropy, ← H_observe, ← H_observe]
  refine div_le_div_of_nonneg_right (H_mono ?_) (by positivity)
  intro x y hxy
  exact observe_eq.mpr (h x x.property y y.property (observe_eq.mp hxy))

theorem storageEntropy_mono (S : Finset (Tuples v t)) (h : A ⊆ B) :
    storageEntropy S A ≤ storageEntropy S B :=
  storageEntropy_le_of_determines fun _ _ _ _ hxy => hxy.mono h

theorem storageEntropy_of_determines (hne : S.Nonempty) (h : Determines S A univ) :
    storageEntropy S A = Real.logb 2 S.card / (t : ℝ) := by
  have : Nonempty ↥S := hne.to_subtype
  have hi : Function.Injective (observe (fun x : S => x.val) A) := h.restrict_injective
  rw [storageEntropy, ← H_observe, H_injective hi, Fintype.card_coe]

theorem storageEntropy_univ (hne : S.Nonempty) :
    storageEntropy S univ = Real.logb 2 S.card / (t : ℝ) :=
  storageEntropy_of_determines hne fun _ _ _ _ h => h

theorem storageEntropy_le_card (hne : S.Nonempty) (ht : 0 < t) (A : Finset (Fin v)) :
    storageEntropy S A ≤ (A.card : ℝ) := by
  have : Nonempty ↥S := hne.to_subtype
  rw [storageEntropy, ← H_observe]
  apply (div_le_iff₀ (Nat.cast_pos.mpr ht : (0 : ℝ) < t)).mpr
  refine (H_le_card _).trans ?_
  rw [Fintype.card_fun, card_bits, Fintype.card_coe, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem storageEntropy_empty (hne : S.Nonempty) : storageEntropy S ∅ = 0 := by
  simp [storageEntropy, uniformProfile, entropyProfile, (card_pos.mpr hne).ne']

private theorem H_observe_union (S : Finset (Tuples v t)) (A B : Finset (Fin v)) :
    H (observe (fun x : S => x.val) (A ∪ B)) =
      H (fun y => (observe (fun x : S => x.val) A y, observe (fun x : S => x.val) B y)) := by
  refine H_congr fun x y => ?_
  rw [observe_eq, Prod.mk.injEq, observe_eq, observe_eq]
  exact agrees_union

/-- Conditional entropy decreases when the conditioning data are refined,
even if the weaker data are computed rather than a literal subset. -/
theorem storageEntropy_cond_mono (hne : S.Nonempty) (A : Finset (Fin v))
    (h : Determines S B C) :
    storageEntropy S (A ∪ B) - storageEntropy S B ≤
      storageEntropy S (A ∪ C) - storageEntropy S C := by
  have : Nonempty ↥S := hne.to_subtype
  simp only [storageEntropy, ← H_observe, H_observe_union, ← sub_div]
  refine div_le_div_of_nonneg_right (H_cond_mono _ _ _ ?_) (by positivity)
  intro x y hxy
  exact observe_eq.mpr (h x x.property y y.property (observe_eq.mp hxy))

theorem storageEntropy_subadd (hne : S.Nonempty) (A B : Finset (Fin v)) :
    storageEntropy S (A ∪ B) ≤ storageEntropy S A + storageEntropy S B := by
  have h : Determines S B ∅ := fun _ _ _ _ _ i hi => (notMem_empty i hi).elim
  have hc := storageEntropy_cond_mono hne A h
  rw [union_empty, storageEntropy_empty hne, sub_zero] at hc
  exact sub_le_iff_le_add.mp hc

theorem storageEntropy_deficit_mono (hne : S.Nonempty) (ht : 0 < t) (ha : A ⊆ B) :
    (A.card : ℝ) - storageEntropy S A ≤ (B.card : ℝ) - storageEntropy S B := by
  have hs := storageEntropy_subadd hne (B \ A) A
  rw [sdiff_union_of_subset ha] at hs
  have hc : ((B \ A).card : ℝ) + A.card = B.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ha
  linarith only [hc, hs, storageEntropy_le_card hne ht (B \ A)]

theorem storageEntropy_sublist (hne : S.Nonempty) (ht : 0 < t)
    (h : Determines S B univ) (ha : A ⊆ B) :
    (A.card : ℝ) - ((B.card : ℝ) - Real.logb 2 S.card / t) ≤ storageEntropy S A := by
  rw [← storageEntropy_of_determines hne h, sub_le_comm]
  exact storageEntropy_deficit_mono hne ht ha

theorem storageMutualInfo_comm (S : Finset (Tuples v t)) (A B : Finset (Fin v)) :
    storageMutualInfo S A B = storageMutualInfo S B A := by
  rw [storageMutualInfo, storageMutualInfo, add_comm, union_comm]

theorem storageMutualInfo_data_processing (hne : S.Nonempty) (A : Finset (Fin v))
    (h : Determines S B C) : storageMutualInfo S A C ≤ storageMutualInfo S A B := by
  unfold storageMutualInfo
  linarith only [storageEntropy_cond_mono hne A h]

/-- When `B` supplies the information missing from `A`, the entropy gain
is exactly the increase in mutual information with `B`. -/
theorem storageEntropy_sub_eq_mutualInfo_sub (hac : A ⊆ C) (h : Determines S (B ∪ A) C) :
    storageEntropy S C - storageEntropy S A =
      storageMutualInfo S B C - storageMutualInfo S B A := by
  have hd : Determines S (B ∪ A) (B ∪ C) := fun x hx y hy hxy =>
    agrees_union.mpr ⟨hxy.mono subset_union_left, h x hx y hy hxy⟩
  have he : storageEntropy S (B ∪ C) = storageEntropy S (B ∪ A) :=
    le_antisymm (storageEntropy_le_of_determines hd)
      (storageEntropy_mono S (union_subset_union (Subset.refl _) hac))
  unfold storageMutualInfo
  rw [he]
  ring

theorem storageEntropy_sub_le_mutualInfo (hne : S.Nonempty)
    (hac : A ⊆ C) (h : Determines S (B ∪ A) C) :
    storageEntropy S C - storageEntropy S A ≤ storageMutualInfo S B C := by
  rw [storageEntropy_sub_eq_mutualInfo_sub hac h]
  exact sub_le_self _ (sub_nonneg.mpr (storageEntropy_subadd hne B A))

theorem storageEntropy_mains (M : FiniteMatroid m)
    (S : Finset (Tuples (m + incidenceCount M) t)) (I : Finset (Fin m)) :
    storageEntropy S (mains M I) =
      uniformProfile (fun x : S => fun e => x.val (main M e)) I / (t : ℝ) := by
  rw [storageEntropy, ← H_observe, ← H_observe]
  refine congrArg (· / (t : ℝ)) (H_congr fun x y => ?_)
  rw [observe_eq, observe_eq]
  exact agrees_mains

end StorageEntropy

/-! ## Entropy of determining lists and removal of the siblings -/

section Deficit

variable {M : FiniteMatroid m} {B : Finset (Fin m)}
  {S : Finset (Tuples (m + incidenceCount M) t)}
  {U V : Finset (Fin (m + incidenceCount M))}

def storageDeficit (M : FiniteMatroid m) (S : Finset (Tuples (m + incidenceCount M) t)) : ℝ :=
  (circuitD M : ℝ) - Real.logb 2 S.card / (t : ℝ)

theorem storageEntropy_mains_le_card (hne : S.Nonempty) (ht : 0 < t) (J : Finset (Fin m)) :
    storageEntropy S (mains M J) ≤ (J.card : ℝ) := by
  simpa only [card_mains] using storageEntropy_le_card hne ht (mains M J)

theorem determiningList_entropy (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (o : Omission M B) :
    storageEntropy S (determiningList o) = Real.logb 2 S.card / (t : ℝ) :=
  storageEntropy_of_determines hne (determiningList_determines hS o)

theorem storageDeficit_nonneg (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) : 0 ≤ storageDeficit M S := by
  obtain ⟨B, _, hi, hr⟩ := M.exists_basis_subset univ
  have hB : M.IsBasis B := ⟨hi, hr⟩
  obtain ⟨o⟩ := exists_omission hM hB
  rw [storageDeficit, sub_nonneg, ← determiningList_entropy hS hne o,
    ← card_determiningList o hB]
  exact storageEntropy_le_card hne ht _

theorem deficit_le_storageDeficit (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤ storageDeficit M S := by
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr hS.card_le)
  exact sub_le_sub_left ((div_le_div_of_nonneg_right hl (by positivity)).trans
    (storageRate_le _ ht)) _

/-- One successful broadcast fiber witnesses every sublist and circuit
bound at once, with the exact logarithmic penalty for success probability. -/
theorem IndexCode.exists_fiber_deficit_bounds {b : ℕ} (C : IndexCode (circuitGraph M) t b)
    (hM : M.Reduced) (ht : 0 < t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ u : Bits b, let S := C.successSet.filter fun x => C.enc x = u
      S.Nonempty ∧ (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤ storageDeficit M S ∧
      storageDeficit M S ≤ ((b : ℝ) - Real.logb 2 q) / t - circuitK M := by
  obtain ⟨u, hne, hu⟩ := C.exists_fiber_of_success hq hs
  refine ⟨u, hne, deficit_le_storageDeficit (C.storage_fiber u) hne ht, ?_⟩
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [storageDeficit, le_sub_iff_add_le, sub_add_eq_add_sub, add_comm (circuitD M : ℝ),
    ← Nat.cast_add, circuitK_add_circuitD M hM, le_div_iff₀ ht', sub_mul,
    div_mul_cancel₀ _ ht'.ne', mul_comm]
  exact hu

theorem gamma_le_circuitD (M : FiniteMatroid m) (hM : M.Reduced) :
    AsymptoticStorageRate (circuitGraph M) ≤ (circuitD M : ℝ) := by
  apply asymptoticStorageRate_le
  intro t ht
  obtain ⟨S, hS, hs⟩ := exists_storageMax (circuitGraph M) t
  have hne := card_pos.mp (hs.symm ▸ storageMax_pos (circuitGraph M) t : 0 < S.card)
  rw [← hs]
  exact sub_nonneg.mp (storageDeficit_nonneg hM hS hne ht)

/-- Every sublist loses at most the deficit of the entire list. -/
theorem sublist_entropy (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B) (hu : U ⊆ determiningList o) :
    (U.card : ℝ) - storageDeficit M S ≤ storageEntropy S U := by
  rw [storageDeficit, ← card_determiningList o hB]
  exact storageEntropy_sublist hne ht (determiningList_determines hS o) hu

/-- Conditioning `U` on a function of its complement still leaves enough of
the deficit to pay for the entropy loss of any sublist `W` of that complement. -/
theorem sublist_cond_deficit (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B) (hu : U ⊆ determiningList o)
    (hv : Determines S (determiningList o \ U) V) {W : Finset (Fin (m + incidenceCount M))}
    (hw : W ⊆ determiningList o \ U) :
    (W.card : ℝ) - storageEntropy S W +
      ((U.card : ℝ) - (storageEntropy S (U ∪ V) - storageEntropy S V)) ≤ storageDeficit M S := by
  have h := storageEntropy_cond_mono hne U hv
  rw [union_sdiff_of_subset hu, determiningList_entropy hS hne o] at h
  have hc : ((determiningList o \ U).card : ℝ) + U.card = circuitD M := by
    exact_mod_cast (card_sdiff_add_card_eq_card hu).trans (card_determiningList o hB)
  rw [storageDeficit]
  linarith only [h, hc, storageEntropy_deficit_mono hne ht hw]

theorem sublist_cond_entropy (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B) (hu : U ⊆ determiningList o)
    (hv : Determines S (determiningList o \ U) V) :
    (U.card : ℝ) - storageDeficit M S ≤ storageEntropy S (U ∪ V) - storageEntropy S V := by
  rw [sub_le_comm]
  simpa only [card_empty, Nat.cast_zero, storageEntropy_empty hne, sub_zero, zero_add] using
    sublist_cond_deficit hS hne ht hB o hu hv (empty_subset _)

/-- The two marginal entropy losses and the mutual information add up to
the loss of the union, so they share a single deficit. -/
theorem sublist_mutualInfo_add_loss (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B)
    (hu : U ⊆ determiningList o) (hv : V ⊆ determiningList o) (hd : Disjoint U V) :
    ((U.card : ℝ) - storageEntropy S U) + ((V.card : ℝ) - storageEntropy S V) +
      storageMutualInfo S U V ≤ storageDeficit M S := by
  have h := sublist_entropy hS hne ht hB o (union_subset hu hv)
  rw [card_union_of_disjoint hd, Nat.cast_add] at h
  unfold storageMutualInfo
  linarith only [h]

theorem sublist_mutualInfo (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B)
    (hu : U ⊆ determiningList o) (hv : V ⊆ determiningList o) (hd : Disjoint U V) :
    storageMutualInfo S U V ≤ storageDeficit M S :=
  (le_add_of_nonneg_left (add_nonneg (sub_nonneg.mpr (storageEntropy_le_card hne ht U))
    (sub_nonneg.mpr (storageEntropy_le_card hne ht V)))).trans
    (sublist_mutualInfo_add_loss hS hne ht hB o hu hv hd)

theorem independent_entropy (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {I : Finset (Fin m)} (hi : M.Indep I) :
    (I.card : ℝ) - storageDeficit M S ≤ storageEntropy S (mains M I) := by
  obtain ⟨B, hB, hIB⟩ := M.exists_basis_extension hi
  obtain ⟨o⟩ := exists_omission hM hB
  have hsub : mains M I ⊆ determiningList o := (mains_mono M hIB).trans subset_union_left
  simpa only [card_mains] using sublist_entropy hS hne ht hB o hsub

theorem siblings_mutualInfo (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (p : Incidence M) :
    storageMutualInfo S (siblings M p) (mains M p.val.2) ≤ storageDeficit M S := by
  obtain ⟨B, o, hB, hu, hd⟩ := outside_siblings_determines hM hS p
  exact (storageMutualInfo_data_processing hne _ hd).trans
    (sublist_mutualInfo hS hne ht hB o hu sdiff_subset sdiff_disjoint.symm)

theorem siblingList_mutualInfo (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B)
    {J : Finset (Fin m)} (hJB : J ⊆ B) (W : Finset (Fin m)) :
    storageMutualInfo S (o.siblingList J) (mains M W) ≤ storageDeficit M S :=
  (storageMutualInfo_data_processing hne _ (outside_siblingList_determines hS o hJB W)).trans
    (sublist_mutualInfo hS hne ht hB o (o.siblingList_subset J) sdiff_subset sdiff_disjoint.symm)

theorem siblingList_cond_deficit (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (hB : M.IsBasis B) (o : Omission M B)
    {J : Finset (Fin m)} (hJB : J ⊆ B) (A : Finset (Fin m)) :
    (J.card : ℝ) - storageEntropy S (mains M J) + (((o.siblingList J).card : ℝ) -
      (storageEntropy S (o.siblingList J ∪ mains M A) - storageEntropy S (mains M A))) ≤
      storageDeficit M S := by
  simpa only [card_mains] using sublist_cond_deficit hS hne ht hB o (o.siblingList_subset J)
    (outside_siblingList_determines hS o hJB A)
    ((mains_mono M hJB).trans (o.mains_subset_outside J))

/-- Given the other circuit mains, the siblings `U` recover the missing
main. Thus `H(Z_e | Z_A) = I(U; Z_e | Z_A)` for every `A ⊇ C \ {e}`. -/
theorem sibling_increment_eq_mutualInfo_sub (hS : StorageSet (circuitGraph M) S)
    (p : Incidence M) {A : Finset (Fin m)} (ha : p.val.2.erase p.val.1 ⊆ A) :
    storageEntropy S (mains M (insert p.val.1 A)) - storageEntropy S (mains M A) =
      storageMutualInfo S (siblings M p) (mains M (insert p.val.1 A)) -
        storageMutualInfo S (siblings M p) (mains M A) := by
  apply storageEntropy_sub_eq_mutualInfo_sub (mains_mono M (subset_insert _ _))
  intro x hx y hy hxy
  obtain ⟨hu, hz⟩ := agrees_union.mp hxy
  apply agrees_mains.mpr
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact (recover_incidence hS p hx hy hu (hz.mono (mains_mono M ha))).2
  · exact agrees_mains.mp hz _ hf

theorem sibling_increment_le_mutualInfo (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (p : Incidence M) {A : Finset (Fin m)}
    (ha : p.val.2.erase p.val.1 ⊆ A) :
    storageEntropy S (mains M (insert p.val.1 A)) - storageEntropy S (mains M A) ≤
      storageMutualInfo S (siblings M p) (mains M (insert p.val.1 A)) := by
  rw [sibling_increment_eq_mutualInfo_sub hS p ha]
  exact sub_le_self _ (sub_nonneg.mpr (storageEntropy_subadd hne _ _))

/-- **Sibling removal.** `H(Z_e | Z_{C \ {e}}) ≤ δ` without conditioning on
any shares. The missing main is computed from the other mains and the
siblings, whose mutual information with all circuit mains is at most `δ`. -/
theorem sibling_removal (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {C : Finset (Fin m)} {e : Fin m}
    (hC : C ∈ M.circuits) (he : e ∈ C) :
    storageEntropy S (mains M C) - storageEntropy S (mains M (C.erase e)) ≤
      storageDeficit M S := by
  let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, he⟩⟩
  have h := sibling_increment_le_mutualInfo hS hne p (Subset.refl _)
  simp only [p, insert_erase he] at h
  exact h.trans (siblings_mutualInfo hM hS hne ht p)

/-- When `A` spans independent `J`, the shortfall of `H(Z_J)` from `|J|`
and the cost `H(Z_J | Z_A)` together are at most `δ`, not `2δ`. -/
theorem sibling_removal_indep_mutualInfo (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J A : Finset (Fin m)}
    (hJ : M.Indep J) (hspan : M.rank (J ∪ A) = M.rank A) :
    (J.card : ℝ) - storageDeficit M S ≤ storageMutualInfo S (mains M J) (mains M A) := by
  obtain ⟨B, o, hB, hJB, hd⟩ := exists_sibling_recovery hM hS hJ hspan
  have h := storageEntropy_sub_le_mutualInfo hne (mains_mono M subset_union_right) hd
  unfold storageMutualInfo at h ⊢
  rw [← mains_union]
  linarith only [h, siblingList_cond_deficit hS hne ht hB o hJB (J ∪ A),
    storageEntropy_le_card hne ht (o.siblingList J)]

/-- **Simultaneous sibling removal** with one deficit, irrespective of `J.card`. -/
theorem sibling_removal_indep (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J A : Finset (Fin m)}
    (hJ : M.Indep J) (hspan : M.rank (J ∪ A) = M.rank A) :
    storageEntropy S (mains M (J ∪ A)) - storageEntropy S (mains M A) ≤
      storageDeficit M S := by
  have h := sibling_removal_indep_mutualInfo hM hS hne ht hJ hspan
  rw [storageMutualInfo, ← mains_union] at h
  linarith only [h, storageEntropy_mains_le_card hne ht J]

end Deficit

/-! ## Charging sibling removal to individual bundles -/

section BundleDeficit

variable {M : FiniteMatroid m} {S : Finset (Tuples (m + incidenceCount M) t)}

/-- Given all mains, any one share is redundant. The shortfall from the
remaining `d_e - 1` units is independent of the choice of that share. -/
def bundleDeficit (M : FiniteMatroid m) (S : Finset (Tuples (m + incidenceCount M) t))
    (e : Fin m) : ℝ :=
  (((bundle M e).card - 1 : ℕ) : ℝ) -
    (storageEntropy S (bundle M e ∪ mains M univ) - storageEntropy S (mains M univ))

theorem bundleDeficit_eq_siblings (hS : StorageSet (circuitGraph M) S) (p : Incidence M) :
    bundleDeficit M S p.val.1 = ((siblings M p).card : ℝ) -
      (storageEntropy S (siblings M p ∪ mains M univ) - storageEntropy S (mains M univ)) := by
  have hd : Determines S (siblings M p ∪ mains M univ) (bundle M p.val.1 ∪ mains M univ) := by
    intro x hx y hy hxy
    obtain ⟨hu, hz⟩ := agrees_union.mp hxy
    refine agrees_union.mpr ⟨?_, hz⟩
    intro i hi
    by_cases he : i = share M p
    · subst i
      exact (recover_incidence hS p hx hy hu (hz.mono (mains_mono M (subset_univ _)))).1
    · exact hu i (mem_erase.mpr ⟨he, hi⟩)
  have heq := le_antisymm (storageEntropy_le_of_determines hd)
    (storageEntropy_mono S (union_subset_union (erase_subset _ _) (Subset.refl _)))
  rw [bundleDeficit, heq, siblings, card_erase_of_mem ((mem_bundle M).mpr rfl)]

private theorem bundleDeficit_nonneg_of_nonempty (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {e : Fin m} (he : (bundle M e).Nonempty) :
    0 ≤ bundleDeficit M S e := by
  obtain ⟨i, hi⟩ := he
  obtain ⟨p, hp, _⟩ := mem_image.mp hi
  rw [← (mem_filter.mp hp).2, bundleDeficit_eq_siblings hS p, sub_nonneg]
  exact (sub_le_iff_le_add.mpr (storageEntropy_subadd hne _ _)).trans
    (storageEntropy_le_card hne ht _)

theorem bundleDeficit_nonneg (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (e : Fin m) : 0 ≤ bundleDeficit M S e :=
  bundleDeficit_nonneg_of_nonempty hS hne ht (bundle_nonempty M hM e)

theorem siblings_mutualInfo_le_bundleDeficit (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (p : Incidence M) (W : Finset (Fin m)) :
    storageMutualInfo S (siblings M p) (mains M W) ≤ bundleDeficit M S p.val.1 := by
  have hd : Determines S (mains M univ) (mains M W) :=
    fun _ _ _ _ h => h.mono (mains_mono M (subset_univ W))
  refine (storageMutualInfo_data_processing hne _ hd).trans ?_
  rw [bundleDeficit_eq_siblings hS p, storageMutualInfo]
  linarith only [storageEntropy_le_card hne ht (siblings M p)]

/-- Rank minus main entropy, corrected by the cost of removing each bundle's siblings. -/
def storageRankLoss (M : FiniteMatroid m) (S : Finset (Tuples (m + incidenceCount M) t))
    (W : Finset (Fin m)) : ℝ :=
  (M.rank W : ℝ) + ∑ e ∈ W, bundleDeficit M S e - storageEntropy S (mains M W)

/-- When the rank stays fixed, the new main's entropy increment is paid for
by its own bundle. When the rank increases, one block suffices. -/
theorem storageRankLoss_mono (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty)
    (ht : 0 < t) : Monotone (storageRankLoss M S) := by
  have step (W : Finset (Fin m)) (e : Fin m) :
      storageRankLoss M S W ≤ storageRankLoss M S (insert e W) := by
    by_cases he : e ∈ W
    · rw [insert_eq_of_mem he]
    rw [storageRankLoss, storageRankLoss, sum_insert he]
    rcases (M.rank_mono (subset_insert e W)).eq_or_lt with hr | hr
    · obtain ⟨I, hIW, hi, hri⟩ := M.exists_basis_subset W
      obtain ⟨C, hC, heC, hCI⟩ := circuit_over_basis M hi (hIW.trans (subset_insert e W))
        (hri.trans hr) (mem_insert_self e W) (fun h => he (hIW h))
      let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩
      have hc := (sibling_increment_le_mutualInfo hS hne p (hCI.trans hIW)).trans
        (siblings_mutualInfo_le_bundleDeficit hS hne ht p _)
      simp only [p] at hc
      rw [hr]
      linarith only [hc]
    · have hc : 0 ≤ bundleDeficit M S e := by
        rcases (bundle M e).eq_empty_or_nonempty with hb | hb
        · simp [bundleDeficit, hb]
        exact bundleDeficit_nonneg_of_nonempty hS hne ht hb
      have hri : (M.rank W : ℝ) + 1 ≤ M.rank (insert e W) := by
        exact_mod_cast Nat.succ_le_of_lt hr
      have hsub := storageEntropy_subadd hne (mains M {e}) (mains M W)
      rw [← mains_union, singleton_union] at hsub
      have hcard := storageEntropy_mains_le_card hne ht {e}
      rw [card_singleton, Nat.cast_one] at hcard
      linarith only [hc, hri, hsub, hcard]
  intro A B hAB
  have aux (T : Finset (Fin m)) : storageRankLoss M S A ≤ storageRankLoss M S (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T _ ih => rw [insert_union]; exact ih.trans (step _ _)
  simpa only [union_eq_left.mpr hAB] using aux B

/-- At the ground set, conditional subadditivity of the bundles given all
mains bounds the corrected loss by the deficit of the entire storage set. -/
theorem storageRankLoss_bounds (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (W : Finset (Fin m)) :
    0 ≤ storageRankLoss M S W ∧ storageRankLoss M S W ≤ storageDeficit M S := by
  have hm := storageRankLoss_mono hS hne ht
  refine ⟨?_, (hm (subset_univ W)).trans ?_⟩
  · simpa [storageRankLoss, mains, storageEntropy_empty hne] using hm (empty_subset W)
  let Z := mains M univ
  have hsum (K : Finset (Fin m)) :
      storageEntropy S (K.biUnion (bundle M) ∪ Z) - storageEntropy S Z ≤
        ∑ e ∈ K, (storageEntropy S (bundle M e ∪ Z) - storageEntropy S Z) := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert e K he ih =>
      have hc := storageEntropy_cond_mono hne (bundle M e)
        (show Determines S (K.biUnion (bundle M) ∪ Z) Z from
          fun _ _ _ _ h => h.mono subset_union_right)
      rw [biUnion_insert, union_assoc, sum_insert he]
      linarith only [hc, ih]
  have hall : univ.biUnion (bundle M) ∪ Z = univ := by
    apply eq_univ_of_forall
    intro i
    rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · exact mem_union_right _ ((mem_mains M).mpr (mem_univ _))
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_univ _, (mem_bundle M).mpr rfl⟩)
  have hs := hsum univ
  rw [hall, storageEntropy_univ hne] at hs
  dsimp only [Z] at hs
  rw [storageRankLoss, storageDeficit, circuitD, Nat.cast_add]
  simp only [bundleDeficit]
  rw [sum_sub_distrib, ← Nat.cast_sum, sum_card_bundle_sub_one M hM]
  linarith only [hs]

/-- The corrected rank increment exceeds the conditional entropy by a
number in `[0, δ]`, even when neither set is independent. -/
theorem storage_rank_cond_entropy_bounds (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {A B : Finset (Fin m)} (h : A ⊆ B) :
    let R := (M.rank B : ℝ) - M.rank A + ∑ e ∈ B \ A, bundleDeficit M S e
    R - storageDeficit M S ≤ storageEntropy S (mains M B) - storageEntropy S (mains M A) ∧
    storageEntropy S (mains M B) - storageEntropy S (mains M A) ≤ R := by
  have hlo := (storageRankLoss_bounds hM hS hne ht A).1
  have hhi := (storageRankLoss_bounds hM hS hne ht B).2
  have hm := storageRankLoss_mono hS hne ht h
  unfold storageRankLoss at hlo hhi hm
  dsimp only
  rw [sum_sdiff_eq_sub h]
  constructor <;> linarith only [hlo, hhi, hm]

/-- Subtract two conditional entropy bounds. Only the bundles shared
outside the conditioning set survive; the two errors differ by at most `δ`. -/
theorem storage_rank_cond_mutualInfo_bounds (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {A B C : Finset (Fin m)} (ha : C ⊆ A) (hb : C ⊆ B) :
    |storageMutualInfo S (mains M A) (mains M B) - storageEntropy S (mains M C) -
      ((M.rank A : ℝ) + M.rank B - M.rank (A ∪ B) - M.rank C +
        ∑ e ∈ (A ∩ B) \ C, bundleDeficit M S e)| ≤ storageDeficit M S := by
  have hu : B ⊆ A ∪ B := subset_union_right
  obtain ⟨ha₁, ha₂⟩ := storage_rank_cond_entropy_bounds hM hS hne ht ha
  obtain ⟨hb₁, hb₂⟩ := storage_rank_cond_entropy_bounds hM hS hne ht hu
  rw [storageMutualInfo, ← mains_union, sum_sdiff_eq_sub (subset_inter ha hb), abs_le]
  simp only [sum_sdiff_eq_sub ha, sum_sdiff_eq_sub hu] at ha₁ ha₂ hb₁ hb₂
  have hs := sum_union_inter (s₁ := A) (s₂ := B) (f := bundleDeficit M S)
  constructor <;> linarith only [ha₁, ha₂, hb₁, hb₂, hs]

/-- Conditioning on the common mains cancels the bundle costs completely. -/
theorem storage_rank_submod_dist_le (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (A B : Finset (Fin m)) :
    |storageMutualInfo S (mains M A) (mains M B) - storageEntropy S (mains M (A ∩ B)) -
      ((M.rank A : ℝ) + M.rank B - M.rank (A ∪ B) - M.rank (A ∩ B))| ≤ storageDeficit M S := by
  simpa using storage_rank_cond_mutualInfo_bounds hM hS hne ht
    (inter_subset_left : A ∩ B ⊆ A) inter_subset_right

theorem storage_rank_mutualInfo_lower (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (A B : Finset (Fin m)) :
    (M.rank A : ℝ) + M.rank B - M.rank (A ∪ B) - storageDeficit M S ≤
      storageMutualInfo S (mains M A) (mains M B) := by
  have h := (abs_le.mp (storage_rank_cond_mutualInfo_bounds hM hS hne ht
    (empty_subset A) (empty_subset B))).1
  simp only [show mains M ∅ = ∅ by simp [mains], storageEntropy_empty hne, sub_zero,
    FiniteMatroid.rank_empty, Nat.cast_zero, sdiff_empty] at h
  have hc := sum_nonneg (s := A ∩ B) (fun e _ => bundleDeficit_nonneg hM hS hne ht e)
  linarith only [h, hc]

theorem sum_bundleDeficit_add_loss_le (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J : Finset (Fin m)} (hJ : M.Indep J) :
    (J.card : ℝ) - storageEntropy S (mains M J) + ∑ e ∈ J, bundleDeficit M S e ≤
      storageDeficit M S := by
  have h := (storageRankLoss_bounds hM hS hne ht J).2
  rw [storageRankLoss, hJ] at h
  linarith only [h]

theorem sum_bundleDeficit_le (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J : Finset (Fin m)} (hJ : M.Indep J) :
    ∑ e ∈ J, bundleDeficit M S e ≤ storageDeficit M S :=
  (le_add_of_nonneg_left (sub_nonneg.mpr (storageEntropy_mains_le_card hne ht J))).trans
    (sum_bundleDeficit_add_loss_le hM hS hne ht hJ)

/-- The conditioning circuit may be different at every element of `J`. -/
theorem sibling_removal_sum_add_loss (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J : Finset (Fin m)} (hJ : M.Indep J)
    (C : Fin m → Finset (Fin m)) (hC : ∀ e ∈ J, C e ∈ M.circuits ∧ e ∈ C e) :
    (J.card : ℝ) - storageEntropy S (mains M J) + ∑ e ∈ J, (storageEntropy S (mains M (C e)) -
      storageEntropy S (mains M ((C e).erase e))) ≤ storageDeficit M S := by
  refine le_trans (add_le_add_right (sum_le_sum ?_) _)
    (sum_bundleDeficit_add_loss_le hM hS hne ht hJ)
  intro e he
  let p : Incidence M := ⟨(e, C e), (mem_incidences M).mpr (hC e he)⟩
  have h := (sibling_increment_le_mutualInfo hS hne p (Subset.refl _)).trans
    (siblings_mutualInfo_le_bundleDeficit hS hne ht p _)
  simpa only [p, insert_erase (hC e he).2] using h

theorem sibling_removal_sum (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {J : Finset (Fin m)} (hJ : M.Indep J)
    (C : Fin m → Finset (Fin m)) (hC : ∀ e ∈ J, C e ∈ M.circuits ∧ e ∈ C e) :
    ∑ e ∈ J, (storageEntropy S (mains M (C e)) -
      storageEntropy S (mains M ((C e).erase e))) ≤ storageDeficit M S :=
  (le_add_of_nonneg_left (sub_nonneg.mpr (storageEntropy_mains_le_card hne ht J))).trans
    (sibling_removal_sum_add_loss hM hS hne ht hJ C hC)

end BundleDeficit

private theorem indep_singleton_of_reduced {M : FiniteMatroid m} (hM : M.Reduced) (e : Fin m) :
    M.Indep {e} := by
  obtain ⟨C, hC, he⟩ := hM.incident e
  obtain ⟨f, hf, hfe⟩ := exists_mem_ne (hM.size C hC) e
  exact ((M.mem_circuits.mp hC).erase_indep hf).subset
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hfe.symm, he⟩))

/-! ## Recovering the rank profile and the lower half of the sandwich -/

section RankProfile

variable {M : FiniteMatroid m} {S : Finset (Tuples (m + incidenceCount M) t)}

/-- Given a basis `I` of `W`, charge one deficit for each independent set
covering `W \ I`. Overlap is allowed, as are elements outside `W`. -/
theorem storage_rank_upper_of_cover (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {I W : Finset (Fin m)}
    (hIW : I ⊆ W) (hi : M.Indep I) (hr : I.card = M.rank W)
    {ι : Type} (T : Finset ι) (F : ι → Finset (Fin m)) (hF : ∀ i ∈ T, M.Indep (F i))
    (hcover : W \ I ⊆ T.biUnion F) :
    storageEntropy S (mains M W) ≤ (M.rank W : ℝ) + (T.card : ℝ) * storageDeficit M S := by
  classical
  let U (R : Finset ι) := (W ∩ R.biUnion F) ∪ I
  have hu (R : Finset ι) : M.rank (U R) = M.rank W := by
    apply le_antisymm (M.rank_mono (union_subset inter_subset_left hIW))
    rw [← hr, ← hi]
    exact M.rank_mono subset_union_right
  have hbound (R : Finset ι) (hR : R ⊆ T) :
      storageEntropy S (mains M (U R)) ≤ (M.rank W : ℝ) + (R.card : ℝ) * storageDeficit M S := by
    induction R using Finset.induction_on with
    | empty => simpa [U, ← hr] using storageEntropy_le_card hne ht (mains M I)
    | @insert i R hiR ih =>
      obtain ⟨hiT, hR⟩ := insert_subset_iff.mp hR
      have heq : U (insert i R) = W ∩ F i ∪ U R := by
        simp only [U, biUnion_insert, inter_union_distrib_left, union_assoc]
      have hspan : M.rank (W ∩ F i ∪ U R) = M.rank (U R) := by rw [← heq, hu, hu]
      have hstep := sibling_removal_indep hM hS hne ht ((hF i hiT).subset inter_subset_right) hspan
      rw [heq, card_insert_of_notMem hiR, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hstep, ih hR]
  have hsub : W ⊆ U T := by
    intro e he
    by_cases hei : e ∈ I
    · exact mem_union_right _ hei
    · exact mem_union_left _ (mem_inter.mpr ⟨he, hcover (mem_sdiff.mpr ⟨he, hei⟩)⟩)
  exact (storageEntropy_mono S (mains_mono M hsub)).trans (hbound T (Subset.refl _))

/-- Each element outside a basis of the restriction adds at most `δ`, while
the whole independent sublist loses at most `δ` in total. -/
theorem storage_rank_bounds (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (W : Finset (Fin m)) :
    (M.rank W : ℝ) - storageDeficit M S ≤ storageEntropy S (mains M W) ∧
    storageEntropy S (mains M W) ≤ (M.rank W : ℝ) +
      ((W.card : ℝ) - M.rank W) * storageDeficit M S := by
  obtain ⟨I, hIW, hi, hr⟩ := M.exists_basis_subset W
  constructor
  · rw [← hr]
    exact (independent_entropy hM hS hne ht hi).trans (storageEntropy_mono S (mains_mono M hIW))
  have h := storage_rank_upper_of_cover hM hS hne ht hIW hi hr (W \ I) (fun e => {e})
    (fun e _ => indep_singleton_of_reduced hM e) (by simp)
  rwa [card_sdiff_of_subset hIW, Nat.cast_sub (card_le_card hIW), hr] at h

/-- Peel off the minimum weight, extend the resulting independent set, and
use the density inequality for the constant part of the weights. -/
private theorem exists_heavy_basis (M : FiniteMatroid m) (W : Finset (Fin m)) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ A ⊆ W, (A.card : ℝ) ≤ ρ * M.rank A)
    (w : Fin m → ℝ) (hw : ∀ e ∈ W, 0 ≤ w e) :
    ∃ I ⊆ W, M.Indep I ∧ I.card = M.rank W ∧ ∑ e ∈ W, w e ≤ ρ * ∑ e ∈ I, w e := by
  induction W using Finset.strongInductionOn generalizing w with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp [FiniteMatroid.Indep]⟩
    obtain ⟨e, he, hmin⟩ := W.exists_min_image w hne
    obtain ⟨J, hJ, hj, _, hsum⟩ := ih _ (erase_ssubset he)
      (fun A hA => hd A (hA.trans (erase_subset e W))) (fun x => w x - w e)
      (fun x hx => sub_nonneg.mpr (hmin x (mem_erase.mp hx).2))
    obtain ⟨I, hJI, hIW, hi, hr⟩ := M.exists_basis_between hj (hJ.trans (erase_subset e W))
    have hs : ∑ x ∈ W, (w x - w e) ≤ ρ * ∑ x ∈ I, (w x - w e) := by
      rw [← add_sum_erase W _ he, sub_self, zero_add]
      exact hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hJI
        (fun x hx _ => sub_nonneg.mpr (hmin x (hIW hx)))) (zero_le_one.trans hρ))
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hr] at hs
    refine ⟨I, hIW, hi, hr, ?_⟩
    linarith only [hs, mul_le_mul_of_nonneg_right (hd W (Subset.refl W)) (hw e he)]

theorem storage_rank_upper_of_bundleDeficit (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) {I W : Finset (Fin m)}
    (hIW : I ⊆ W) (hi : M.Indep I) (hr : I.card = M.rank W) :
    storageEntropy S (mains M W) ≤ storageEntropy S (mains M I) +
      ∑ e ∈ W \ I, bundleDeficit M S e := by
  have h := storageRankLoss_mono hS hne ht hIW
  rw [storageRankLoss, storageRankLoss, hi, hr] at h
  rw [sum_sdiff_eq_sub hIW]
  linarith only [h]

/-- A basis capturing at least `1 / ρ` of the bundle deficits leaves at most
`(ρ - 1)δ` to pay for all excess main entropy. No thinning of `S` is used. -/
theorem storage_rank_upper_of_density (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) (W : Finset (Fin m)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hd : ∀ A ⊆ W, (A.card : ℝ) ≤ ρ * M.rank A) :
    storageEntropy S (mains M W) ≤ (M.rank W : ℝ) + (ρ - 1) * storageDeficit M S := by
  obtain ⟨I, hIW, hi, hr, hw⟩ := exists_heavy_basis M W hρ hd (bundleDeficit M S)
    (fun e _ => bundleDeficit_nonneg hM hS hne ht e)
  have hs := sum_bundleDeficit_le hM hS hne ht hi
  have hx := storage_rank_upper_of_bundleDeficit hS hne ht hIW hi hr
  rw [sum_sdiff_eq_sub hIW] at hx
  have hc := storageEntropy_mains_le_card hne ht I
  rw [hr] at hc
  linarith only [hx, hc, hw, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hρ)]

theorem nullity_le_ground_nullity (M : FiniteMatroid m) (W : Finset (Fin m)) :
    (W.card : ℝ) - M.rank W ≤ (m : ℝ) - M.rank univ := by
  have hs := M.rank_submod W (univ \ W)
  rw [union_sdiff_of_subset (subset_univ W)] at hs
  have hc := card_sdiff_add_card_eq_card (subset_univ W)
  rw [card_univ, Fintype.card_fin] at hc
  have hr := M.rank_le_card (univ \ W)
  have h : (W.card : ℝ) + M.rank univ ≤ (m : ℝ) + M.rank W := by
    exact_mod_cast (by omega : W.card + M.rank univ ≤ m + M.rank W)
  linarith only [h]

theorem storageEntropy_mains_mem (M : FiniteMatroid m)
    {S : Finset (Tuples (m + incidenceCount M) t)} (hne : S.Nonempty) (ht : 0 < t) :
    (fun W => storageEntropy S (mains M W)) ∈ entropyCone m := by
  have : Nonempty ↥S := hne.to_subtype
  simp_rw [storageEntropy_mains]
  exact normalized_uniform_mem _ ht

private theorem storage_rank_dist_le_of_upper (hM : M.Reduced)
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t)
    {c : ℝ} (hc : 1 ≤ c)
    (hu : ∀ W, storageEntropy S (mains M W) ≤ (M.rank W : ℝ) + c * storageDeficit M S) :
    dist M.rankProfile (fun W => storageEntropy S (mains M W)) ≤ c * storageDeficit M S := by
  have hd := storageDeficit_nonneg hM hS hne ht
  apply (dist_pi_le_iff (mul_nonneg (zero_le_one.trans hc) hd)).mpr
  intro W
  rw [Real.dist_eq, FiniteMatroid.rankProfile, abs_le]
  constructor
  · linarith only [hu W]
  · linarith only [(storage_rank_bounds hM hS hne ht W).1, mul_le_mul_of_nonneg_right hc hd]

/-- The upper error coefficient is the nullity of the restriction. Its
maximum, the ground nullity, is at least one and also covers the lower error. -/
theorem storage_rank_dist_le (hM : M.Reduced)
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t) :
    dist M.rankProfile (fun W => storageEntropy S (mains M W)) ≤
      ((m : ℝ) - M.rank univ) * storageDeficit M S := by
  have hm : (1 : ℝ) ≤ (m : ℝ) - M.rank univ := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast Nat.succ_le_of_lt (rank_lt_groundSize M hM)
  refine storage_rank_dist_le_of_upper hM hS hne ht hm fun W => ?_
  exact (storage_rank_bounds hM hS hne ht W).2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (nullity_le_ground_nullity M W)
      (storageDeficit_nonneg hM hS hne ht)) _)

open Filter Topology in
/-- At saturation, every sequence of maximum storage sets recovers the rank
profile in the sup metric. No blocklength need attain the limiting rate. -/
theorem tendsto_storage_main_profile (M : FiniteMatroid m) (hM : M.Reduced)
    (hγ : AsymptoticStorageRate (circuitGraph M) = (circuitD M : ℝ))
    {S : ∀ n : ℕ, Finset (Tuples (m + incidenceCount M) n)}
    (hS : ∀ n, StorageSet (circuitGraph M) (S n))
    (hmax : ∀ n, (S n).card = storageMax (circuitGraph M) n) :
    Tendsto (fun n W => storageEntropy (S n) (mains M W)) atTop (𝓝 M.rankProfile) := by
  have hl := ((tendsto_const_nhds (x := (circuitD M : ℝ))).sub
    (tendsto_storageRate (circuitGraph M))).const_mul ((m : ℝ) - M.rank univ)
  rw [hγ, sub_self, mul_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne := card_pos.mp ((hmax n).symm ▸ storageMax_pos (circuitGraph M) n : 0 < (S n).card)
  rw [dist_comm, ← hmax n]
  exact storage_rank_dist_le hM (hS n) hne hn

theorem distance_le_nullity_mul_storageDeficit (hM : M.Reduced)
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t) :
    M.entropyDistance ≤ ((m : ℝ) - M.rank univ) * storageDeficit M S :=
  (Metric.infDist_le_dist_of_mem (storageEntropy_mains_mem M hne ht)).trans
    (storage_rank_dist_le hM hS hne ht)

theorem distance_le_storageDeficit (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    (hne : S.Nonempty) (ht : 0 < t) :
    M.entropyDistance ≤ (m : ℝ) * storageDeficit M S :=
  (distance_le_nullity_mul_storageDeficit hM hS hne ht).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
      (storageDeficit_nonneg hM hS hne ht))

/-- Pass a bound valid at every blocklength to the supremum without
assuming the existence of a capacity-achieving finite code. -/
private theorem distance_le_mul_deficit_of_storage (M : FiniteMatroid m) {c : ℝ} (hc : 0 < c)
    (h : ∀ {t : ℕ} {S : Finset (Tuples (m + incidenceCount M) t)},
      StorageSet (circuitGraph M) S → S.Nonempty → 0 < t →
      M.entropyDistance ≤ c * storageDeficit M S) :
    M.entropyDistance ≤ c * ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M)) := by
  rw [mul_comm, ← div_le_iff₀ hc, le_sub_comm]
  apply asymptoticStorageRate_le
  intro t ht
  obtain ⟨S, hS, hs⟩ := exists_storageMax (circuitGraph M) t
  have hne := card_pos.mp (hs.symm ▸ storageMax_pos (circuitGraph M) t : 0 < S.card)
  rw [← hs, le_sub_comm, div_le_iff₀ hc, mul_comm]
  exact h hS hne ht

theorem distance_le_nullity_mul_deficit (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance ≤ ((m : ℝ) - M.rank univ) *
      ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M)) :=
  distance_le_mul_deficit_of_storage M (sub_pos.mpr (Nat.cast_lt.mpr (rank_lt_groundSize M hM)))
    (distance_le_nullity_mul_storageDeficit hM)

theorem distance_le_mul_deficit (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance ≤ (m : ℝ) *
      ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M)) :=
  (distance_le_nullity_mul_deficit M hM).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
      (sub_nonneg.mpr (gamma_le_circuitD M hM)))

theorem lower_sandwich (M : FiniteMatroid m) (hM : M.Reduced) {β : ℝ}
    (hβ : β = ((m + incidenceCount M : ℕ) : ℝ) - AsymptoticStorageRate (circuitGraph M)) :
    M.entropyDistance / m ≤ β - circuitK M ∧
    β - circuitK M = (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) := by
  have heq : β - circuitK M =
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) := by
    have hv : (circuitK M : ℝ) + circuitD M = ((m + incidenceCount M : ℕ) : ℝ) := by
      exact_mod_cast circuitK_add_circuitD M hM
    linarith only [hv, hβ]
  refine ⟨?_, heq⟩
  rw [heq, div_le_iff₀ (Nat.cast_pos.mpr hM.pos : (0 : ℝ) < m), mul_comm]
  exact distance_le_mul_deficit M hM

theorem broadcastRate_lower_sandwich (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / m ≤ BroadcastRate (circuitGraph M) - circuitK M ∧
    BroadcastRate (circuitGraph M) - circuitK M =
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) :=
  lower_sandwich M hM (broadcastRate_eq_sub_storageRate _)

theorem zeroErrorBroadcastRate_lower_sandwich (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / m ≤ ZeroErrorBroadcastRate (circuitGraph M) - circuitK M ∧
    ZeroErrorBroadcastRate (circuitGraph M) - circuitK M =
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) :=
  lower_sandwich M hM (zeroErrorBroadcastRate_eq_sub_storageRate _)

theorem broadcastRate_nullity_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - M.rank univ) ≤ BroadcastRate (circuitGraph M) - circuitK M := by
  have hm : (0 : ℝ) < (m : ℝ) - M.rank univ :=
    sub_pos.mpr (Nat.cast_lt.mpr (rank_lt_groundSize M hM))
  rw [(broadcastRate_lower_sandwich M hM).2, div_le_iff₀ hm, mul_comm]
  exact distance_le_nullity_mul_deficit M hM

theorem zeroErrorBroadcastRate_nullity_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - M.rank univ) ≤
      ZeroErrorBroadcastRate (circuitGraph M) - circuitK M := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_nullity_lower_bound M hM

end RankProfile

section IndependentCover

variable (M : FiniteMatroid m) (hM : M.Reduced) {q : ℕ}
  (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
  (hcover : ∀ e, ∃ i, e ∈ F i)

include hM hF hcover

theorem independent_cover_pos : 0 < q := by
  have hlt : (F 0).card < (univ : Finset (Fin m)).card := by
    rw [← hF 0, card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (M.rank_mono (subset_univ _)) (rank_lt_groundSize M hM)
  obtain ⟨e, _, he⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, hi⟩ := hcover e
  have : i ≠ 0 := fun h => he (h ▸ hi)
  omega

/-- Extend the first color inside each restriction to a basis. Only the
remaining `q` independent sets need to pay a deficit. -/
theorem distance_le_cover_mul_storageDeficit {S : Finset (Tuples (m + incidenceCount M) t)}
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t) :
    M.entropyDistance ≤ (q : ℝ) * storageDeficit M S := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast independent_cover_pos M hM F hF hcover
  refine (Metric.infDist_le_dist_of_mem (storageEntropy_mains_mem M hne ht)).trans
    (storage_rank_dist_le_of_upper hM hS hne ht hq fun W => ?_)
  obtain ⟨I, hsub, hIW, hi, hr⟩ := M.exists_basis_between
    ((hF 0).subset (inter_subset_right : W ∩ F 0 ⊆ F 0)) inter_subset_left
  have hres : W \ I ⊆ (univ.erase (0 : Fin (q + 1))).biUnion F := by
    intro e he
    obtain ⟨hew, hei⟩ := mem_sdiff.mp he
    obtain ⟨i, hi⟩ := hcover e
    have hne : i ≠ 0 := fun h => hei (hsub (mem_inter.mpr ⟨hew, h ▸ hi⟩))
    exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hne, mem_univ _⟩, hi⟩
  simpa using storage_rank_upper_of_cover hM hS hne ht hIW hi hr _ F (fun i _ => hF i) hres

theorem distance_le_cover_mul_deficit :
    M.entropyDistance ≤ (q : ℝ) *
      ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M)) :=
  distance_le_mul_deficit_of_storage M (Nat.cast_pos.mpr (independent_cover_pos M hM F hF hcover))
    (distance_le_cover_mul_storageDeficit M hM F hF hcover)

theorem broadcastRate_cover_lower_bound :
    M.entropyDistance / q ≤ BroadcastRate (circuitGraph M) - circuitK M := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (independent_cover_pos M hM F hF hcover)
  rw [(broadcastRate_lower_sandwich M hM).2, div_le_iff₀ hq, mul_comm]
  exact distance_le_cover_mul_deficit M hM F hF hcover

theorem zeroErrorBroadcastRate_cover_lower_bound :
    M.entropyDistance / q ≤ ZeroErrorBroadcastRate (circuitGraph M) - circuitK M := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_cover_lower_bound M hM F hF hcover

end IndependentCover

/-! ## Finite sibling removal -/

section FiniteRemoval

private theorem sum_card_fiber_images_le {Ω U Y : Type} [DecidableEq U] [DecidableEq Y]
    [Fintype Y] (S : Finset Ω) (u : Ω → U) (y : Ω → Y)
    (h : ∀ i ∈ S, ∀ j ∈ S, u i = u j → y i = y j) :
    ∑ a, ((S.filter fun i => y i = a).image u).card ≤ (S.image u).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun _ _ => image_subset_image (filter_subset _ _))
  · intro a _ b _ hab
    refine disjoint_left.mpr fun _ ha hb => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, heq⟩ := mem_image.mp hb
    obtain ⟨hi, hia⟩ := mem_filter.mp hi
    obtain ⟨hj, hjb⟩ := mem_filter.mp hj
    exact hab (hia.symm.trans ((h i hi j hj heq.symm).trans hjb))

/-- Within one side-information fiber, the bounding rectangles for distinct
answers have disjoint row and column projections. For a most frequent answer
`a`, the two empty cross rectangles with `b ≠ a` pay twice the cost of `b`. -/
private theorem predict_fiber {Ω U V Y : Type} [DecidableEq U] [DecidableEq V]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (S : Finset Ω) (u : Ω → U) (v : Ω → V) (y : Ω → Y)
    (hinj : Set.InjOn (fun i => (u i, v i)) ↑S)
    (hu : ∀ i ∈ S, ∀ j ∈ S, u i = u j → y i = y j)
    (hv : ∀ i ∈ S, ∀ j ∈ S, v i = v j → y i = y j) :
    ∃ a, S.card + 2 * (S.filter fun i => y i ≠ a).card ≤ (S.image u).card * (S.image v).card := by
  let R (a : Y) := S.filter fun i => y i = a
  let p (a : Y) := ((R a).image u).card
  let q (a : Y) := ((R a).image v).card
  have hrect (a) : (R a).card ≤ p a * q a := by
    unfold p q
    rw [← card_product]
    refine card_le_card_of_injOn (fun i => (u i, v i)) ?_ (hinj.mono (filter_subset _ _))
    exact fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi, mem_image_of_mem _ hi⟩
  obtain ⟨a, ha, hmax⟩ := univ.exists_max_image (fun a => (R a).card) univ_nonempty
  let T := univ.erase a
  have hcost (b) (hb : b ∈ T) : (R b).card + 2 * (R b).card ≤
      p b * (∑ c ∈ T, q c) + (p b * q a + p a * q b) := by
    refine add_le_add ((hrect b).trans (Nat.mul_le_mul_left _
      (single_le_sum (fun c _ => Nat.zero_le (q c)) hb))) ?_
    have hprod := Nat.mul_le_mul (hrect b) ((hmax b (mem_univ b)).trans (hrect a))
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [hprod, two_mul_le_add_sq (p b * q a) (p a * q b)]
  have hsum := sum_le_sum hcost
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  have hs : S.card = ∑ b, (R b).card := card_eq_sum_card_fiberwise (f := y) (fun _ _ => mem_univ _)
  have he : (S.filter fun i => y i ≠ a).card = ∑ b ∈ T, (R b).card := by
    simp [R, T, sum_card_fiberwise_eq_card_filter]
  refine ⟨a, le_trans ?_ (Nat.mul_le_mul (sum_card_fiber_images_le S u y hu)
    (sum_card_fiber_images_le S v y hv))⟩
  rw [hs, he, ← add_sum_erase _ (fun b => (R b).card) ha, ← add_sum_erase _ p ha,
    ← add_sum_erase _ q ha]
  linarith only [hrect a, hsum]

private theorem sum_fiber_errors {Ω X : Type} [DecidableEq X] [Fintype X]
    (S : Finset Ω) (x : Ω → X) (P : X → Ω → Prop) [∀ a, DecidablePred (P a)]
    {k : X → ℕ} (h : ∀ a, (S.filter fun i => x i = a).card +
      2 * ((S.filter fun i => x i = a).filter (P a)).card ≤ k a) :
    S.card + 2 * (S.filter fun i => P (x i) i).card ≤ ∑ a, k a := by
  have he (a) : ((S.filter fun i => x i = a).filter (P a)) =
      (S.filter fun i => P (x i) i).filter fun i => x i = a := by
    ext i
    by_cases h : x i = a <;> simp [h]
  have hs := sum_le_sum (s := univ) fun a _ => h a
  simp_rw [he, sum_add_distrib, ← mul_sum] at hs
  simpa [sum_card_fiberwise_eq_card_filter] using hs

private theorem predict_without_siblings {Ω U V X Y : Type} [Fintype U] [Fintype V]
    [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (S : Finset Ω) (u : Ω → U) (v : Ω → V) (x : Ω → X) (y : Ω → Y)
    (hinj : Set.InjOn (fun i => (u i, v i)) ↑S)
    (hu : ∀ i ∈ S, ∀ j ∈ S, u i = u j → x i = x j → y i = y j)
    (hv : ∀ i ∈ S, ∀ j ∈ S, v i = v j → x i = x j ∧ y i = y j) :
    ∃ g : X → Y, S.card + 2 * (S.filter fun i => y i ≠ g (x i)).card ≤
      Fintype.card U * Fintype.card V := by
  classical
  let T (a : X) := S.filter fun i => x i = a
  have h (a) : ∃ b, (T a).card + 2 * ((T a).filter fun i => y i ≠ b).card ≤
      Fintype.card U * ((T a).image v).card := by
    obtain ⟨b, hb⟩ := predict_fiber (T a) u v y (hinj.mono (filter_subset _ _))
      (fun i hi j hj he => hu i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 he
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
      (fun i hi j hj he => (hv i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 he).2)
    exact ⟨b, hb.trans (Nat.mul_le_mul_right _ ((T a).image u).card_le_univ)⟩
  choose g hg using h
  have hsum := sum_fiber_errors S x (fun a i => y i ≠ g a) hg
  rw [← mul_sum] at hsum
  exact ⟨g, hsum.trans (Nat.mul_le_mul_left _ ((sum_card_fiber_images_le S v x
    (fun i hi j hj he => (hv i hi j hj he).1)).trans (S.image v).card_le_univ))⟩

variable {M : FiniteMatroid m} {S : Finset (Tuples (m + incidenceCount M) t)}

/-- A single decoder predicts all of `Z_J` from `Z_A` alone. Each wrong
prediction costs at least two missing rows in the determining list. -/
theorem sibling_removal_indep_card (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    {J A : Finset (Fin m)} (hJ : M.Indep J) (hspan : M.rank (J ∪ A) = M.rank A) :
    ∃ g : (↥A → Bits t) → (↥J → Bits t), S.card + 2 *
      (S.filter fun x => J.restrict (x ∘ main M) ≠ g (A.restrict (x ∘ main M))).card ≤
      2 ^ (t * circuitD M) := by
  obtain ⟨B, o, hB, hJB, hd⟩ := exists_sibling_recovery hM hS hJ hspan
  let U := o.siblingList J
  let V := determiningList o \ U
  have hout := outside_siblingList_determines hS o hJB (J ∪ A)
  have hw {x y : Tuples (m + incidenceCount M) t} {W : Finset (Fin (m + incidenceCount M))} :
      W.restrict x = W.restrict y ↔ Agrees x y W :=
    observe_eq (X := id) (x := x) (y := y) (A := W)
  have hz {x y : Tuples (m + incidenceCount M) t} {W : Finset (Fin m)} :
      W.restrict (x ∘ main M) = W.restrict (y ∘ main M) ↔ Agrees x y (mains M W) :=
    (observe_eq (X := fun z => z ∘ main M) (x := x) (y := y) (A := W)).trans agrees_mains.symm
  have hc : Fintype.card (↥U → Bits t) * Fintype.card (↥V → Bits t) = 2 ^ (t * circuitD M) := by
    rw [Fintype.card_fun, card_bits, Fintype.card_fun, card_bits, Fintype.card_coe, Fintype.card_coe,
      ← pow_add, add_comm U.card, card_sdiff_add_card_eq_card (o.siblingList_subset J),
      card_determiningList o hB, pow_mul]
  rw [← hc]
  apply predict_without_siblings S U.restrict V.restrict
    (fun x => A.restrict (x ∘ main M)) (fun x => J.restrict (x ∘ main M))
  · intro x hx y hy hxy
    obtain ⟨hu, hv⟩ := Prod.mk.inj hxy
    have hall := agrees_union.mpr ⟨hw.mp hv, hw.mp hu⟩
    rw [sdiff_union_of_subset (o.siblingList_subset J)] at hall
    exact (determiningList_determines hS o).eq_of_agrees x hx y hy hall
  · intro x hx y hy hu ha
    have hall := hd x hx y hy (agrees_union.mpr ⟨hw.mp hu, hz.mp ha⟩)
    exact hz.mpr (hall.mono (mains_mono M subset_union_left))
  · intro x hx y hy hv
    have hall := hout x hx y hy (hw.mp hv)
    exact ⟨hz.mpr (hall.mono (mains_mono M subset_union_right)),
      hz.mpr (hall.mono (mains_mono M subset_union_left))⟩

/-- Finite form of sibling removal for one circuit incidence, including
empty storage sets and zero-width blocks. -/
theorem sibling_removal_card (hM : M.Reduced) (hS : StorageSet (circuitGraph M) S)
    {C : Finset (Fin m)} {e : Fin m} (hC : C ∈ M.circuits) (he : e ∈ C) :
    ∃ g : (↥(C.erase e) → Bits t) → Bits t, S.card + 2 *
      (S.filter fun x => x (main M e) ≠ g ((C.erase e).restrict (x ∘ main M))).card ≤
      2 ^ (t * circuitD M) := by
  have hspan : M.rank ({e} ∪ C.erase e) = M.rank (C.erase e) := by
    rw [singleton_union, insert_erase he, (M.mem_circuits.mp hC).rank_erase he]
  obtain ⟨g, hg⟩ := sibling_removal_indep_card hM hS (indep_singleton_of_reduced hM e) hspan
  refine ⟨fun w => g w ⟨e, mem_singleton_self e⟩, le_trans ?_ hg⟩
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card ?_)) _
  intro x hx
  obtain ⟨hx, hne⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, fun h => hne (congrFun h ⟨e, mem_singleton_self e⟩)⟩

/-- At a budget of at most `k * t` bits, predicting `Z_J` from the broadcast
and `Z_A` fails on at most `3/2` times the joint error probability. -/
theorem IndexCode.sibling_removal_indep {b : ℕ} (C : IndexCode (circuitGraph M) t b)
    (hM : M.Reduced) (hb : b ≤ circuitK M * t)
    {J A : Finset (Fin m)} (hJ : M.Indep J) (hspan : M.rank (J ∪ A) = M.rank A) :
    ∃ g : Bits b → (↥A → Bits t) → (↥J → Bits t),
      ((univ.filter fun x : Tuples (m + incidenceCount M) t =>
        J.restrict (x ∘ main M) ≠ g (C.enc x) (A.restrict (x ∘ main M))).card : ℝ) /
        2 ^ (t * (m + incidenceCount M)) ≤ 3 / 2 * C.avgError := by
  choose g hg using fun u => sibling_removal_indep_card hM (C.storage_fiber u) hJ hspan
  let P (u : Bits b) (x : Tuples (m + incidenceCount M) t) :=
    J.restrict (x ∘ main M) ≠ g u (A.restrict (x ∘ main M))
  let E := univ.filter fun x => P (C.enc x) x
  have hs := sum_fiber_errors C.successSet C.enc P hg
  rw [sum_const, smul_eq_mul, card_univ, card_bits, ← pow_add] at hs
  have hpow : 2 ^ (b + t * circuitD M) ≤ 2 ^ (t * (m + incidenceCount M)) := by
    rw [← circuitK_add_circuitD M hM, Nat.mul_add, Nat.mul_comm t (circuitK M)]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hb _)
  have hu := (C.successSet ∪ E).card_le_univ
  rw [card_tuples] at hu
  have hc := card_union_add_card_inter C.successSet E
  rw [show C.successSet ∩ E = C.successSet.filter (fun x => P (C.enc x) x) by
    ext; simp [E]] at hc
  have herr : 2 * E.card + 3 * C.successSet.card ≤ 3 * 2 ^ (t * (m + incidenceCount M)) := by
    omega
  have hr : (2 : ℝ) * E.card + 3 * C.successSet.card ≤ 3 * 2 ^ (t * (m + incidenceCount M)) := by
    exact_mod_cast herr
  refine ⟨g, ?_⟩
  change (E.card : ℝ) / _ ≤ _
  rw [IndexCode.avgError]
  field_simp
  linarith only [hr]

/-- At exactly `k * t` broadcast bits, the complementary shifts of a maximum
storage set are disjoint, so the determining-list density is the exact optimum. -/
theorem optimalSuccess_circuitK (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    optimalSuccess (circuitGraph M) t (circuitK M * t) =
      (storageMax (circuitGraph M) t : ℝ) / 2 ^ (t * circuitD M) := by
  obtain ⟨S, hS, hs⟩ := exists_storageMax (circuitGraph M) t
  obtain ⟨B, _, hi, hr⟩ := M.exists_basis_subset univ
  have hB : M.IsBasis B := ⟨hi, hr⟩
  obtain ⟨o⟩ := exists_omission hM hB
  have hb : circuitK M * t + t * circuitD M = t * (m + incidenceCount M) := by
    rw [mul_comm (circuitK M), ← mul_add, circuitK_add_circuitD M hM]
  rw [hS.optimalSuccess_eq_of_projection _ (determiningList_determines hS o).eq_of_agrees
    hs (by rw [card_determiningList o hB, hb]), ← hb, pow_add, mul_div_mul_left _ _ (by positivity)]

theorem zeroError_circuitK_iff_storageMax (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    (∃ C : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, C.Success x) ↔
      storageMax (circuitGraph M) t = 2 ^ (t * circuitD M) := by
  rw [← optimalSuccess_eq_one_iff, optimalSuccess_circuitK M hM, div_eq_one_iff_eq (by positivity)]
  norm_cast

end FiniteRemoval

/-! ## Centering monotone rank losses -/

section LossCentering

/-- A bound on the size of an antichain of proper flats. -/
def FiniteMatroid.flatWidthBound (M : FiniteMatroid m) : ℕ :=
  m.choose (min (M.rank univ - 1) (m / 2))

theorem FiniteMatroid.flatWidthBound_pos (M : FiniteMatroid m) : 0 < M.flatWidthBound :=
  Nat.choose_pos ((min_le_right _ _).trans (Nat.div_le_self _ _))

private theorem choose_le_flatWidthBound (M : FiniteMatroid m) {k : ℕ} (hk : k < M.rank univ) :
    m.choose k ≤ M.flatWidthBound := by
  unfold FiniteMatroid.flatWidthBound
  rcases le_total (m / 2) (M.rank univ - 1) with h | h
  · rw [min_eq_right h]
    exact Nat.choose_le_middle _ _
  rw [min_eq_left h]
  have hk' : k ≤ M.rank univ - 1 := by omega
  clear hk
  induction hk' using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le h)).trans ih

variable {M : FiniteMatroid m} {F : Profile m}

/-- Replace each maximal zero set by a basis. These bases still form an
antichain, and lie below the full rank, so the LYM bound applies. -/
private theorem card_maximal_zero_le (hpos : 0 < F univ)
    (hspan : ∀ {A B}, A ⊆ B → M.rank A = M.rank B → F A = F B)
    (T : Finset (Finset (Fin m))) (hT : ∀ A ∈ T, Maximal (fun B => F B = 0) A) :
    T.card ≤ M.flatWidthBound := by
  choose I hsub hi hr using M.exists_basis_subset
  have heq {A B} (ha : A ∈ T) (hb : B ∈ T) (hab : I A ⊆ I B) : A = B := by
    have hcap := M.rank_mono (subset_inter (hsub A) (hab.trans (hsub B)))
    rw [hi A, hr A] at hcap
    have h : M.rank B = M.rank (A ∪ B) := by
      have := M.rank_submod A B
      have := M.rank_mono (subset_union_right : B ⊆ A ∪ B)
      omega
    have hu := (hspan subset_union_right h).symm.trans (hT B hb).1
    have hs : A ⊆ B := subset_union_left.trans ((hT B hb).2 hu subset_union_right)
    exact Subset.antisymm hs ((hT A ha).2 (hT B hb).1 hs)
  have hant : IsAntichain (· ⊆ ·) (T.image I : Set (Finset (Fin m))) := by
    intro X hx Y hy hne hxy
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hy
    exact hne (congrArg I (heq ha hb hxy))
  have hw : (0 : ℝ) < M.flatWidthBound := Nat.cast_pos.mpr M.flatWidthBound_pos
  have hs : ∑ _ ∈ T.image I, (M.flatWidthBound : ℝ)⁻¹ ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (lubell_yamamoto_meshalkin_inequality_sum_inv_choose hant)
    intro A ha
    refine (inv_le_inv₀ hw (Nat.cast_pos.mpr (Nat.choose_pos A.card_le_univ))).mpr
      (Nat.cast_le.mpr ?_)
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
    rw [Fintype.card_fin, hr]
    apply choose_le_flatWidthBound
    exact (M.rank_mono (subset_univ B)).lt_of_ne fun h =>
      hpos.ne' ((hspan (subset_univ B) h).symm.trans (hT B hb).1)
  have hinj : Set.InjOn I ↑T := fun _ ha _ hb h => heq ha hb h.subset
  rwa [sum_const, nsmul_eq_mul, mul_inv_le_iff₀ hw, one_mul, Nat.cast_le,
    card_image_of_injOn hinj] at hs

private def outsideBit (B : Finset (Fin m)) : Profile m :=
  fun A => if ¬ A ⊆ B then 1 else 0

private theorem outsideBit_mem (B : Finset (Fin m)) : outsideBit B ∈ entropyCone m := by
  let X (x : Fin 2) (i : Fin m) := if i ∈ B then 0 else x
  suffices outsideBit B = uniformProfile X by
    rw [this]
    exact subset_closure (uniformProfile_mem X)
  funext A
  rw [outsideBit, ← H_observe]
  by_cases ha : A ⊆ B
  · have hc : observe X A = fun _ _ => (0 : Fin 2) := by
      funext x i
      exact ite_eq_left (ha i.property)
    simp [ha, hc, H, mass]
  obtain ⟨i, hi, hn⟩ := not_subset.mp ha
  have hinj : Function.Injective (observe X A) := by
    intro x y h
    simpa only [X, ite_eq_right hn] using observe_eq.mp h i hi
  rw [ite_eq_left ha, H_injective hinj, Fintype.card_fin, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)]

/-- One bit outside each maximal zero set, padded to `L` with common bits.
A positive set sees all `L` bits. A zero set misses at least one. -/
private theorem center_loss_layer (hm : Monotone F) (hz : F ∅ = 0) (hpos : 0 < F univ)
    (hspan : ∀ {A B}, A ⊆ B → M.rank A = M.rank B → F A = F B) :
    ∃ g ∈ entropyCone m, ∀ A,
      |(2 * (M.flatWidthBound : ℝ) - 1) * (if 0 < F A then 1 else 0) - g A| ≤
        (M.flatWidthBound : ℝ) - 1 := by
  classical
  let T := univ.filter fun B => Maximal (fun C => F C = 0) B
  have hT (B) : B ∈ T ↔ Maximal (fun C => F C = 0) B := by simp [T]
  have hc : (T.card : ℝ) ≤ M.flatWidthBound :=
    Nat.cast_le.mpr (card_maximal_zero_le hpos hspan T fun B => (hT B).mp)
  have hb (s : Finset (Finset (Fin m))) : ∑ B ∈ s, outsideBit B ∈ entropyCone m := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact subset_closure (zero_mem_entropicProfiles m)
    | insert B s h ih => rw [sum_insert h]; exact add_mem_entropyCone (outsideBit_mem B) ih
  refine ⟨_, add_mem_entropyCone (sharedBit_mem_entropyCone m (sub_nonneg.mpr hc)) (hb T),
    fun A => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, outsideBit, sum_boole]
  by_cases ha : 0 < F A
  · have he : A ≠ ∅ := fun h => ha.ne' (h ▸ hz)
    have ht : (T.filter fun B => ¬ A ⊆ B) = T := filter_eq_self.mpr fun B hB h =>
      ha.not_ge ((hm h).trans_eq ((hT B).mp hB).1)
    have hw : (1 : ℝ) ≤ M.flatWidthBound := Nat.one_le_cast.mpr M.flatWidthBound_pos
    rw [ite_eq_left ha, ite_eq_right he, ht, abs_le]
    constructor <;> linarith only [hw]
  obtain ⟨B, hab, hB⟩ := Finite.exists_le_maximal (p := fun C => F C = 0)
    (le_antisymm (not_lt.mp ha) (hz.symm.trans_le (hm (empty_subset A))))
  have hl : (T.filter fun C => ¬ A ⊆ C).card < T.card :=
    card_lt_card ⟨filter_subset _ _, fun h => (mem_filter.mp (h ((hT B).mpr hB))).2 hab⟩
  have hl' : ((T.filter fun C => ¬ A ⊆ C).card : ℝ) + 1 ≤ T.card := by exact_mod_cast hl
  have hn := Nat.cast_nonneg (α := ℝ) (T.filter fun C => ¬ A ⊆ C).card
  rw [ite_eq_right ha, abs_le]
  split <;> constructor <;> linarith only [hc, hl', hn]

/-- Peel off the least positive loss and repeat on the strictly smaller support. -/
private theorem center_rank_loss (hm : Monotone F) (hz : F ∅ = 0)
    (hspan : ∀ {A B}, A ⊆ B → M.rank A = M.rank B → F A = F B) :
    ∃ g ∈ entropyCone m, ∀ A, |(2 * (M.flatWidthBound : ℝ) - 1) * F A - g A| ≤
      ((M.flatWidthBound : ℝ) - 1) * F univ := by
  generalize hs : (univ.filter fun A => 0 < F A) = s
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    have hp (A) : A ∈ s ↔ 0 < F A := by rw [← hs]; simp
    have hn (A) := hz.symm.trans_le (hm (empty_subset A))
    rcases s.eq_empty_or_nonempty with h | h
    · have he : F = 0 := by
        funext A
        exact le_antisymm (not_lt.mp fun ha => notMem_empty A (h ▸ (hp A).mpr ha)) (hn A)
      exact ⟨0, subset_closure (zero_mem_entropicProfiles m), by simp [he]⟩
    obtain ⟨B, hb, hmin⟩ := s.exists_min_image F h
    have hB := (hp B).mp hb
    have hu := hB.trans_le (hm (subset_univ B))
    let G : Profile m := fun A => max (F A - F B) 0
    have hlt : (univ.filter fun A => 0 < G A) ⊂ s := by
      refine ⟨fun A ha => (hp A).mpr ?_, fun h => ?_⟩
      · have hba : F B < F A := by simpa [G] using (mem_filter.mp ha).2
        exact hB.trans hba
      · simpa [G] using (mem_filter.mp (h hb)).2
    have hG : Monotone G := fun _ _ h => max_le_max (sub_le_sub (hm h) le_rfl) le_rfl
    obtain ⟨g, hg, eg⟩ := ih _ hlt hG (by simp [G, hz, hB.le])
      (fun h hr => by simp only [G, hspan h hr]) rfl
    obtain ⟨b, hbit, eb⟩ := center_loss_layer hm hz hu hspan
    have hsplit (A) : F A = G A + F B * (if 0 < F A then 1 else 0) := by
      by_cases ha : 0 < F A
      · rw [ite_eq_left ha, mul_one, show G A = F A - F B from
          max_eq_left (sub_nonneg.mpr (hmin A ((hp A).mpr ha))), sub_add_cancel]
      · have ha0 := le_antisymm (not_lt.mp ha) (hn A)
        simp [G, ha0, hB.le]
    have htop := hsplit univ
    rw [ite_eq_left hu, mul_one] at htop
    refine ⟨_, add_mem_entropyCone hg (smul_mem_entropyCone_of_nonneg hbit hB.le), fun A => ?_⟩
    rw [hsplit A, htop, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_le]
    obtain ⟨hg₁, hg₂⟩ := abs_le.mp (eg A)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (eb A)
    constructor <;> linarith only [hg₁, hg₂, mul_le_mul_of_nonneg_left hb₁ hB.le,
      mul_le_mul_of_nonneg_left hb₂ hB.le]

/-- A monotone rank loss can be centered more tightly than by adding a
single common bit. This bound also covers rank zero and one (`L = 1`). -/
theorem FiniteMatroid.entropyDistance_le_of_monotone_loss (M : FiniteMatroid m)
    {f : Profile m} (hf : f ∈ entropyCone m) (hm : Monotone f)
    (hl : Monotone (M.rankProfile - f)) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * ((M.rank univ : ℝ) - f univ) := by
  have hz : (M.rankProfile - f) ∅ = 0 := by simp [rankProfile, entropyCone_empty hf]
  have hspan {A B} (h : A ⊆ B) (hr : M.rank A = M.rank B) :
      (M.rankProfile - f) A = (M.rankProfile - f) B := by
    refine le_antisymm (hl h) ?_
    simp only [Pi.sub_apply, rankProfile, hr]
    exact sub_le_sub_left (hm h) _
  obtain ⟨g, hg, he⟩ := center_rank_loss hl hz hspan
  have hw : (1 : ℝ) ≤ M.flatWidthBound := Nat.one_le_cast.mpr M.flatWidthBound_pos
  have hp : 0 < 2 * (M.flatWidthBound : ℝ) - 1 := by linarith
  rw [mul_comm, ← le_div_iff₀ hp, M.entropyDistance_le_iff]
  refine ⟨_, add_mem_entropyCone hf (smul_mem_entropyCone_of_nonneg hg (inv_nonneg.mpr hp.le)),
    fun A => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, ← sub_sub,
    le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne',
    mul_comm]
  exact he A

end LossCentering

/-! ## Exact sibling removal on a subfamily -/

section ExactRemoval

/-- Each row sees at most `K` tokens, including its own. Keep all rows owning
one token, delete the rows seeing it, and recurse. Double counting chooses a
token for which the deletion costs at most `K` per retained row. -/
private theorem thin_tokens {X Y : Type} [DecidableEq Y] (S : Finset X)
    (token : X → Y) (seen : X → Finset Y) {K : ℕ}
    (hself : ∀ x ∈ S, token x ∈ seen x) (hK : ∀ x ∈ S, (seen x).card ≤ K) :
    ∃ T ⊆ S, S.card ≤ K * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, token x ∈ seen y → token y ∈ seen x → token x = token y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    let hit (b : Y) := S.filter fun x => b ∈ seen x
    let own (b : Y) := S.filter fun x => token x = b
    have havg : ∑ b ∈ S.image token, (hit b).card ≤ ∑ b ∈ S.image token, K * (own b).card := by
      calc
        _ = ∑ x ∈ S, ((S.image token).filter fun b => b ∈ seen x).card := by
          simp only [hit, card_filter]
          rw [sum_comm]
        _ ≤ ∑ _ ∈ S, K := sum_le_sum fun x hx =>
          (card_le_card fun _ hb => (mem_filter.mp hb).2).trans (hK x hx)
        _ = _ := by
          have hf : S.card = ∑ b ∈ S.image token, (own b).card :=
            card_eq_sum_card_fiberwise (f := token) (fun _ hx => mem_image_of_mem token hx)
          rw [← mul_sum, ← hf, sum_const, smul_eq_mul, mul_comm]
    obtain ⟨b, hb, hcost⟩ := exists_le_of_sum_le (hne.image token) havg
    have hsub : own b ⊆ hit b := by
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, he ▸ hself x hx⟩
    have hlt : S \ hit b ⊂ S := by
      obtain ⟨x, hx, he⟩ := mem_image.mp hb
      exact ⟨sdiff_subset, fun h =>
        (mem_sdiff.mp (h hx)).2 (hsub (mem_filter.mpr ⟨hx, he⟩))⟩
    obtain ⟨T, hT, hsize, hsep⟩ := ih _ hlt
      (fun x hx => hself x (hlt.1 hx)) (fun x hx => hK x (hlt.1 hx))
    refine ⟨T ∪ own b, union_subset (hT.trans hlt.1) (filter_subset _ _), ?_, ?_⟩
    · rw [card_union_of_disjoint (sdiff_disjoint.mono hT hsub), mul_add,
        ← card_sdiff_add_card_eq_card (show hit b ⊆ S from filter_subset _ _)]
      exact add_le_add hsize hcost
    · have miss (x : X) (hx : x ∈ T) : b ∉ seen x := fun h =>
        (mem_sdiff.mp (hT hx)).2 (mem_filter.mpr ⟨hlt.1 (hT hx), h⟩)
      intro x hx y hy hxy hyx
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hsep x hx y hy hxy hyx
      · exact (miss x hx ((mem_filter.mp hy).2 ▸ hyx)).elim
      · exact (miss y hy ((mem_filter.mp hx).2 ▸ hxy)).elim
      · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- After thinning, the side information outside `U` of any receiver in `U`
determines the whole bundle. The token of a row is its word on `U`. -/
theorem StorageSet.thin_bundle {I : IndexInstance v} {S : Finset (Tuples v t)}
    (hS : StorageSet I S) {U : Finset (Fin v)} (hU : U.Nonempty) :
    ∃ T ⊆ S, S.card ≤ U.card * 2 ^ (t * (U.card - 1)) * T.card ∧
      ∀ i ∈ U, Determines T (I.side i \ U) U := by
  classical
  let word (x : Tuples v t) := U.restrict x
  let row (i : Fin v) (x : Tuples v t) := S.filter fun y => Agrees x y (I.side i \ U)
  let seen (x : Tuples v t) := U.biUnion fun i => (row i x).image word
  have hmem {x y} (hy : y ∈ S) {i} (hi : i ∈ U) (hxy : Agrees x y (I.side i \ U)) :
      word y ∈ seen x :=
    mem_biUnion.mpr ⟨i, hi, mem_image_of_mem word (mem_filter.mpr ⟨hy, hxy⟩)⟩
  have hrow (x : Tuples v t) (i : Fin v) (hi : i ∈ U) :
      ((row i x).image word).card ≤ 2 ^ (t * (U.card - 1)) := by
    let drop (w : U → Bits t) (j : ↥(U.erase i)) := w ⟨j, (mem_erase.mp j.property).2⟩
    have hinj : Set.InjOn drop ↑((row i x).image word) := by
      intro a ha b hb hab
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      obtain ⟨hz, hxz⟩ := mem_filter.mp hz
      have hrest (j : Fin v) (hj : j ∈ U) (hne : j ≠ i) : y j = z j :=
        congrFun hab ⟨j, mem_erase.mpr ⟨hne, hj⟩⟩
      funext j
      change y j.val = z j.val
      by_cases hj : j.val = i
      · rw [hj]
        apply hS _ hy _ hz i
        intro k hk
        by_cases h : k ∈ U
        · exact hrest k h fun he => I.no_self i (he ▸ hk)
        · have hside := mem_sdiff.mpr ⟨hk, h⟩
          exact (hxy _ hside).symm.trans (hxz _ hside)
      · exact hrest _ j.property hj
    have hc := (card_image_of_injOn hinj).symm.trans_le
      (((row i x).image word).image drop).card_le_univ
    rwa [Fintype.card_fun, card_bits, Fintype.card_coe, card_erase_of_mem hi, ← pow_mul] at hc
  obtain ⟨i, hi⟩ := hU
  have hself (x) (hx : x ∈ S) : word x ∈ seen x := hmem hx hi (fun _ _ => rfl)
  have hK (x) (_ : x ∈ S) : (seen x).card ≤ U.card * 2 ^ (t * (U.card - 1)) :=
    card_biUnion_le.trans ((sum_le_sum (hrow x)).trans_eq (by rw [sum_const, smul_eq_mul]))
  obtain ⟨T, hT, hc, hsep⟩ := thin_tokens S word seen hself hK
  refine ⟨T, hT, hc, fun j hj x hx y hy hxy => ?_⟩
  have he := hsep x hx y hy (hmem (hT hx) hj (fun k hk => (hxy k hk).symm)) (hmem (hT hy) hj hxy)
  exact fun k hk => congrFun he ⟨k, hk⟩

variable {M : FiniteMatroid m} {S : Finset (Tuples (m + incidenceCount M) t)}
  {Z : Finset (Tuples m t)}

/-- The main-only (groupcast) dependencies, one for every circuit incidence. -/
def CircuitStorageSet (M : FiniteMatroid m) (Z : Finset (Tuples m t)) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ p : Incidence M,
    Agrees x y (p.val.2.erase p.val.1) → x p.val.1 = y p.val.1

/-- Exact simultaneous sibling removal on a subfamily. Besides `a - m` free
shares, the size loss is at most a factor `∏ e, d e` independent of `t`. -/
theorem StorageSet.exists_circuit_mains (hS : StorageSet (circuitGraph M) S) (hM : M.Reduced) :
    ∃ Z ⊆ S.image (fun x e => x (main M e)), CircuitStorageSet M Z ∧
      S.card ≤ (∏ e, (bundle M e).card) * 2 ^ (t * (incidenceCount M - m)) * Z.card := by
  let cost (e : Fin m) := (bundle M e).card * 2 ^ (t * ((bundle M e).card - 1))
  have thin (J : Finset (Fin m)) :
      ∃ T ⊆ S, S.card ≤ (∏ e ∈ J, cost e) * T.card ∧
        ∀ p : Incidence M, p.val.1 ∈ J →
          Determines T (mains M (p.val.2.erase p.val.1)) (bundle M p.val.1) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨S, by simp⟩
    | @insert e J he ih =>
      obtain ⟨T, hT, hc, hrec⟩ := ih
      have ht : StorageSet (circuitGraph M) T := fun x hx y hy => hS x (hT hx) y (hT hy)
      obtain ⟨U, hU, hu, hd⟩ := ht.thin_bundle (bundle_nonempty M hM e)
      refine ⟨U, hU.trans hT, hc.trans ?_, ?_⟩
      · rw [prod_insert he, mul_comm (cost e), mul_assoc]
        exact Nat.mul_le_mul_left _ hu
      · intro p hp x hx y hy hxy
        rcases mem_insert.mp hp with hpe | hp
        · subst e
          apply hd (share M p) ((mem_bundle M).mpr rfl) x hx y hy
          intro i hi
          obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
          rw [side_share] at hi
          exact hxy i ((mem_union.mp hi).resolve_left fun h => hn (mem_erase.mp h).2)
        · exact hrec p hp x (hU hx) y (hU hy) hxy
  obtain ⟨T, hT, hc, hd⟩ := thin univ
  let z : Tuples (m + incidenceCount M) t → Tuples m t := fun x e => x (main M e)
  have hinj : Set.InjOn z ↑T := by
    intro x hx y hy hxy
    funext i
    rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · exact congrFun hxy e
    · exact hd p (mem_univ _) x hx y hy (agrees_mains.mpr fun e _ => congrFun hxy e)
        _ ((mem_bundle M).mpr rfl)
  refine ⟨T.image z, image_subset_image hT, ?_, ?_⟩
  · intro x hx y hy p hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    apply hS u (hT hu) w (hT hw) (main M p.val.1)
    rw [side_main]
    exact hd p (mem_univ _) u hu w hw (agrees_mains.mpr hxy)
  · rw [card_image_of_injOn hinj]
    simpa only [cost, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finset.mul_sum,
      sum_card_bundle_sub_one M hM] using hc

theorem CircuitStorageSet.basis_determines (hZ : CircuitStorageSet M Z)
    {I W : Finset (Fin m)} (hi : M.Indep I) (hIW : I ⊆ W) (hr : I.card = M.rank W) :
    Determines Z I W := by
  intro x hx y hy hxy e he
  by_cases hei : e ∈ I
  · exact hxy e hei
  obtain ⟨C, hC, heC, hsub⟩ := circuit_over_basis M hi hIW hr he hei
  exact hZ x hx y hy ⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩ (hxy.mono hsub)

/-- With at most one missing row, no thinning is needed for any incidence. -/
theorem StorageSet.circuit_mains_of_le_one_missing (hS : StorageSet (circuitGraph M) S)
    (hM : M.Reduced) (hsize : 2 ^ (t * circuitD M) ≤ S.card + 1) :
    CircuitStorageSet M (S.image fun x => x ∘ main M) := by
  intro z hz w hw p hzw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
  obtain ⟨hC, he⟩ := (mem_incidences M).mp p.property
  obtain ⟨g, hg⟩ := sibling_removal_card hM hS hC he
  have hd (u) (hu : u ∈ S) :
      u (main M p.val.1) = g ((p.val.2.erase p.val.1).restrict (u ∘ main M)) := by
    by_contra hn
    have : 0 < (S.filter fun v => v (main M p.val.1) ≠
        g ((p.val.2.erase p.val.1).restrict (v ∘ main M))).card :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hn⟩⟩
    omega
  exact (hd x hx).trans ((congrArg g (funext fun i => hzw i i.property)).trans (hd y hy).symm)

/-- A full determining list realizes every basis word. Exact circuit recovery
then makes the corresponding tuple of mains unique, not the tuple of shares. -/
theorem StorageSet.main_basis_bijective (hS : StorageSet (circuitGraph M) S)
    (hM : M.Reduced) (hfull : S.card = 2 ^ (t * circuitD M)) {B : Finset (Fin m)}
    (hB : M.IsBasis B) :
    Function.Bijective (fun z : ↥(S.image fun x => x ∘ main M) => B.restrict z.val) := by
  obtain ⟨o⟩ := exists_omission hM hB
  have hread : Function.Bijective (fun x : S => (determiningList o).restrict x.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(determiningList_determines hS o).restrict_injective, ?_⟩
    rw [Fintype.card_coe, Fintype.card_fun, card_bits, Fintype.card_coe,
      card_determiningList o hB, ← pow_mul, hfull]
  have hZ := hS.circuit_mains_of_le_one_missing hM (by omega)
  refine ⟨(hZ.basis_determines hB.1 (subset_univ B) hB.2).restrict_injective, ?_⟩
  let f (i : B) : ↥(determiningList o) :=
    ⟨main M i, mem_union_left _ ((mem_mains M).mpr i.property)⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (main_injective M (congrArg Subtype.val h))
  intro w
  obtain ⟨x, hx⟩ := hread.2 (Function.extend f w (fun _ => 0))
  exact ⟨⟨x.val ∘ main M, mem_image_of_mem _ x.property⟩, funext fun i =>
    (congrFun hx (f i)).trans (hf.extend_apply w _ i)⟩

section SimultaneousRemoval

open scoped Classical

private def sparseSiblings (M : FiniteMatroid m) (S : Finset (Tuples (m + incidenceCount M) t))
    (x : Tuples (m + incidenceCount M) t) (p : Incidence M) : Prop :=
  2 * ((S.filter fun y => y ∘ main M = x ∘ main M).image (siblings M p).restrict).card ≤
    2 ^ (t * (siblings M p).card)

/-- Two main tuples with more than half the sibling words in their respective
fibers have a common sibling word. This works for every incidence at once. -/
private theorem dense_mains_circuit (hS : StorageSet (circuitGraph M) S) :
    CircuitStorageSet M ((S.filter fun x => ¬ ∃ p, sparseSiblings M S x p).image
      fun x => x ∘ main M) := by
  intro z hz w hw p hzw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
  let U := siblings M p
  let F (x : Tuples (m + incidenceCount M) t) :=
    (S.filter fun y => y ∘ main M = x ∘ main M).image U.restrict
  have hx' : 2 ^ (t * U.card) < 2 * (F x).card :=
    lt_of_not_ge fun h => (mem_filter.mp hx).2 ⟨p, h⟩
  have hy' : 2 ^ (t * U.card) < 2 * (F y).card :=
    lt_of_not_ge fun h => (mem_filter.mp hy).2 ⟨p, h⟩
  have hd : ¬ Disjoint (F x) (F y) := by
    intro h
    have hc := (F x ∪ F y).card_le_univ
    rw [card_union_of_disjoint h, Fintype.card_fun, card_bits, Fintype.card_coe, ← pow_mul] at hc
    omega
  obtain ⟨u, hu, hv⟩ := not_disjoint_iff.mp hd
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  obtain ⟨b, hb, he⟩ := mem_image.mp hv
  obtain ⟨ha, hax⟩ := mem_filter.mp ha
  obtain ⟨hb, hby⟩ := mem_filter.mp hb
  rw [← hax, ← hby] at hzw ⊢
  exact (recover_incidence hS p ha hb (fun i hi => congrFun he.symm ⟨i, hi⟩)
    (agrees_mains.mpr hzw)).2

/-- Fix the part of a determining list outside all basis sibling lists.
The mains are now fixed. A sparse bundle anywhere in the basis forces
at least half the remaining words to be absent in this fiber. -/
private theorem card_add_sparse_le (hS : StorageSet (circuitGraph M) S)
    {B : Finset (Fin m)} (hB : M.IsBasis B) (o : Omission M B)
    {T : Finset (Tuples (m + incidenceCount M) t)} (hT : T ⊆ S)
    (hbad : ∀ x ∈ T, ∃ p : Incidence M, p.val.1 ∈ B ∧ sparseSiblings M S x p) :
    S.card + T.card ≤ 2 ^ (t * circuitD M) := by
  let U := o.siblingList B
  let V := determiningList o \ U
  let r (x : Tuples (m + incidenceCount M) t) := V.restrict x
  have hout := outside_siblingList_determines hS o (Subset.refl B) univ
  have hf (a) : (S.filter fun x => r x = a).card + (T.filter fun x => r x = a).card ≤
      2 ^ (t * U.card) := by
    let R := S.filter fun x => r x = a
    have hRS : R ⊆ S := filter_subset _ _
    have hv {x y} (hx : x ∈ R) (hy : y ∈ R) : Agrees x y V :=
      fun i hi => congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) ⟨i, hi⟩
    have hz {x y} (hx : x ∈ R) (hy : y ∈ R) : x ∘ main M = y ∘ main M :=
      funext fun i => agrees_mains.mp (hout x (hRS hx) y (hRS hy) (hv hx hy)) i (mem_univ _)
    have hdet : Determines R U univ := by
      intro x hx y hy hxy
      apply determiningList_determines hS o x (hRS hx) y (hRS hy)
      have hall := agrees_union.mpr ⟨hv hx hy, hxy⟩
      rwa [sdiff_union_of_subset (o.siblingList_subset B)] at hall
    rcases (T.filter fun x => r x = a).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, card_empty, add_zero]
      exact hdet.card_le_pow
    have hsub : T.filter (fun x => r x = a) ⊆ R := filter_subset_filter _ hT
    obtain ⟨p, hp, hl⟩ := hbad x (mem_filter.mp hx).1
    -- The sparse incidence may differ from the one omitted in this list.
    let Q := siblings M (o.pick p.val.1)
    have hQ : Q ⊆ U := fun _ hi => mem_biUnion.mpr ⟨_, hp, hi⟩
    have hQb : Q ⊆ bundle M p.val.1 := by
      simpa only [o.first] using (show Q ⊆ bundle M (o.pick p.val.1).val.1 from erase_subset _ _)
    have hcard (q : Incidence M) : (siblings M q).card = (bundle M q.val.1).card - 1 :=
      card_erase_of_mem ((mem_bundle M).mpr rfl)
    have hqc : Q.card = (siblings M p).card := by rw [hcard, hcard, o.first]
    let W := (S.filter fun y => y ∘ main M = x ∘ main M).image (siblings M p).restrict
    have hR : R.card ≤ 2 ^ (t * (U \ Q).card) * W.card := by
      refine card_le_mul_card_image_of_maps_to (f := (siblings M p).restrict)
        (fun y hy => mem_image_of_mem _ (mem_filter.mpr ⟨hRS hy, hz hy (hsub hx)⟩)) _ ?_
      intro w _
      apply Determines.card_le_pow
      intro y hy z hz' hrest
      obtain ⟨hy, hyw⟩ := mem_filter.mp hy
      obtain ⟨hz', hzw⟩ := mem_filter.mp hz'
      have hu : Agrees y z (siblings M p) := fun i hi => congrFun (hyw.trans hzw.symm) ⟨i, hi⟩
      apply hdet y hy z hz'
      intro i hi
      by_cases hiQ : i ∈ Q
      · by_cases he : i = share M p
        · subst i
          exact (recover_incidence hS p (hRS hy) (hRS hz') hu
            (agrees_mains.mpr fun j _ => congrFun (hz hy hz') j)).1
        · exact hu i (mem_erase.mpr ⟨he, hQb hiQ⟩)
      · exact hrest i (mem_sdiff.mpr ⟨hi, hiQ⟩)
    refine le_trans (Nat.add_le_add_left (card_le_card hsub) R.card) ?_
    rw [← two_mul]
    refine (Nat.mul_le_mul_left 2 hR).trans ?_
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left _ hl).trans_eq ?_
    rw [← pow_add, ← Nat.mul_add, ← hqc, card_sdiff_add_card_eq_card hQ]
  have hs := sum_le_sum (s := univ) fun a _ => hf a
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter,
    sum_const, smul_eq_mul, card_univ, Fintype.card_fun, card_bits, Fintype.card_coe,
    ← pow_mul, ← pow_add, ← Nat.mul_add, card_sdiff_add_card_eq_card (o.siblingList_subset B),
    card_determiningList o hB] at hs
  simpa using hs

/-- Simultaneous sibling removal on the original block. If the matroid has
density at most `ρ`, deleting at most `ρ` rows per missing determining-list
word leaves a family with all main-only circuit recoveries exact. -/
theorem StorageSet.sibling_removal_of_density (hS : StorageSet (circuitGraph M) S)
    (hM : M.Reduced) {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A, (A.card : ℝ) ≤ ρ * M.rank A) :
    ∃ T ⊆ S, CircuitStorageSet M (T.image fun x => x ∘ main M) ∧
      (S.card : ℝ) - T.card ≤ ρ * ((2 : ℝ) ^ (t * circuitD M) - S.card) := by
  let P x := ∃ p, sparseSiblings M S x p
  let R := S.filter P
  let f (x) : Fin m := if h : P x then h.choose.val.1 else ⟨0, hM.pos⟩
  let w (e : Fin m) := ((R.filter fun x => f x = e).card : ℝ)
  have hsum (B : Finset (Fin m)) : ∑ e ∈ B, w e = ((R.filter fun x => f x ∈ B).card : ℝ) := by
    simp only [w, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  obtain ⟨B, _, hi, hr, hw⟩ := exists_heavy_basis M univ hρ (fun A _ => hd A) w
    (fun _ _ => Nat.cast_nonneg _)
  have hB : M.IsBasis B := ⟨hi, hr⟩
  obtain ⟨o⟩ := exists_omission hM hB
  have hbad (x) (hx : x ∈ R.filter fun y => f y ∈ B) :
      ∃ p : Incidence M, p.val.1 ∈ B ∧ sparseSiblings M S x p := by
    obtain ⟨hx, hf⟩ := mem_filter.mp hx
    have hp : P x := (mem_filter.mp hx).2
    exact ⟨hp.choose, by simpa only [f, dite_eq_left hp] using hf, hp.choose_spec⟩
  have hb := card_add_sparse_le hS hB o ((filter_subset _ R).trans (filter_subset P S)) hbad
  have hc : (S.card : ℝ) + (R.filter fun x => f x ∈ B).card ≤ 2 ^ (t * circuitD M) := by
    exact_mod_cast hb
  refine ⟨_, filter_subset _ S, dense_mains_circuit hS, ?_⟩
  rw [hsum, hsum, show R.filter (fun x => f x ∈ univ) = R by simp] at hw
  have he : (R.card : ℝ) + (S.filter fun x => ¬ P x).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) P
  linarith only [he, hw, mul_le_mul_of_nonneg_left hc (zero_le_one.trans hρ)]

/-- Once the mains are fixed, only the `a - m` retained shares are needed. -/
theorem StorageSet.card_le_main_image (hS : StorageSet (circuitGraph M) S) (hM : M.Reduced) :
    S.card ≤ 2 ^ (t * (incidenceCount M - m)) * (S.image fun x => x ∘ main M).card := by
  obtain ⟨B, _, hi, hr⟩ := M.exists_basis_subset univ
  have hB : M.IsBasis B := ⟨hi, hr⟩
  obtain ⟨o⟩ := exists_omission hM hB
  have hb : mains M B ⊆ determiningList o := subset_union_left
  have hc : (determiningList o \ mains M B).card = incidenceCount M - m := by
    rw [card_sdiff_of_subset hb, card_determiningList o hB, card_mains, hr, circuitD,
      Nat.add_sub_cancel]
  refine card_le_mul_card_image _ _ fun z _ => ?_
  rw [← hc]
  apply Determines.card_le_pow
  intro x hx y hy hxy
  obtain ⟨hx, hxz⟩ := mem_filter.mp hx
  obtain ⟨hy, hyz⟩ := mem_filter.mp hy
  have hz : Agrees x y (mains M B) := agrees_mains.mpr fun i _ => congrFun (hxz.trans hyz.symm) i
  apply determiningList_determines hS o x hx y hy
  rw [← sdiff_union_of_subset hb]
  exact agrees_union.mpr ⟨hxy, hz⟩

/-- The fraction of missing main basis words is bounded by `1 + ρ` times
the optimal joint error at exactly `k * t` broadcast bits. -/
theorem exists_circuit_mains_of_optimalSuccess (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A, (A.card : ℝ) ≤ ρ * M.rank A) :
    ∃ Z : Finset (Tuples m t), CircuitStorageSet M Z ∧
      1 - (Z.card : ℝ) / 2 ^ (t * M.rank univ) ≤
        (1 + ρ) * (1 - optimalSuccess (circuitGraph M) t (circuitK M * t)) := by
  obtain ⟨S, hS, hs⟩ := exists_storageMax (circuitGraph M) t
  obtain ⟨T, hT, hZ, hl⟩ := hS.sibling_removal_of_density hM hρ hd
  have ht : StorageSet (circuitGraph M) T := fun x hx y hy => hS x (hT hx) y (hT hy)
  have hc : (T.card : ℝ) ≤ 2 ^ (t * (incidenceCount M - m)) *
      (T.image fun x => x ∘ main M).card := by exact_mod_cast ht.card_le_main_image hM
  refine ⟨_, hZ, ?_⟩
  rw [optimalSuccess_circuitK M hM, ← hs]
  rw [circuitD, Nat.mul_add, pow_add] at hl ⊢
  field_simp
  linarith only [hl, hc]

end SimultaneousRemoval

/-- At a fixed width, a fraction smaller than one missing main basis word
forces a full circuit family. The error threshold here uses only `m,r,t`. -/
theorem IndexCode.exists_circuit_mains_of_small_error
    (C : IndexCode (circuitGraph M) t (circuitK M * t)) (hM : M.Reduced)
    (he : ((m : ℝ) - M.rank univ + 2) * C.avgError < 1 / 2 ^ (t * M.rank univ)) :
    ∃ Z : Finset (Tuples m t), CircuitStorageSet M Z ∧ Z.card = 2 ^ (t * M.rank univ) := by
  have hn : 0 ≤ (m : ℝ) - M.rank univ :=
    sub_nonneg.mpr (Nat.cast_le.mpr (rank_lt_groundSize M hM).le)
  have hd (A : Finset (Fin m)) : (A.card : ℝ) ≤ ((m : ℝ) - M.rank univ + 1) * M.rank A := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    have hr := M.rank_mono (singleton_subset_iff.mpr he)
    rw [indep_singleton_of_reduced hM e, card_singleton] at hr
    have h : (1 : ℝ) ≤ M.rank A := by exact_mod_cast hr
    linarith only [nullity_le_ground_nullity M A, mul_le_mul_of_nonneg_left h hn]
  obtain ⟨Z, hZ, hz⟩ := exists_circuit_mains_of_optimalSuccess M hM t (by linarith) hd
  have hs := (optimalSuccess_spec _ _ _).2 (Set.mem_range_self C)
  have hlt : 1 - (Z.card : ℝ) / 2 ^ (t * M.rank univ) < 1 / 2 ^ (t * M.rank univ) := by
    refine hz.trans_lt ((mul_le_mul_of_nonneg_left
      (show 1 - optimalSuccess _ _ _ ≤ C.avgError by linarith only [hs])
      (by linarith only [hn])).trans_lt ?_)
    linarith only [he]
  field_simp at hlt
  have hu : 2 ^ (t * M.rank univ) < Z.card + 1 := by exact_mod_cast (by
    linarith only [hlt] : (2 : ℝ) ^ (t * M.rank univ) < Z.card + 1)
  obtain ⟨B, hb, hi, hr⟩ := M.exists_basis_subset univ
  have hc := (hZ.basis_determines hi hb hr).card_le_pow
  rw [hr] at hc
  exact ⟨Z, hZ, le_antisymm hc (Nat.le_of_lt_succ hu)⟩

theorem IndexCode.exists_circuit_mains_of_zeroError
    (C : IndexCode (circuitGraph M) t (circuitK M * t)) (hM : M.Reduced)
    (hC : ∀ x, C.Success x) :
    ∃ Z : Finset (Tuples m t), CircuitStorageSet M Z ∧ Z.card = 2 ^ (t * M.rank univ) :=
  C.exists_circuit_mains_of_small_error hM (by rw [C.avgError_eq_zero hC, mul_zero]; positivity)

/-- Extend nested restrictions by nested bases. Every new basis symbol
contributes at most one block; closing the basis contributes nothing. -/
theorem CircuitStorageSet.rankLoss_mono (hZ : CircuitStorageSet M Z) (hne : Z.Nonempty)
    (ht : 0 < t) : Monotone (M.rankProfile - storageEntropy Z) := by
  intro A B hab
  obtain ⟨I, hIA, hi, hrA⟩ := M.exists_basis_subset A
  obtain ⟨J, hIJ, hJB, hj, hrB⟩ := M.exists_basis_between hi (hIA.trans hab)
  have h := storageEntropy_deficit_mono hne ht hIJ
  rw [hrA, hrB] at h
  exact (sub_le_sub_left (storageEntropy_mono Z hIA) _).trans (h.trans
    (sub_le_sub_left (storageEntropy_le_of_determines (hZ.basis_determines hj hJB hrB)) _))

theorem CircuitStorageSet.rank_bounds (hZ : CircuitStorageSet M Z) (hne : Z.Nonempty)
    (ht : 0 < t) (W : Finset (Fin m)) :
    (M.rank W : ℝ) - ((M.rank univ : ℝ) - Real.logb 2 Z.card / t) ≤ storageEntropy Z W ∧
      storageEntropy Z W ≤ (M.rank W : ℝ) := by
  have hm := hZ.rankLoss_mono hne ht
  have hl := hm (subset_univ W)
  have hu := hm (empty_subset W)
  simp only [Pi.sub_apply, FiniteMatroid.rankProfile, FiniteMatroid.rank_empty, Nat.cast_zero,
    storageEntropy_empty hne, sub_zero, storageEntropy_univ hne] at hl hu
  exact ⟨sub_le_comm.mp hl, sub_nonneg.mp hu⟩

theorem CircuitStorageSet.flatWidth_mul_entropyDistance_le (hZ : CircuitStorageSet M Z)
    (hne : Z.Nonempty) (ht : 0 < t) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * ((M.rank univ : ℝ) - Real.logb 2 Z.card / t) := by
  have : Nonempty ↥Z := hne.to_subtype
  have h := M.entropyDistance_le_of_monotone_loss
    (show storageEntropy Z ∈ entropyCone m from normalized_uniform_mem (fun x : Z => x.val) ht)
    (fun _ _ ha => storageEntropy_mono Z ha) (hZ.rankLoss_mono hne ht)
  rwa [storageEntropy_univ hne] at h

theorem CircuitStorageSet.two_mul_entropyDistance_le (hZ : CircuitStorageSet M Z)
    (hne : Z.Nonempty) (ht : 0 < t) :
    2 * M.entropyDistance ≤ (M.rank univ : ℝ) - Real.logb 2 Z.card / t := by
  have : Nonempty ↥Z := hne.to_subtype
  exact M.two_mul_entropyDistance_le_of_one_sided
    (normalized_uniform_mem (fun x : Z => x.val) ht) (hZ.rank_bounds hne ht)

private theorem rate_le_of_thinning {s k a z : ℕ} (ht : 0 < t) (hs : 0 < s)
    (hc : s ≤ k * 2 ^ (t * a) * z) :
    Real.logb 2 s / t - Real.logb 2 k / t ≤ (a : ℝ) + Real.logb 2 z / t := by
  have hk := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (hs.trans_le hc))
  have hz := Nat.pos_of_mul_pos_left (hs.trans_le hc)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Nat.cast_mul, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [← sub_div, div_le_iff₀ ht', add_mul, div_mul_cancel₀ _ ht'.ne']
  linarith only [hl]

open Filter Topology

/-- The fixed token cost disappears as the blocklength grows. The finite
width correction survives because it depends on the matroid alone. -/
theorem flatWidth_mul_entropyDistance_le_deficit (M : FiniteMatroid m) (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) *
        ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M)) := by
  let K := ∏ e, (bundle M e).card
  have hlim := (tendsto_storageRate (circuitGraph M)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 K))
  rw [sub_zero] at hlim
  have hw : (1 : ℝ) ≤ M.flatWidthBound := Nat.one_le_cast.mpr M.flatWidthBound_pos
  apply ge_of_tendsto (((tendsto_const_nhds (x := (circuitD M : ℝ))).sub hlim).const_mul
    ((M.flatWidthBound : ℝ) - 1))
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨S, hS, hs⟩ := exists_storageMax (circuitGraph M) t
  obtain ⟨Z, _, hZ, hc⟩ := hS.exists_circuit_mains hM
  change S.card ≤ K * 2 ^ (t * (incidenceCount M - m)) * Z.card at hc
  have hpos : 0 < S.card := hs.symm ▸ storageMax_pos (circuitGraph M) t
  have hz : 0 < Z.card := Nat.pos_of_mul_pos_left (hpos.trans_le hc)
  refine (hZ.flatWidth_mul_entropyDistance_le (card_pos.mp hz) ht).trans
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hw))
  change _ ≤ (circuitD M : ℝ) - (Real.logb 2 (storageMax (circuitGraph M) t) / t -
    Real.logb 2 K / t)
  rw [← hs, circuitD, Nat.cast_add]
  linarith only [rate_le_of_thinning ht hpos hc]

theorem flatWidth_mul_entropyDistance_le_storageDeficit (hM : M.Reduced)
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * storageDeficit M S :=
  (flatWidth_mul_entropyDistance_le_deficit M hM).trans
    (mul_le_mul_of_nonneg_left (deficit_le_storageDeficit hS hne ht)
      (sub_nonneg.mpr (Nat.one_le_cast.mpr M.flatWidthBound_pos)))

theorem broadcastRate_flatWidth_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * (BroadcastRate (circuitGraph M) - circuitK M) := by
  rw [(broadcastRate_lower_sandwich M hM).2]
  exact flatWidth_mul_entropyDistance_le_deficit M hM

theorem zeroErrorBroadcastRate_flatWidth_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * (ZeroErrorBroadcastRate (circuitGraph M) - circuitK M) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_flatWidth_lower_bound M hM

theorem two_mul_entropyDistance_lt_deficit (M : FiniteMatroid m) (hM : M.Reduced)
    (hlt : AsymptoticStorageRate (circuitGraph M) < (circuitD M : ℝ)) :
    2 * M.entropyDistance < (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) := by
  have hw : (1 : ℝ) ≤ M.flatWidthBound := Nat.one_le_cast.mpr M.flatWidthBound_pos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * (M.flatWidthBound : ℝ) - 1 by linarith)
  linarith only [flatWidth_mul_entropyDistance_le_deficit M hM, hlt]

theorem two_mul_entropyDistance_le_deficit (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) := by
  have hw : (1 : ℝ) ≤ M.flatWidthBound := Nat.one_le_cast.mpr M.flatWidthBound_pos
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (M.flatWidthBound : ℝ) - 1 by linarith)
  linarith only [flatWidth_mul_entropyDistance_le_deficit M hM, gamma_le_circuitD M hM]

theorem two_mul_entropyDistance_le_storageDeficit (hM : M.Reduced)
    (hS : StorageSet (circuitGraph M) S) (hne : S.Nonempty) (ht : 0 < t) :
    2 * M.entropyDistance ≤ storageDeficit M S :=
  (two_mul_entropyDistance_le_deficit M hM).trans (deficit_le_storageDeficit hS hne ht)

theorem broadcastRate_two_mul_distance_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ BroadcastRate (circuitGraph M) - circuitK M := by
  rw [(broadcastRate_lower_sandwich M hM).2]
  exact two_mul_entropyDistance_le_deficit M hM

theorem zeroErrorBroadcastRate_two_mul_distance_lower_bound (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ ZeroErrorBroadcastRate (circuitGraph M) - circuitK M := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_two_mul_distance_lower_bound M hM

end ExactRemoval

end IndexCoding
