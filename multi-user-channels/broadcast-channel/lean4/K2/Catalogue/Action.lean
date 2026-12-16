module

public import K2.Catalogue.Colour
public import MIPRE.SubgroupTestValue

@[expose] public section

/-! Pass from the weighted finite-action test to one conjunction on the chart.
The upstream product acts rightmost first. Out-of-range generators act trivially. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue

open SubgroupTestValue (SubgroupTestData FiniteAction)

def traversal (m : ℕ) : SubgroupTestValue.Word → Word (Fin m)
  | [] => []
  | l :: w => traversal m w ++ if h : l.1 < m then [(⟨l.1,h⟩,l.2)] else []

theorem traversal_length (m : ℕ) (w : SubgroupTestValue.Word) :
    (traversal m w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    rw [traversal, List.length_append, List.length_cons]
    split <;> simp <;> omega

theorem path_append {G V : Type} (P : G → Equiv.Perm V) (u w : Word G) (i : V) :
    path P (u ++ w) i = path P w (path P u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem path_traversal {m : ℕ} (σ : FiniteAction m) (w : SubgroupTestValue.Word) (i : Fin σ.N) :
    path σ.σ (traversal m w) i = σ.wordPerm w i := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [traversal, path_append, ih]
    by_cases h : l.1 < m
    · simp [h, path, step, FiniteAction.wordPerm, FiniteAction.letterPerm]
      split <;> rfl
    · simp [h, path, FiniteAction.wordPerm, FiniteAction.letterPerm]

def depth (T : SubgroupTestData) : ℕ :=
  (T.challenges.map fun c => (c.2.1.map List.length).sum).sum + 1

theorem traversal_mem (T : SubgroupTestData) (c) (hc : c ∈ T.challenges)
    (w : SubgroupTestValue.Word) (hw : w ∈ c.2.1) :
    traversal T.nGen w ∈ words (Fin T.nGen) (depth T) := by
  have h₁ : w.length ≤ (c.2.1.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hw)
  have h₂ : (c.2.1.map List.length).sum ≤
      (T.challenges.map fun a => (a.2.1.map List.length).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  exact (mem_words _).mpr ((traversal_length _ _).trans (h₁.trans (h₂.trans (Nat.le_succ _))))

def accepts (T : SubgroupTestData) (f : ↥(words (Fin T.nGen) (depth T)) → Prop) : Prop :=
  ∀ c ∈ T.challenges, 0 < c.1 → ∃ d ∈ c.2.2, ∀ l ∈ d,
    ∃ h : l.1 < c.2.1.length, l.2 = true ↔
      ∃ hw, f ⟨traversal T.nGen (c.2.1[l.1]'h),hw⟩

theorem accepts_iff (T : SubgroupTestData) (σ : FiniteAction T.nGen) (i : Fin σ.N) :
    accepts T (fun w => path σ.σ w.val i = i) ↔
      ∀ c ∈ T.challenges, 0 < c.1 → σ.Passes c.2.1 c.2.2 i := by
  unfold accepts FiniteAction.Passes FiniteAction.LitHolds
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  apply forall_congr'
  intro _
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  apply exists_congr
  intro h
  have hm := traversal_mem T c hc (c.2.1[l.1]'h) (List.getElem_mem h)
  simp only [path_traversal, FiniteAction.InStab, exists_prop, hm, true_and]
  cases l.2 <;> simp

/-- Every root outside `rejected` passes *each* challenge of positive weight. -/
theorem accepted_mass (T : SubgroupTestData) (σ : FiniteAction T.nGen) (hw : 0 < T.totalWeight) :
    1 - ((rejected σ.σ (accepts T)).card : ℝ) / σ.N ≤ T.value σ := by
  let S := rejected σ.σ (accepts T)
  let a := 1 - (S.card : ℝ) / σ.N
  have hn : 0 < (σ.N : ℝ) := by exact_mod_cast σ.N_pos
  have pass (c) (hc : c ∈ T.challenges) (h : 0 < c.1) : a ≤ σ.passProb c.2.1 c.2.2 := by
    have sub : Sᶜ ⊆ (univ.filter fun i => σ.Passes c.2.1 c.2.2 i) := by
      intro i hi
      have ok : accepts T (fun w => path σ.σ w.val i = i) := by
        by_contra hbad
        exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hbad⟩)
      exact mem_filter.mpr ⟨mem_univ _, (accepts_iff T σ i).mp ok c hc h⟩
    have hcard := card_le_card sub
    rw [card_compl, Fintype.card_fin] at hcard
    rw [FiniteAction.passProb, le_div_iff₀ hn]
    unfold a
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne', sub_le_iff_le_add]
    exact_mod_cast (show σ.N ≤ _ + S.card from Nat.sub_le_iff_le_add.mp hcard)
  have weighted (R : List (ℕ × List SubgroupTestValue.Word × List (List (ℕ × Bool))))
      (hr : R ⊆ T.challenges) :
      a * (((R.map Prod.fst).sum : ℕ) : ℝ) ≤
        (R.map fun c => (c.1 : ℝ) * σ.passProb c.2.1 c.2.2).sum := by
    induction R with
    | nil => simp
    | cons c R ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, List.map_cons, List.sum_cons,
          mul_comm a (c.1 : ℝ)]
      apply add_le_add _ (ih (fun _ hu => hr (List.mem_cons_of_mem _ hu)))
      by_cases h : 0 < c.1
      · exact mul_le_mul_of_nonneg_left (pass c (hr (List.mem_cons_self ..)) h) (by positivity)
      · simp [Nat.eq_zero_of_not_pos h]
  rw [SubgroupTestData.value, le_div_iff₀ (by exact_mod_cast hw)]
  exact weighted T.challenges (List.Subset.refl _)

theorem action_rejected (T : SubgroupTestData) (σ : FiniteAction T.nGen) (hw : 0 < T.totalWeight)
    {η s : ℕ} (hη : 0 < η) (hs : η ≤ s) (hgap : 1 / (η:ℝ) ≤ 1 - T.value σ) :
    Fintype.card (Fin σ.N) ≤ s * (rejected σ.σ (accepts T)).card := by
  have hn : 0 < (σ.N : ℝ) := by exact_mod_cast σ.N_pos
  have h : 1 / (η:ℝ) ≤ ((rejected σ.σ (accepts T)).card : ℝ) / σ.N :=
    hgap.trans (by linarith [accepted_mass T σ hw])
  rw [div_le_div_iff₀ (by positivity) hn, one_mul, mul_comm _ (η:ℝ)] at h
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast h) (Nat.mul_le_mul_right _ hs)

#print axioms accepts_iff
#print axioms action_rejected

end K2.Catalogue
