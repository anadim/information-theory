module

public import K2.BoolAndTransfer.Converse

@[expose] public section

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace K2.BoolAndTransfer

/-!
## Section 5: Elementary Zero-Error Type-Binning Achievability

We prove `((b₁ + b₂) : ℝ) + log₂ (H.qA * H.qB) + log₂ (boolRoot H) ≤ SumCapacity (hashMaskDMBC H b₁ b₂)`
directly via §6.2's elementary zero-error type-binning construction:
1. Exact multinomial type-class formula and the 10-line `ℕ` mode inequality `a! * a^b ≤ b! * a^a`,
   yielding `|T_m| ≥ 2^{L H(U)} / (L + 1)^{|U₀|}` without Stirling's formula.
2. Exact neighbor count `D_L = ∏_{u ∈ U₀} d(u)^{m d(u)}` satisfying `log₂ D_L = L * (log₂ |E| - H(U))`.
3. Counting / probabilistic existence of a good bin map `φ : (Fin L → V) → Fin B_L` using
   `1 - 1/B_L ≤ exp(-1/B_L)` and `(1 + η)^L ≥ L(L-1)/2 * η^2`.
4. Zero-error padded superletter codes achieving `(H(U) / n, (log₂ |E| - H(U)) / n)` for every `n ≥ 1`.
-/

section TypeBinningAchievability

/-! ### Elementary Factorial Mode Inequality and Multinomial Type-Class Bound -/

theorem fact_add_le_fact_mul_pow (b d : ℕ) : (b + d).factorial ≤ b.factorial * (b + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc (b + d + 1) * (b + d).factorial
        ≤ (b + d + 1) * (b.factorial * (b + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (b + d + 1) * (b.factorial * (b + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d))
      _ = b.factorial * ((b + d + 1) ^ d * (b + d + 1)) := by ring

theorem fact_mul_pow_le_fact_add (a d : ℕ) : a.factorial * a ^ d ≤ (a + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc a.factorial * (a ^ d * a)
        = (a.factorial * a ^ d) * a := by ring
      _ ≤ (a + d).factorial * (a + d + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = (a + d + 1) * (a + d).factorial := by ring

/-- Core `ℕ` mode inequality: for ALL `a, b : ℕ`, `a! * a^b ≤ b! * a^a`. -/
theorem fact_mul_pow_le_fact_mul_self_pow (a b : ℕ) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    calc (b + d).factorial * (b + d) ^ b
        ≤ (b.factorial * (b + d) ^ d) * (b + d) ^ b :=
          Nat.mul_le_mul_right _ (fact_add_le_fact_mul_pow b d)
      _ = b.factorial * (b + d) ^ (b + d) := by rw [mul_assoc, ← pow_add, add_comm d b]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    calc a.factorial * a ^ (a + d)
        = (a.factorial * a ^ d) * a ^ a := by rw [pow_add]; ring
      _ ≤ (a + d).factorial * a ^ a :=
          Nat.mul_le_mul_right _ (fact_mul_pow_le_fact_add a d)

/-- Elementary quadratic growth bound for `(1 + η)^L` (`η ≥ 0`). -/
theorem quad_le_one_add_pow {η : ℝ} (hη : 0 ≤ η) (L : ℕ) :
    (L : ℝ) * ((L : ℝ) - 1) / 2 * η ^ 2 ≤ (1 + η) ^ L := by
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * η ≤ (1 + η) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg η)]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ (1 + η) L]
    have h1 := hbern L
    have h2 : (1 + (L : ℝ) * η) * η ≤ (1 + η) ^ L * η := mul_le_mul_of_nonneg_right h1 hη
    push_cast
    nlinarith [sq_nonneg η, mul_nonneg (Nat.cast_nonneg L) (sq_nonneg η)]

/-- Multinomial type-class cardinality identity on any finite index set `I`:
`#{f : I → α | (∀ i ∈ I, f i ∈ s) ∧ (∀ a ∈ s, #{i ∈ I | f i = a} = c a)} * ∏_{a ∈ s} (c a)! = |I|!`. -/
theorem card_typeClass_mul_prod_fact {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : α → ℕ) :
    ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι),
      I.card = ∑ a ∈ s, c a →
      (Finset.univ.filter (fun f : I → α =>
        (∀ i : I, f i ∈ s) ∧ ∀ a ∈ s, (Finset.univ.filter (fun i : I => f i = a)).card = c a)).card *
        (∏ a ∈ s, (c a).factorial) = I.card.factorial := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ I hI
    simp only [Finset.sum_empty] at hI
    have hIemp : I = ∅ := Finset.card_eq_zero.1 hI
    subst hIemp
    haveI : IsEmpty (∅ : Finset ι) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
    have hcard : (Finset.univ.filter (fun f : (∅ : Finset ι) → α =>
        (∀ i : (∅ : Finset ι), f i ∈ (∅ : Finset α)) ∧
        ∀ a ∈ (∅ : Finset α), (Finset.univ.filter (fun i : (∅ : Finset ι) => f i = a)).card = c a)).card = 1 := by
      have huniv : Finset.univ.filter (fun f : (∅ : Finset ι) → α =>
          (∀ i : (∅ : Finset ι), f i ∈ (∅ : Finset α)) ∧
          ∀ a ∈ (∅ : Finset α), (Finset.univ.filter (fun i : (∅ : Finset ι) => f i = a)).card = c a) =
          Finset.univ := by
        ext f; simp
      rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp [hcard]
  | @insert a₀ s ha₀ ih =>
    intro ι _ I hI
    rw [Finset.sum_insert ha₀] at hI
    rw [Finset.prod_insert ha₀]
    -- Partition valid maps `f : I → insert a₀ s` by the subset `J ⊆ I` of size `c a₀` where `f i = a₀`.
    let ValidF := Finset.univ.filter (fun f : I → α =>
      (∀ i : I, f i ∈ insert a₀ s) ∧
      ∀ a ∈ insert a₀ s, (Finset.univ.filter (fun i : I => f i = a)).card = c a)
    let PreJ : (I → α) → Finset ι := fun f =>
      (Finset.univ.filter (fun i : I => f i = a₀)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hmap_to : ∀ f ∈ ValidF, PreJ f ∈ I.powersetCard (c a₀) := by
      intro f hf
      simp only [ValidF, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact i.2
      · simp only [PreJ, Finset.card_map]
        exact hf.2 a₀ (Finset.mem_insert_self a₀ s)
    -- Every fiber over `J ∈ I.powersetCard (c a₀)` has the same cardinality as valid maps on `I \ J → s`.
    have hfiber_card : ∀ J ∈ I.powersetCard (c a₀),
        (ValidF.filter (fun f => PreJ f = J)).card =
          (Finset.univ.filter (fun g : (I \ J : Finset ι) → α =>
            (∀ i : (I \ J : Finset ι), g i ∈ s) ∧
            ∀ a ∈ s, (Finset.univ.filter (fun i : (I \ J : Finset ι) => g i = a)).card = c a)).card := by
      intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      let ValidG := Finset.univ.filter (fun g : (I \ J : Finset ι) → α =>
        (∀ i : (I \ J : Finset ι), g i ∈ s) ∧
        ∀ a ∈ s, (Finset.univ.filter (fun i : (I \ J : Finset ι) => g i = a)).card = c a)
      refine Finset.card_bij
        (fun f hf => fun x => f ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, ValidF, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨⟨hf_in, hf_cnt⟩, hPreJ⟩
        simp only [ValidG, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro ⟨x, hx⟩
          have hxI : x ∈ I := (Finset.mem_sdiff.1 hx).1
          have hxJ : x ∉ J := (Finset.mem_sdiff.1 hx).2
          have hne : f ⟨x, hxI⟩ ≠ a₀ := by
            intro heq
            apply hxJ
            rw [← hPreJ]
            simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            exact ⟨⟨x, hxI⟩, heq, rfl⟩
          exact (Finset.mem_insert.1 (hf_in ⟨x, hxI⟩)).resolve_left hne
        · intro a ha
          have ha_ne : a ≠ a₀ := fun h => ha₀ (h ▸ ha)
          rw [← hf_cnt a (Finset.mem_insert_of_mem ha)]
          refine Finset.card_bij
            (fun x _ => ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx
          · intro x₁ _ x₂ _ heq
            exact Subtype.ext (Subtype.mk.inj heq)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hiJ : i.1 ∉ J := by
              intro hmem
              rw [← hPreJ] at hmem
              simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at hmem
              rcases hmem with ⟨j, hj, hji⟩
              have : i = j := Subtype.ext hji.symm
              rw [this, hj] at hi
              exact ha_ne hi.symm
            exact ⟨⟨i.1, Finset.mem_sdiff.2 ⟨i.2, hiJ⟩⟩, by simp [hi], Subtype.ext rfl⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, ValidF, Finset.mem_univ, true_and] at hf₁ hf₂
        funext ⟨x, hxI⟩
        by_cases hxJ : x ∈ J
        · have h1 : f₁ ⟨x, hxI⟩ = a₀ := by
            rw [← hf₁.2] at hxJ
            simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hxJ
            rcases hxJ with ⟨j, hj, hji⟩
            have : (⟨x, hxI⟩ : I) = j := Subtype.ext hji.symm
            rw [this]; exact hj
          have h2 : f₂ ⟨x, hxI⟩ = a₀ := by
            rw [← hf₂.2] at hxJ
            simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hxJ
            rcases hxJ with ⟨j, hj, hji⟩
            have : (⟨x, hxI⟩ : I) = j := Subtype.ext hji.symm
            rw [this]; exact hj
          rw [h1, h2]
        · exact congrFun heq ⟨x, Finset.mem_sdiff.2 ⟨hxI, hxJ⟩⟩
      · intro g hg
        simp only [ValidG, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let f : I → α := fun i =>
          if hi : i.1 ∈ J then a₀ else g ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, hi⟩⟩
        have hf_PreJ : PreJ f = J := by
          ext x
          simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, hi, rfl⟩
            dsimp only [f] at hi
            by_cases hxJ : i.1 ∈ J
            · exact hxJ
            · rw [dif_neg hxJ] at hi
              exfalso; exact ha₀ (hi ▸ hg.1 _)
          · intro hxJ
            exact ⟨⟨x, hJ.1 hxJ⟩, by simp [f, hxJ], rfl⟩
        have hf_Valid : f ∈ ValidF := by
          simp only [ValidF, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i
            dsimp only [f]
            by_cases hi : i.1 ∈ J
            · rw [dif_pos hi]; exact Finset.mem_insert_self _ _
            · rw [dif_neg hi]; exact Finset.mem_insert_of_mem (hg.1 _)
          · intro a ha
            rcases Finset.mem_insert.1 ha with rfl | has
            · have hcard := congrArg Finset.card hf_PreJ
              simp only [PreJ, Finset.card_map, hJ.2] at hcard
              exact hcard
            · rw [← hg.2 a has]
              refine Finset.card_bij
                (fun i hi => ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, by
                  intro hmem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, dif_pos hmem] at hi
                  exact ha₀ (hi ▸ has)⟩⟩) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hnotJ : i.1 ∉ J := by
                  intro hmem
                  simp only [f, dif_pos hmem] at hi
                  exact ha₀ (hi ▸ has)
                simpa [f, dif_neg hnotJ] using hi
              · intro i₁ _ i₂ _ heq
                exact Subtype.ext (Subtype.mk.inj heq)
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                have hxI := (Finset.mem_sdiff.1 x.2).1
                have hxJ := (Finset.mem_sdiff.1 x.2).2
                exact ⟨⟨x.1, hxI⟩, by simp [f, hxJ, hx], Subtype.ext rfl⟩
        refine ⟨f, Finset.mem_filter.2 ⟨hf_Valid, hf_PreJ⟩, ?_⟩
        funext x
        simp [f, (Finset.mem_sdiff.1 x.2).2]
    -- Apply fiberwise sum + IH + `Nat.choose_mul_factorial_mul_factorial`.
    have hcard_ValidF :
        ValidF.card * ((c a₀).factorial * ∏ a ∈ s, (c a).factorial) = I.card.factorial := by
      have hfib := Finset.card_eq_sum_card_fiberwise hmap_to
      rw [hfib, Finset.sum_mul]
      have hterm : ∀ J ∈ I.powersetCard (c a₀),
          (ValidF.filter (fun f => PreJ f = J)).card *
            ((c a₀).factorial * ∏ a ∈ s, (c a).factorial) =
          (c a₀).factorial * (I.card - c a₀).factorial := by
        intro J hJ
        rw [hfiber_card J hJ]
        have hJ' := Finset.mem_powersetCard.1 hJ
        have hcard_sdiff : (I \ J).card = ∑ a ∈ s, c a := by
          rw [Finset.card_sdiff_of_subset hJ'.1, hJ'.2, hI]
          omega
        have hih := ih (I \ J) hcard_sdiff
        have hcard_eq : (I \ J).card = I.card - c a₀ := by
          rw [Finset.card_sdiff_of_subset hJ'.1, hJ'.2]
        rw [hcard_eq] at hih
        calc _ = (c a₀).factorial *
              ((Finset.univ.filter (fun g : (I \ J : Finset ι) → α =>
                (∀ i : (I \ J : Finset ι), g i ∈ s) ∧
                ∀ a ∈ s, (Finset.univ.filter (fun i : (I \ J : Finset ι) => g i = a)).card = c a)).card *
                ∏ a ∈ s, (c a).factorial) := by ring
          _ = (c a₀).factorial * (I.card - c a₀).factorial := by rw [hih]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      have hle : c a₀ ≤ I.card := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      calc I.card.choose (c a₀) * ((c a₀).factorial * (I.card - c a₀).factorial)
          = I.card.choose (c a₀) * (c a₀).factorial * (I.card - c a₀).factorial := by ring
        _ = I.card.factorial := hch
    exact hcard_ValidF

/-- **Elementary Method-of-Types Lower Bound** (no Stirling):
for any `s : Finset α`, target multiplicities `cstar : α → ℕ` summing to `L > 0` with `cstar a > 0`
on `s`, and empirical distribution `p(a) = cstar(a) / L`,
`2^{L H(p)} / (L + 1)^{|s|} ≤ |T(cstar)|`. -/
theorem card_typeClass_ge_pow_entropy {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (cstar : α → ℕ) (L : ℕ) (hL : 0 < L)
    (hsum : ∑ a ∈ s, cstar a = L)
    (hzero : ∀ a, a ∉ s → cstar a = 0) :
    let p : FinDist α :=
      { p := fun a => (cstar a : ℝ) / (L : ℝ)
        nonneg := fun a => by positivity
        sum_eq_one := by
          rw [← Finset.sum_div]
          have hsub : (∑ a : α, (cstar a : ℝ)) = ∑ a ∈ s, (cstar a : ℝ) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro a _ has; simp [hzero a has]
          rw [hsub]
          have hL_r : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
          have hsum_r : (∑ a ∈ s, (cstar a : ℝ)) = (L : ℝ) := by exact_mod_cast hsum
          rw [hsum_r, div_self hL_r] }
    let Tstar : Finset (Fin L → α) := Finset.univ.filter (fun w : Fin L → α =>
      (∀ i : Fin L, w i ∈ s) ∧ ∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = cstar a)
    (2 : ℝ) ^ ((L : ℝ) * H p) / ((L + 1 : ℕ) : ℝ) ^ s.card ≤ (Tstar.card : ℝ) := by
  intro p Tstar
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  -- Every word `w : Fin L → α` with letters in `s` has a type `c : α → ℕ` in `Types`.
  let TypeOf : (Fin L → α) → (s → Fin (L + 1)) := fun w a =>
    ⟨(Finset.univ.filter (fun i : Fin L => w i = a.1)).card,
      Nat.lt_succ_of_le (by
        calc (Finset.univ.filter (fun i : Fin L => w i = a.1)).card
            ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
          _ = L := by simp)⟩
  let AllS : Finset (Fin L → α) := Finset.univ.filter (fun w : Fin L → α => ∀ i : Fin L, w i ∈ s)
  -- Under i.i.d. `p^L`, total mass of `AllS` is `1`.
  let pL : FinDist (Fin L → α) := FinDist.pi (fun _ : Fin L => p)
  have hall_mass : (∑ w ∈ AllS, pL.p w) = 1 := by
    rw [← pL.sum_eq_one]
    apply Finset.sum_subset (Finset.subset_univ AllS)
    intro w _ hw
    simp only [AllS, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hw
    rcases hw with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [p, hzero _ hi₀])
  -- Helper: type-class size on `Fin L` satisfies `|T(c)| * ∏_{a ∈ s} (c a)! = L!`.
  have hmult : ∀ c : α → ℕ, (∑ a ∈ s, c a = L) →
      (Finset.univ.filter (fun w : Fin L → α =>
        (∀ i : Fin L, w i ∈ s) ∧
        ∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = c a)).card *
        (∏ a ∈ s, (c a).factorial) = L.factorial := by
    intro c hc
    let I : Finset (Fin L) := Finset.univ
    have hI : I.card = ∑ a ∈ s, c a := by simp [I, hc]
    have hbase := card_typeClass_mul_prod_fact s c I hI
    simp only [I, Finset.card_univ, Fintype.card_fin] at hbase
    -- Identify functions on `I` with functions on `Fin L`.
    let e : (Fin L → α) ≃ (I → α) :=
      { toFun := fun w i => w i.1
        invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_eq :
        (Finset.univ.filter (fun w : Fin L → α =>
          (∀ i : Fin L, w i ∈ s) ∧
          ∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = c a)).card =
        (Finset.univ.filter (fun f : I → α =>
          (∀ i : I, f i ∈ s) ∧
          ∀ a ∈ s, (Finset.univ.filter (fun i : I => f i = a)).card = c a)).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨fun i => hw.1 i.1, fun a ha => ?_⟩
        rw [← hw.2 a ha]
        refine Finset.card_bij (fun i _ => i.1) (fun i hi => by simpa [e] using hi)
          (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, Finset.mem_univ _⟩, by simpa [e] using hi, rfl⟩)
      · intro w₁ _ w₂ _ heq; exact e.injective heq
      · intro f hf
        refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨fun i => hf.1 ⟨i, Finset.mem_univ _⟩, fun a ha => ?_⟩
        rw [← hf.2 a ha]
        refine Finset.card_bij (fun i _ => ⟨i, Finset.mem_univ _⟩) (fun i hi => by simpa [e] using hi)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i hi => ⟨i.1, by simpa [e] using hi, Subtype.ext rfl⟩)
    rw [hcard_eq]
    exact hbase
  -- Mode inequality: every type fiber in `AllS` has `pL`-mass at most `pL`-mass of `Tstar`.
  have hmode : ∀ τ : s → Fin (L + 1),
      (∑ w ∈ AllS.filter (fun w => TypeOf w = τ), pL.p w) ≤ ∑ w ∈ Tstar, pL.p w := by
    intro τ
    by_cases hne : (AllS.filter (fun w => TypeOf w = τ)).Nonempty
    · rcases hne with ⟨w0, hw0⟩
      simp only [Finset.mem_filter, AllS, Finset.mem_univ, true_and] at hw0
      let c : α → ℕ := fun a => if h : a ∈ s then (τ ⟨a, h⟩).1 else 0
      have hc_sum : ∑ a ∈ s, c a = L := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := w0) (s := (Finset.univ : Finset (Fin L))) (t := s)
          (fun i _ => hw0.1 i)
        simp only [Finset.card_univ, Fintype.card_fin] at hfib
        rw [hfib]
        apply Finset.sum_congr rfl; intro a ha
        have hτa : (TypeOf w0 ⟨a, ha⟩).1 = (τ ⟨a, ha⟩).1 := congrArg Fin.val (congrFun hw0.2 ⟨a, ha⟩)
        simp only [c, dif_pos ha, ← hτa, TypeOf]
      have hfilt_eq : AllS.filter (fun w => TypeOf w = τ) =
          Finset.univ.filter (fun w : Fin L → α =>
            (∀ i : Fin L, w i ∈ s) ∧
            ∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = c a) := by
        ext w
        simp only [Finset.mem_filter, AllS, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw, hτ⟩
          refine ⟨hw, fun a ha => ?_⟩
          have := congrArg Fin.val (congrFun hτ ⟨a, ha⟩)
          simpa [TypeOf, c, dif_pos ha] using this
        · rintro ⟨hw, hc⟩
          refine ⟨hw, ?_⟩
          funext ⟨a, ha⟩
          exact Fin.ext (by simpa [TypeOf, c, dif_pos ha] using hc a ha)
      -- Probability of every word in a type class `c` is `(∏_{a ∈ s} cstar(a)^{c(a)}) / L^L`.
      have hprob_word : ∀ (c' : α → ℕ) (w : Fin L → α),
          (∑ a ∈ s, c' a = L) →
          (∀ i : Fin L, w i ∈ s) →
          (∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = c' a) →
          pL.p w = (∏ a ∈ s, (cstar a : ℝ) ^ c' a) / (L : ℝ) ^ L := by
        intro c' w hc' hws hwc'
        simp only [pL, FinDist.pi, p]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin L)))
          (t := s) (g := w) (fun i _ => hws i) (fun i => (cstar (w i) : ℝ))
        rw [← hfib]
        apply Finset.prod_congr rfl; intro a ha
        have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin L => w i = a), (cstar (w i) : ℝ)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin L => w i = a), (cstar a : ℝ) :=
          Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])
        rw [hcongr, Finset.prod_const, hwc' a ha]
      let Tc := Finset.univ.filter (fun w : Fin L → α =>
        (∀ i : Fin L, w i ∈ s) ∧
        ∀ a ∈ s, (Finset.univ.filter (fun i : Fin L => w i = a)).card = c a)
      have hLHS : (∑ w ∈ AllS.filter (fun w => TypeOf w = τ), pL.p w) =
          (Tc.card : ℝ) * ((∏ a ∈ s, (cstar a : ℝ) ^ c a) / (L : ℝ) ^ L) := by
        rw [hfilt_eq]
        have hcongr : ∀ w ∈ Tc, pL.p w = (∏ a ∈ s, (cstar a : ℝ) ^ c a) / (L : ℝ) ^ L :=
          fun w hw => hprob_word c w hc_sum (Finset.mem_filter.1 hw).2.1 (Finset.mem_filter.1 hw).2.2
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hRHS : (∑ w ∈ Tstar, pL.p w) =
          (Tstar.card : ℝ) * ((∏ a ∈ s, (cstar a : ℝ) ^ cstar a) / (L : ℝ) ^ L) := by
        have hcongr : ∀ w ∈ Tstar, pL.p w = (∏ a ∈ s, (cstar a : ℝ) ^ cstar a) / (L : ℝ) ^ L :=
          fun w hw => hprob_word cstar w hsum (Finset.mem_filter.1 hw).2.1 (Finset.mem_filter.1 hw).2.2
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hLHS, hRHS]
      -- Compare `Tc.card * ∏ cstar(a)^{c(a)} ≤ Tstar.card * ∏ cstar(a)^{cstar(a)}` in `ℕ`!
      have hnat : Tc.card * (∏ a ∈ s, cstar a ^ c a) ≤ Tstar.card * (∏ a ∈ s, cstar a ^ cstar a) := by
        have h1 := hmult c hc_sum
        have h2 := hmult cstar hsum
        have hfact_pos : 0 < (∏ a ∈ s, (c a).factorial) * (∏ a ∈ s, (cstar a).factorial) :=
          mul_pos (Finset.prod_pos fun a _ => Nat.factorial_pos _)
            (Finset.prod_pos fun a _ => Nat.factorial_pos _)
        refine Nat.le_of_mul_le_mul_right ?_ hfact_pos
        have hmode_prod :
            (∏ a ∈ s, (cstar a).factorial * cstar a ^ c a) ≤
            (∏ a ∈ s, (c a).factorial * cstar a ^ cstar a) :=
          Finset.prod_le_prod' (fun a _ => fact_mul_pow_le_fact_mul_self_pow (cstar a) (c a))
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hmode_prod
        calc Tc.card * (∏ a ∈ s, cstar a ^ c a) *
              ((∏ a ∈ s, (c a).factorial) * (∏ a ∈ s, (cstar a).factorial))
            = (Tc.card * (∏ a ∈ s, (c a).factorial)) *
              ((∏ a ∈ s, (cstar a).factorial) * (∏ a ∈ s, cstar a ^ c a)) := by ring
          _ = L.factorial * ((∏ a ∈ s, (cstar a).factorial) * (∏ a ∈ s, cstar a ^ c a)) := by rw [h1]
          _ ≤ L.factorial * ((∏ a ∈ s, (c a).factorial) * (∏ a ∈ s, cstar a ^ cstar a)) :=
              Nat.mul_le_mul_left _ hmode_prod
          _ = (Tstar.card * (∏ a ∈ s, (cstar a).factorial)) *
              ((∏ a ∈ s, (c a).factorial) * (∏ a ∈ s, cstar a ^ cstar a)) := by rw [← h2]
          _ = Tstar.card * (∏ a ∈ s, cstar a ^ cstar a) *
              ((∏ a ∈ s, (c a).factorial) * (∏ a ∈ s, (cstar a).factorial)) := by ring
      have hreal : (Tc.card : ℝ) * (∏ a ∈ s, (cstar a : ℝ) ^ c a) ≤
          (Tstar.card : ℝ) * (∏ a ∈ s, (cstar a : ℝ) ^ cstar a) := by
        exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal (pow_nonneg hL_r.le L)
      simpa [mul_div_assoc] using hdiv
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact Finset.sum_nonneg (fun w _ => pL.nonneg w)
  -- Sum `hmode` over all `τ : s → Fin (L + 1)` (`(L + 1)^|s|` types).
  have htotal : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ s.card * (∑ w ∈ Tstar, pL.p w) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := AllS)
      (t := (Finset.univ : Finset (s → Fin (L + 1)))) (g := TypeOf)
      (fun _ _ => Finset.mem_univ _) (f := fun w => pL.p w)
    rw [← hall_mass, ← hfib]
    calc (∑ τ : s → Fin (L + 1), ∑ w ∈ AllS.filter (fun w => TypeOf w = τ), pL.p w)
        ≤ ∑ _τ : s → Fin (L + 1), (∑ w ∈ Tstar, pL.p w) :=
          Finset.sum_le_sum (fun τ _ => hmode τ)
      _ = ((L + 1 : ℕ) : ℝ) ^ s.card * (∑ w ∈ Tstar, pL.p w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  -- Evaluate `∑ w ∈ Tstar, pL.p w = Tstar.card * 2^(-L * H p)`.
  have hTstar_mass : (∑ w ∈ Tstar, pL.p w) = (Tstar.card : ℝ) * (2 : ℝ) ^ (-((L : ℝ) * H p)) := by
    have hword : ∀ w ∈ Tstar, pL.p w = (2 : ℝ) ^ (-((L : ℝ) * H p)) := by
      intro w hw
      simp only [Tstar, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin L)))
        (t := s) (g := w) (fun i _ => hw.1 i) (fun i => p.p (w i))
      simp only [pL, FinDist.pi]
      rw [← hfib]
      have hprod_eq :
          (∏ a ∈ s, ∏ i ∈ Finset.univ.filter (fun i : Fin L => w i = a), p.p (w i)) =
          ∏ a ∈ s, (p.p a) ^ cstar a := by
        apply Finset.prod_congr rfl; intro a ha
        have hc : (∏ i ∈ Finset.univ.filter (fun i : Fin L => w i = a), p.p (w i)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin L => w i = a), p.p a :=
          Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])
        rw [hc, Finset.prod_const, hw.2 a ha]
      rw [hprod_eq]
      -- Show `∏_{a ∈ s} (p.p a)^{cstar a} = 2^(-L * H p)`.
      have hH_sum : -((L : ℝ) * H p) = ∑ a ∈ s, (cstar a : ℝ) * Real.logb 2 (p.p a) := by
        unfold H hTerm
        have hsub : (∑ a : α, -(p.p a * Real.logb 2 (p.p a))) =
            ∑ a ∈ s, -(p.p a * Real.logb 2 (p.p a)) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ s)
          intro a _ has; simp [p, hzero a has]
        rw [hsub, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro a _
        dsimp only [p]
        field_simp [hL_r.ne']
      rw [hH_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Finset.prod_congr rfl; intro a _
      by_cases hca : cstar a = 0
      · simp [hca]
      · have hpa_pos : 0 < p.p a := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hca)) hL_r
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpa_pos, Real.rpow_natCast]
    rw [Finset.sum_congr rfl hword, Finset.sum_const, nsmul_eq_mul]
  rw [hTstar_mass] at htotal
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((L : ℝ) * H p) := Real.rpow_pos_of_pos (by norm_num) _
  have hden_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) ^ s.card := by positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right htotal hpow_pos.le
  rw [one_mul] at hmul
  have hcancel : (2 : ℝ) ^ (-((L : ℝ) * H p)) * (2 : ℝ) ^ ((L : ℝ) * H p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  calc (2 : ℝ) ^ ((L : ℝ) * H p)
      ≤ ((L + 1 : ℕ) : ℝ) ^ s.card * ((Tstar.card : ℝ) * (2 : ℝ) ^ (-((L : ℝ) * H p))) *
          (2 : ℝ) ^ ((L : ℝ) * H p) := hmul
    _ = (Tstar.card : ℝ) * ((L + 1 : ℕ) : ℝ) ^ s.card *
          ((2 : ℝ) ^ (-((L : ℝ) * H p)) * (2 : ℝ) ^ ((L : ℝ) * H p)) := by ring
    _ = (Tstar.card : ℝ) * ((L + 1 : ℕ) : ℝ) ^ s.card := by rw [hcancel, mul_one]

/-! ### Elementary Counting Existence of a Good Bin Map -/

/-- If `|T| * B * (1 - 1/B)^D < 1` (for `B ≥ 2`), there exists a bin map `φ : Ω → Fin B` such that
every `w ∈ T` has a neighbor `v ∈ N w` in every bin `b : Fin B`. -/
theorem exists_good_bin_map {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (T : Finset ι) (N : ι → Finset Ω) (D B : ℕ)
    (hN : ∀ w ∈ T, (N w).card = D) (hB : 2 ≤ B)
    (hsmall : (T.card : ℝ) * (B : ℝ) * ((1 : ℝ) - 1 / (B : ℝ)) ^ D < 1) :
    ∃ φ : Ω → Fin B, ∀ w ∈ T, ∀ b : Fin B, ∃ v ∈ N w, φ v = b := by
  haveI : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  let Bad (w : ι) (b : Fin B) : Finset (Ω → Fin B) :=
    Finset.univ.filter (fun φ : Ω → Fin B => ∀ v ∈ N w, φ v ≠ b)
  -- Exact count of `Bad w b`: `(B - 1)^D * B^(|Ω| - D)`.
  have hbad_card : ∀ w ∈ T, ∀ b : Fin B,
      ((Bad w b).card : ℝ) = ((Fintype.card (Ω → Fin B) : ℝ)) * ((1 : ℝ) - 1 / (B : ℝ)) ^ D := by
    intro w hw b
    let S := N w
    have hScard : S.card = D := hN w hw
    let e : (Ω → Fin B) ≃ (S → Fin B) × ({x : Ω // x ∉ S} → Fin B) :=
      { toFun := fun φ => (fun x => φ x.1, fun x => φ x.1)
        invFun := fun fg x => if h : x ∈ S then fg.1 ⟨x, h⟩ else fg.2 ⟨x, h⟩
        left_inv := fun φ => by funext x; by_cases h : x ∈ S <;> simp [h]
        right_inv := fun ⟨f, g⟩ => by ext x <;> simp [x.2] }
    have hcard_bad : (Bad w b).card = (B - 1) ^ D * B ^ (Fintype.card {x : Ω // x ∉ S}) := by
      let GoodS := Finset.univ.filter (fun f : S → Fin B => ∀ x : S, f x ≠ b)
      have hbij : (Bad w b).card = (GoodS ×ˢ (Finset.univ : Finset ({x : Ω // x ∉ S} → Fin B))).card := by
        refine Finset.card_bij (fun φ _ => e φ) ?_ ?_ ?_
        · intro φ hφ
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
          simp only [Finset.mem_product, GoodS, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          intro x; exact hφ x.1 x.2
        · intro φ₁ _ φ₂ _ heq; exact e.injective heq
        · intro fg hfg
          simp only [Finset.mem_product, GoodS, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hfg
          refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv
          dsimp [e]
          rw [dif_pos hv]
          exact hfg ⟨v, hv⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hG : GoodS = Fintype.piFinset (fun _ : S => (Finset.univ.erase b : Finset (Fin B))) := by
        ext f
        simp only [GoodS, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_erase, and_true]
      rw [hG, Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_coe, hScard]
    have hcard_tot : Fintype.card (Ω → Fin B) = B ^ D * B ^ (Fintype.card {x : Ω // x ∉ S}) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hScard]
    rw [hcard_bad, hcard_tot]
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hsub : (1 : ℝ) - 1 / (B : ℝ) = ((B - 1 : ℕ) : ℝ) / (B : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      field_simp [hB_pos.ne']
    rw [hsub, div_pow]
    push_cast
    have hBD_ne : ((B : ℝ) ^ D) ≠ 0 := pow_ne_zero D hB_pos.ne'
    field_simp [hBD_ne]
  -- Union bound over all `(w, b) ∈ T × Fin B`.
  let AllBad : Finset (Ω → Fin B) := (T ×ˢ (Finset.univ : Finset (Fin B))).biUnion (fun wb => Bad wb.1 wb.2)
  have hAllBad_lt : (AllBad.card : ℝ) < (Fintype.card (Ω → Fin B) : ℝ) := by
    have hle : (AllBad.card : ℝ) ≤
        ∑ wb ∈ T ×ˢ (Finset.univ : Finset (Fin B)), ((Bad wb.1 wb.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : (∑ wb ∈ T ×ˢ (Finset.univ : Finset (Fin B)), ((Bad wb.1 wb.2).card : ℝ)) =
        (T.card : ℝ) * (B : ℝ) * ((1 : ℝ) - 1 / (B : ℝ)) ^ D * (Fintype.card (Ω → Fin B) : ℝ) := by
      have hcongr : ∀ wb ∈ T ×ˢ (Finset.univ : Finset (Fin B)),
          ((Bad wb.1 wb.2).card : ℝ) =
            (Fintype.card (Ω → Fin B) : ℝ) * ((1 : ℝ) - 1 / (B : ℝ)) ^ D :=
        fun wb hwb => hbad_card wb.1 (Finset.mem_product.1 hwb).1 wb.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_product,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    have htot_pos : (0 : ℝ) < (Fintype.card (Ω → Fin B) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hlt := mul_lt_mul_of_pos_right hsmall htot_pos
    rw [one_mul] at hlt
    linarith
  have hlt_nat : AllBad.card < (Finset.univ : Finset (Ω → Fin B)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hAllBad_lt
  have hne : ((Finset.univ : Finset (Ω → Fin B)) \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Ω → Fin B)) ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.1 hemp
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt_nat
  rcases hne with ⟨φ, hφ⟩
  rw [Finset.mem_sdiff] at hφ
  refine ⟨φ, fun w hw b => ?_⟩
  by_contra hno
  push_neg at hno
  apply hφ.2
  exact Finset.mem_biUnion.2 ⟨(w, b), Finset.mem_product.2 ⟨hw, Finset.mem_univ b⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ φ, hno⟩⟩

set_option maxHeartbeats 800000 in
/-- **Fixed-`n` Zero-Error Achievability** for `hashMaskDMBC H b₁ b₂` (§6.2):
for every `n ≥ 1`,
`((b₁ + b₂) : ℝ) + log₂ (H.qA * H.qB) + (1 / n) * log₂ (boolVal H n) ≤ SumCapacity (hashMaskDMBC H b₁ b₂)`. -/
theorem hashMaskDMBC_sumCapacity_ge_level (H : BoolFreeGame) [Nonempty (WinQuad H)]
    (b₁ b₂ n : ℕ) (hn : 0 < n) :
    ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) +
      (1 / (n : ℝ)) * Real.logb 2 (boolVal H n) ≤ SumCapacity (hashMaskDMBC H b₁ b₂) := by
  haveI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  haveI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  haveI : Nonempty (HMInput H b₁ b₂) := ⟨(Classical.arbitrary _, 0, 0)⟩
  let W := hashMaskDMBC H b₁ b₂
  -- Take maximizing whole-word tables `(fA, fB)` achieving `maxGoodCard H n`.
  obtain ⟨fA, fB, hfmax⟩ := exists_table_eq_maxGoodCard H n
  let U := (Fin n → Fin H.qA) × (Fin n → Pad b₁)
  let V := (Fin n → Fin H.qB) × (Fin n → Pad b₂)
  let E : Finset (U × V) := Finset.univ.filter (fun uv : U × V =>
    ∀ i : Fin n, H.pred (uv.1.1 i) (uv.2.1 i) (fA uv.1.1 i) (fB uv.2.1 i) = true)
  -- Exact edge count `|E| = maxGoodCard H n * 2^(n * (b₁ + b₂)) > 0`.
  have hE_card : E.card = maxGoodCard H n * 2 ^ (n * (b₁ + b₂)) := by
    let Qwin := Finset.univ.filter (fun q : (Fin n → Fin H.qA) × (Fin n → Fin H.qB) =>
      ∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true)
    have hbij : E.card =
        (Qwin ×ˢ ((Finset.univ : Finset (Fin n → Pad b₁)) ×ˢ (Finset.univ : Finset (Fin n → Pad b₂)))).card := by
      refine Finset.card_bij (fun uv _ => ((uv.1.1, uv.2.1), (uv.1.2, uv.2.2))) ?_ ?_ ?_
      · intro uv huv
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        simp [Qwin, huv]
      · intro uv₁ _ uv₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases uv₁ with ⟨⟨q1, p1⟩, ⟨r1, s1⟩⟩
        rcases uv₂ with ⟨⟨q2, p2⟩, ⟨r2, s2⟩⟩
        simp only [Prod.mk.injEq] at heq
        simp [heq]
      · intro qp hqp
        simp only [Finset.mem_product, Qwin, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hqp
        exact ⟨((qp.1.1, qp.2.1), (qp.1.2, qp.2.2)), by simp [E, hqp], rfl⟩
    rw [hbij]
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm b₁ n, mul_comm b₂ n, ← mul_add]
    change tableWinCount H n fA fB * 2 ^ (n * (b₁ + b₂)) = _
    rw [hfmax]
  have hE_pos : 0 < E.card := by
    rw [hE_card]
    exact Nat.mul_pos (maxGoodCard_pos_of_nonempty H n) (by positivity)
  have hE_r : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hE_pos
  -- Superletter encoder & zero-error decoders on `n` uses of `W`.
  let superEnc : ∀ uv : U × V, uv ∈ E → (Fin n → HMInput H b₁ b₂) := fun uv huv i =>
    (⟨((uv.1.1 i, uv.2.1 i), (fA uv.1.1 i, fB uv.2.1 i)),
      (Finset.mem_filter.1 huv).2 i⟩, (uv.1.2 i, uv.2.2 i))
  let superDecY : (Fin n → HMOutY H b₁) → U := fun y =>
    (fun i => (y i).1, fun i => (y i).2.2 - (y i).2.1 (fA (fun j => (y j).1) i))
  let superDecZ : (Fin n → HMOutZ H b₂) → V := fun z =>
    (fun i => (z i).1, fun i => (z i).2.2 - (z i).2.1 (fB (fun j => (z j).1) i))
  have hsuperY : ∀ (uv : U × V) (huv : uv ∈ E) (y : Fin n → HMOutY H b₁),
      0 < W.probYWord (superEnc uv huv) y → superDecY y = uv.1 := by
    intro uv huv y hpos
    have hcoord : ∀ i : Fin n,
        (y i).1 = uv.1.1 i ∧ (y i).2.2 = uv.1.2 i + (y i).2.1 (fA uv.1.1 i) := by
      intro i
      by_contra hbad
      have hzero : W.probY (superEnc uv huv i) (y i) = 0 := by
        simp [W, DMBC.probY, hashMaskDMBC, superEnc, WinQuad.qA, WinQuad.aA, hbad]
      have hprod0 : W.probYWord (superEnc uv huv) y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      linarith
    have hq : (fun j => (y j).1) = uv.1.1 := funext (fun j => (hcoord j).1)
    apply Prod.ext
    · exact hq
    · funext i
      dsimp only [superDecY]
      rw [hq, (hcoord i).2]
      abel
  have hsuperZ : ∀ (uv : U × V) (huv : uv ∈ E) (z : Fin n → HMOutZ H b₂),
      0 < W.probZWord (superEnc uv huv) z → superDecZ z = uv.2 := by
    intro uv huv z hpos
    have hcoord : ∀ i : Fin n,
        (z i).1 = uv.2.1 i ∧ (z i).2.2 = uv.2.2 i + (z i).2.1 (fB uv.2.1 i) := by
      intro i
      by_contra hbad
      have hzero : W.probZ (superEnc uv huv i) (z i) = 0 := by
        simp [W, DMBC.probZ, hashMaskDMBC, superEnc, WinQuad.qB, WinQuad.aB, hbad]
      have hprod0 : W.probZWord (superEnc uv huv) z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      linarith
    have hq : (fun j => (z j).1) = uv.2.1 := funext (fun j => (hcoord j).1)
    apply Prod.ext
    · exact hq
    · funext i
      dsimp only [superDecZ]
      rw [hq, (hcoord i).2]
      abel
  -- Left support `U0`, neighborhoods `N u`, degrees `d u`, and uniform-edge left marginal `pU`.
  let U0 : Finset U := E.image Prod.fst
  let N : U → Finset V := fun u => (E.filter (fun uv => uv.1 = u)).image Prod.snd
  let d : U → ℕ := fun u => (N u).card
  have hd_eq : ∀ u : U, d u = (E.filter (fun uv => uv.1 = u)).card := by
    intro u
    dsimp only [d, N]
    refine Finset.card_image_of_injOn ?_
    intro uv₁ h₁ uv₂ h₂ heq
    have h1 := (Finset.mem_filter.1 h₁).2
    have h2 := (Finset.mem_filter.1 h₂).2
    exact Prod.ext (h1.trans h2.symm) heq
  have hd_pos : ∀ u ∈ U0, 0 < d u := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨uv, huv, rfl⟩
    rw [hd_eq]
    exact Finset.card_pos.2 ⟨uv, Finset.mem_filter.2 ⟨huv, rfl⟩⟩
  have hd_zero : ∀ u, u ∉ U0 → d u = 0 := by
    intro u hu
    rw [hd_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro uv huv heq
    exact hu (Finset.mem_image.2 ⟨uv, huv, heq⟩)
  have hd_sum : ∑ u ∈ U0, d u = E.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := U0)
      (fun uv huv => Finset.mem_image.2 ⟨uv, huv, rfl⟩)
    rw [hfib]
    apply Finset.sum_congr rfl; intro u _
    exact hd_eq u
  let pU : FinDist U :=
    { p := fun u => (d u : ℝ) / (E.card : ℝ)
      nonneg := fun u => by positivity
      sum_eq_one := by
        rw [← Finset.sum_div]
        have hsub : (∑ u : U, (d u : ℝ)) = ∑ u ∈ U0, (d u : ℝ) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ U0)
          intro u _ hu; simp [hd_zero u hu]
        rw [hsub]
        have hsum_r : (∑ u ∈ U0, (d u : ℝ)) = (E.card : ℝ) := by exact_mod_cast hd_sum
        rw [hsum_r, div_self hE_r.ne'] }
  -- Target rate pair `(RU / n, RV / n)`.
  let RU : ℝ := K2.BoolAndTransfer.H pU
  let RV : ℝ := Real.logb 2 (E.card : ℝ) - K2.BoolAndTransfer.H pU
  have hRU_nn : 0 ≤ RU := H_nonneg pU
  have hRV_eq : RV = (1 / (E.card : ℝ)) * ∑ u ∈ U0, (d u : ℝ) * Real.logb 2 (d u : ℝ) := by
    dsimp only [RV, K2.BoolAndTransfer.H, hTerm]
    have hsub : (∑ u : U, -(pU.p u * Real.logb 2 (pU.p u))) =
        ∑ u ∈ U0, -(pU.p u * Real.logb 2 (pU.p u)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ U0)
      intro u _ hu; simp [pU, hd_zero u hu]
    rw [hsub]
    have hterm : ∀ u ∈ U0,
        -(pU.p u * Real.logb 2 (pU.p u)) =
          ((d u : ℝ) / (E.card : ℝ)) * Real.logb 2 (E.card : ℝ) -
          (1 / (E.card : ℝ)) * ((d u : ℝ) * Real.logb 2 (d u : ℝ)) := by
      intro u hu
      have hdu : (0 : ℝ) < (d u : ℝ) := Nat.cast_pos.2 (hd_pos u hu)
      dsimp only [pU]
      rw [Real.logb_div hdu.ne' hE_r.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div]
    have hsum_r : (∑ u ∈ U0, (d u : ℝ)) = (E.card : ℝ) := by exact_mod_cast hd_sum
    rw [hsum_r, div_self hE_r.ne', one_mul]
    ring
  have hRV_nn : 0 ≤ RV := by
    rw [hRV_eq]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => mul_nonneg (Nat.cast_nonneg _) ?_)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hd_pos u hu)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  -- Prove `InCapacityRegion W (RU / n, RV / n)` via `inCapacityRegion_of_step` with `j₀ = E.card * n`.
  have hach : InCapacityRegion W (RU / (n : ℝ), RV / (n : ℝ)) := by
    apply inCapacityRegion_of_step W (RU / (n : ℝ), RV / (n : ℝ))
      (div_nonneg hRU_nn hn_r.le) (div_nonneg hRV_nn hn_r.le) (E.card * n) (Nat.mul_pos hE_pos hn)
    intro ε hε
    let δ : ℝ := (n : ℝ) * ε / 2
    have hδ : 0 < δ := by positivity
    let q : ℝ := (2 : ℝ) ^ δ
    have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) hδ
    let η : ℝ := q - 1
    have hη : 0 < η := sub_pos.2 hq_gt1
    let Clog : ℝ := Real.log ((Fintype.card U * Fintype.card V : ℝ) + 1) + 1
    have hClog_pos : 0 < Clog := by
      have : (0 : ℝ) ≤ Real.log ((Fintype.card U * Fintype.card V : ℝ) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Fintype.card U * Fintype.card V : ℝ) by positivity])
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- Choose threshold `M₀` large enough for both rate-1 error, rate-2 error, and bin-map existence.
    let Lreq1 : ℕ := Nat.ceil ((4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2) + 1
    let Lreq2 : ℕ := Nat.ceil (2 / ((n : ℝ) * ε)) + 1
    let Lreq3 : ℕ := Nat.ceil (2 * Clog / η ^ 2) + 2
    let M₀ : ℕ := max (max Lreq1 Lreq2) Lreq3
    refine ⟨M₀, fun m hm hm_pos => ?_⟩
    let L : ℕ := m * E.card
    have hL_pos : 0 < L := Nat.mul_pos hm_pos hE_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
    have hm_le_L : m ≤ L := Nat.le_mul_of_pos_right m hE_pos
    have hL_ge1 : Lreq1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hm.trans hm_le_L)
    have hL_ge2 : Lreq2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hm.trans hm_le_L)
    have hL_ge3 : Lreq3 ≤ L := le_trans (le_max_right _ _) (hm.trans hm_le_L)
    -- Target multiplicities `cstar u = m * d u`.
    let cstar : U → ℕ := fun u => m * d u
    have hcstar_sum : ∑ u ∈ U0, cstar u = L := by
      dsimp only [cstar, L]
      rw [← Finset.mul_sum, hd_sum]
    have hcstar_zero : ∀ u, u ∉ U0 → cstar u = 0 := fun u hu => by simp [cstar, hd_zero u hu]
    let Tm : Finset (Fin L → U) := Finset.univ.filter (fun w : Fin L → U =>
      (∀ i : Fin L, w i ∈ U0) ∧ ∀ u ∈ U0, (Finset.univ.filter (fun i : Fin L => w i = u)).card = cstar u)
    -- Lower bound on `|Tm|` from `card_typeClass_ge_pow_entropy`.
    have hTm_lower : (2 : ℝ) ^ ((L : ℝ) * RU) / ((L + 1 : ℕ) : ℝ) ^ U0.card ≤ (Tm.card : ℝ) := by
      have hbase := card_typeClass_ge_pow_entropy U0 cstar L hL_pos hcstar_sum hcstar_zero
      dsimp only at hbase
      refine le_trans (le_of_eq ?_) (le_trans hbase (le_of_eq ?_))
      · congr 1; congr 1; congr 1
        dsimp only [RU]
        unfold K2.BoolAndTransfer.H
        apply Finset.sum_congr rfl
        intro u _
        congr 1
        simp only [cstar, L, pU, Nat.cast_mul]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
        field_simp [hm_ne]
      · congr 1
        congr 1
        ext w
        simp [Tm]
    have hTm_pos : 0 < Tm.card := by
      have hpos : (0 : ℝ) < (Tm.card : ℝ) :=
        lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)) hTm_lower
      exact_mod_cast hpos
    -- Neighbor sets `Nb w` for `w ∈ Tm` all have exact size `D_L = ∏_{u ∈ U0} d(u)^{m * d(u)}`.
    let Nb : (Fin L → U) → Finset (Fin L → V) := fun w => Fintype.piFinset (fun i : Fin L => N (w i))
    let DL : ℕ := ∏ u ∈ U0, (d u) ^ (cstar u)
    have hDL_pos : 0 < DL := Finset.prod_pos (fun u hu => pow_pos (hd_pos u hu) _)
    have hDL_r : (0 : ℝ) < (DL : ℝ) := Nat.cast_pos.2 hDL_pos
    have hNb_card : ∀ w ∈ Tm, (Nb w).card = DL := by
      intro w hw
      simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      dsimp only [Nb, DL]
      rw [Fintype.card_piFinset]
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin L)))
        (t := U0) (g := w) (fun i _ => hw.1 i) (fun i => d (w i))
      rw [← hfib]
      apply Finset.prod_congr rfl; intro u hu
      have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin L => w i = u), d (w i)) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin L => w i = u), d u :=
        Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])
      rw [hcongr, Finset.prod_const, hw.2 u hu]
    have hlogDL : Real.logb 2 (DL : ℝ) = (L : ℝ) * RV := by
      dsimp only [DL]
      rw [Nat.cast_prod,
        Real.logb_prod U0 _ (fun u hu => (Nat.cast_pos.2 (pow_pos (hd_pos u hu) _)).ne')]
      have hterm : ∀ u ∈ U0, Real.logb 2 ((d u ^ cstar u : ℕ) : ℝ) =
          (m : ℝ) * ((d u : ℝ) * Real.logb 2 (d u : ℝ)) := by
        intro u _
        rw [Nat.cast_pow, Real.logb_pow]
        simp only [cstar, Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hRV_eq]
      dsimp only [L]
      push_cast
      field_simp [hE_r.ne']
    -- Bin count `BL = max 1 ⌊DL / 2^{L δ}⌋`.
    let BL : ℕ := max 1 (Nat.floor ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)))
    have hBL_pos : 0 < BL := lt_of_lt_of_le (by omega) (le_max_left _ _)
    -- Existence of a good bin map `φ : (Fin L → V) → Fin BL`.
    have hgood : ∃ φ : (Fin L → V) → Fin BL, ∀ w ∈ Tm, ∀ b : Fin BL, ∃ v ∈ Nb w, φ v = b := by
      by_cases hB2 : 2 ≤ BL
      · -- `BL = ⌊DL / 2^{L δ}⌋ ≥ 2`.
        have hBL_eq : BL = Nat.floor ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) := by
          dsimp only [BL] at hB2 ⊢
          omega
        have hBL_le_div : (BL : ℝ) ≤ (DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ) := by
          rw [hBL_eq]
          exact Nat.floor_le (div_nonneg hDL_r.le (Real.rpow_nonneg (by norm_num) _))
        have hratio : (2 : ℝ) ^ ((L : ℝ) * δ) ≤ (DL : ℝ) / (BL : ℝ) := by
          have hBL_r : (0 : ℝ) < (BL : ℝ) := Nat.cast_pos.2 hBL_pos
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((L : ℝ) * δ) := Real.rpow_pos_of_pos (by norm_num) _
          rw [le_div_iff₀ hBL_r]
          have := (le_div_iff₀ h2_pos).1 hBL_le_div
          linarith
        -- Apply `exists_good_bin_map`.
        refine exists_good_bin_map Tm Nb DL BL hNb_card hB2 ?_
        -- Bound `(1 - 1/BL)^DL ≤ exp(-DL / BL) ≤ exp(-2^{L δ})`.
        have hexp_bound : ((1 : ℝ) - 1 / (BL : ℝ)) ^ DL ≤ Real.exp (-((2 : ℝ) ^ ((L : ℝ) * δ))) := by
          have h1 : (1 : ℝ) - 1 / (BL : ℝ) ≤ Real.exp (-(1 / (BL : ℝ))) := by
            linarith [Real.add_one_le_exp (-(1 / (BL : ℝ)))]
          have h1nn : 0 ≤ (1 : ℝ) - 1 / (BL : ℝ) := by
            have : (1 : ℝ) ≤ (BL : ℝ) := by exact_mod_cast hBL_pos
            have : 1 / (BL : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.2 hBL_pos)]; exact this
            linarith
          calc ((1 : ℝ) - 1 / (BL : ℝ)) ^ DL
              ≤ (Real.exp (-(1 / (BL : ℝ)))) ^ DL := pow_le_pow_left₀ h1nn h1 DL
            _ = Real.exp (-((DL : ℝ) / (BL : ℝ))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-((2 : ℝ) ^ ((L : ℝ) * δ))) := Real.exp_le_exp.2 (by linarith)
        -- Bound `Tm.card * BL ≤ (|U| * |V|)^L`.
        have hTm_le : (Tm.card : ℝ) ≤ (Fintype.card U : ℝ) ^ L := by
          have : Tm.card ≤ Fintype.card (Fin L → U) := Finset.card_le_univ Tm
          rw [Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
        have hBL_le_V : (BL : ℝ) ≤ (Fintype.card V : ℝ) ^ L := by
          have h1 : (BL : ℝ) ≤ (DL : ℝ) := by
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * δ) :=
              Real.one_le_rpow (by norm_num) (mul_nonneg hL_r.le hδ.le)
            exact hBL_le_div.trans (div_le_self hDL_r.le h2ge1)
          have hDL_le : (DL : ℝ) ≤ (Fintype.card V : ℝ) ^ L := by
            rcases Finset.card_pos.1 hTm_pos with ⟨w0, hw0⟩
            have h2 : DL = (Nb w0).card := (hNb_card w0 hw0).symm
            have h3 : (Nb w0).card ≤ Fintype.card (Fin L → V) := Finset.card_le_univ _
            rw [h2]
            rw [Fintype.card_fun, Fintype.card_fin] at h3
            exact_mod_cast h3
          exact h1.trans hDL_le
        -- Show `(L : ℝ) * Clog < (2 : ℝ) ^ ((L : ℝ) * δ)` via `quad_le_one_add_pow`.
        have hgrow : (L : ℝ) * Clog < (2 : ℝ) ^ ((L : ℝ) * δ) := by
          have h2eq : (2 : ℝ) ^ ((L : ℝ) * δ) = (1 + η) ^ L := by
            have : (1 + η) = (2 : ℝ) ^ δ := by dsimp [η, q]; ring
            rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
          rw [h2eq]
          have hq := quad_le_one_add_pow hη.le L
          have hL_big : 2 * Clog / η ^ 2 < ((L : ℝ) - 1) := by
            have h1 : (2 * Clog / η ^ 2 : ℝ) ≤ (Nat.ceil (2 * Clog / η ^ 2) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (2 * Clog / η ^ 2) : ℝ) + 2 ≤ (L : ℝ) := by
              exact_mod_cast hL_ge3
            linarith
          have hC_lt : Clog < ((L : ℝ) - 1) / 2 * η ^ 2 := by
            have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
            have h1 := (div_lt_iff₀ hη2).1 hL_big
            linarith
          have hmul := mul_lt_mul_of_pos_left hC_lt hL_r
          linarith
        have hUV_lt : ((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ L <
            Real.exp ((2 : ℝ) ^ ((L : ℝ) * δ)) := by
          have hbase_le : (Fintype.card U : ℝ) * (Fintype.card V : ℝ) <
              (Fintype.card U * Fintype.card V : ℝ) + 1 := by linarith
          have hlog_lt : (L : ℝ) * Real.log ((Fintype.card U * Fintype.card V : ℝ) + 1) <
              (2 : ℝ) ^ ((L : ℝ) * δ) := by
            have : Real.log ((Fintype.card U * Fintype.card V : ℝ) + 1) < Clog := by
              dsimp [Clog]; linarith
            exact lt_trans (mul_lt_mul_of_pos_left this hL_r) hgrow
          have hpos1 : (0 : ℝ) < (Fintype.card U * Fintype.card V : ℝ) + 1 := by positivity
          calc ((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ L
              ≤ ((Fintype.card U * Fintype.card V : ℝ) + 1) ^ L :=
                pow_le_pow_left₀ (by positivity) hbase_le.le L
            _ = Real.exp ((L : ℝ) * Real.log ((Fintype.card U * Fintype.card V : ℝ) + 1)) := by
                rw [Real.exp_nat_mul, Real.exp_log hpos1]
            _ < Real.exp ((2 : ℝ) ^ ((L : ℝ) * δ)) := Real.exp_lt_exp.2 hlog_lt
        have hprod_le : (Tm.card : ℝ) * (BL : ℝ) ≤ ((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ L := by
          rw [mul_pow]
          exact mul_le_mul hTm_le hBL_le_V (by positivity) (by positivity)
        have hsub_nn : 0 ≤ (1 : ℝ) - 1 / (BL : ℝ) := by
          rw [sub_nonneg, div_le_one (Nat.cast_pos.2 hBL_pos)]
          exact_mod_cast hBL_pos
        calc (Tm.card : ℝ) * (BL : ℝ) * ((1 : ℝ) - 1 / (BL : ℝ)) ^ DL
            ≤ ((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ L *
                Real.exp (-((2 : ℝ) ^ ((L : ℝ) * δ))) :=
              mul_le_mul hprod_le hexp_bound (pow_nonneg hsub_nn DL) (by positivity)
          _ < Real.exp ((2 : ℝ) ^ ((L : ℝ) * δ)) * Real.exp (-((2 : ℝ) ^ ((L : ℝ) * δ))) :=
              mul_lt_mul_of_pos_right hUV_lt (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      · -- `BL = 1`: trivial constant bin map hits bin 0 because every `Nb w` has `DL ≥ 1` elements.
        have hBL1 : BL = 1 := by omega
        refine ⟨fun _ => ⟨0, hBL_pos⟩, fun w hw b => ?_⟩
        have hne : (Nb w).Nonempty := Finset.card_pos.1 (by rw [hNb_card w hw]; exact hDL_pos)
        rcases hne with ⟨v, hv⟩
        exact ⟨v, hv, Fin.ext (by omega)⟩
    rcases hgood with ⟨φ, hφ⟩
    -- Build the zero-error deterministic code of length `m * (E.card * n) = L * n`.
    let eA : Fin Tm.card ≃ Tm := Tm.equivFin.symm
    let eLen : Fin L × Fin n ≃ Fin (m * (E.card * n)) :=
      finProdFinEquiv.trans (finCongr (by dsimp [L]; ring))
    have hchooseV : ∀ (a : Fin Tm.card) (b : Fin BL),
        ∃ v ∈ Nb (eA a).1, φ v = b :=
      fun a b => hφ (eA a).1 (eA a).2 b
    let pickV : Fin Tm.card → Fin BL → (Fin L → V) :=
      fun a b => Classical.choose (hchooseV a b)
    have hpickV_mem : ∀ a b, pickV a b ∈ Nb (eA a).1 :=
      fun a b => (Classical.choose_spec (hchooseV a b)).1
    have hpickV_bin : ∀ a b, φ (pickV a b) = b :=
      fun a b => (Classical.choose_spec (hchooseV a b)).2
    have hpick_edge : ∀ a b (r : Fin L), ((eA a).1 r, pickV a b r) ∈ E := by
      intro a b r
      have hmem := Fintype.mem_piFinset.1 (hpickV_mem a b) r
      rcases Finset.mem_image.1 hmem with ⟨uv, huv, huv2⟩
      have huv1 := (Finset.mem_filter.1 huv).2
      have heq : uv = ((eA a).1 r, pickV a b r) := Prod.ext huv1 huv2
      exact heq ▸ (Finset.mem_filter.1 huv).1
    let C : Code W (m * (E.card * n)) Tm.card BL :=
      { enc := fun a b idx =>
          let ri := eLen.symm idx
          superEnc ((eA a).1 ri.1, pickV a b ri.1) (hpick_edge a b ri.1) ri.2
        decY := fun y =>
          let w' : Fin L → U := fun r => superDecY (fun i => y (eLen (r, i)))
          if hw' : w' ∈ Tm then eA.symm ⟨w', hw'⟩ else ⟨0, hTm_pos⟩
        decZ := fun z =>
          φ (fun r => superDecZ (fun i => z (eLen (r, i)))) }
    -- Verify zero error on both arms!
    have herr0 : C.avgJointError = 0 := by
      apply C.avgJointError_eq_zero_of_zero_error hTm_pos hBL_pos
      · intro ⟨a, b⟩ y hpos
        have hw'_eq : (fun r : Fin L => superDecY (fun i => y (eLen (r, i)))) = (eA a).1 := by
          funext r
          apply hsuperY ((eA a).1 r, pickV a b r) (hpick_edge a b r)
          -- Positive probability of the whole word implies positive probability of block `r`.
          unfold DMBC.probYWord at hpos ⊢
          apply Finset.prod_pos; intro i _
          by_contra hle
          have h0 : W.probY (C.enc a b (eLen (r, i))) (y (eLen (r, i))) = 0 := by
            have hnn := W.probY_nonneg (C.enc a b (eLen (r, i))) (y (eLen (r, i)))
            have henc : C.enc a b (eLen (r, i)) =
                superEnc ((eA a).1 r, pickV a b r) (hpick_edge a b r) i := by
              simp [C]
            rw [henc] at hnn ⊢
            linarith
          have hprod0 : (∏ idx : Fin (m * (E.card * n)), W.probY (C.enc a b idx) (y idx)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (eLen (r, i))) h0
          linarith
        dsimp only [C]
        rw [dif_pos (hw'_eq ▸ (eA a).2)]
        have hsub : (⟨fun r => superDecY (fun i => y (eLen (r, i))), hw'_eq ▸ (eA a).2⟩ : Tm) = eA a :=
          Subtype.ext hw'_eq
        rw [hsub, Equiv.symm_apply_apply]
      · intro ⟨a, b⟩ z hpos
        have hv'_eq : (fun r : Fin L => superDecZ (fun i => z (eLen (r, i)))) = pickV a b := by
          funext r
          apply hsuperZ ((eA a).1 r, pickV a b r) (hpick_edge a b r)
          unfold DMBC.probZWord at hpos ⊢
          apply Finset.prod_pos; intro i _
          by_contra hle
          have h0 : W.probZ (C.enc a b (eLen (r, i))) (z (eLen (r, i))) = 0 := by
            have hnn := W.probZ_nonneg (C.enc a b (eLen (r, i))) (z (eLen (r, i)))
            have henc : C.enc a b (eLen (r, i)) =
                superEnc ((eA a).1 r, pickV a b r) (hpick_edge a b r) i := by
              simp [C]
            rw [henc] at hnn ⊢
            linarith
          have hprod0 : (∏ idx : Fin (m * (E.card * n)), W.probZ (C.enc a b idx) (z idx)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (eLen (r, i))) h0
          linarith
        dsimp only [C]
        rw [hv'_eq, hpickV_bin]
    -- Verify both rate lower bounds!
    have hlen_eq : ((m * (E.card * n) : ℕ) : ℝ) = (L : ℝ) * (n : ℝ) := by
      dsimp [L]; push_cast; ring
    refine ⟨Tm.card, BL, C, hTm_pos, hBL_pos, ?_, ?_, by linarith⟩
    · -- Rate 1: `log₂ |Tm| / (L * n) ≥ RU / n - ε`.
      rw [hlen_eq]
      have hlogTm : (L : ℝ) * RU - (U0.card : ℝ) * Real.logb 2 ((L + 1 : ℕ) : ℝ) ≤
          Real.logb 2 (Tm.card : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)) hTm_lower
        rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at h1
        exact h1
      -- Elementary bound `log₂ (L + 1) ≤ (4 / ln 2) * √L`.
      have hlog_sqrt : Real.logb 2 ((L + 1 : ℕ) : ℝ) ≤ (4 / Real.log 2) * Real.sqrt (L : ℝ) := by
        rw [Real.logb]
        have hLp1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        have hsq_pos : (0 : ℝ) < Real.sqrt ((L + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hLp1_pos
        have hlog1 : Real.log ((L + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((L + 1 : ℕ) : ℝ)) := by
          have := Real.log_pow (Real.sqrt ((L + 1 : ℕ) : ℝ)) 2
          rw [Real.sq_sqrt hLp1_pos.le] at this
          simpa using this
        have hlog2_le : Real.log (Real.sqrt ((L + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hsq_pos]
        have hsqrt_le : Real.sqrt ((L + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
          have h1 : ((L + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
            have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
            push_cast; linarith
          calc Real.sqrt ((L + 1 : ℕ) : ℝ)
              ≤ Real.sqrt (4 * (L : ℝ)) := Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt (L : ℝ) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
                norm_num
        have hnum : Real.log ((L + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (L : ℝ) := by linarith
        calc Real.log ((L + 1 : ℕ) : ℝ) / Real.log 2
            ≤ (4 * Real.sqrt (L : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hnum hlog2.le
          _ = (4 / Real.log 2) * Real.sqrt (L : ℝ) := by ring
      -- Show `(U0.card : ℝ) * log₂ (L + 1) / (L * n) ≤ ε`.
      have herr1 : (U0.card : ℝ) * Real.logb 2 ((L + 1 : ℕ) : ℝ) / ((L : ℝ) * (n : ℝ)) ≤ ε := by
        have hsqL : 4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε)) ≤ Real.sqrt (L : ℝ) := by
          have h1 : (4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2 ≤ (L : ℝ) := by
            have ha : (4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2 ≤
                (Nat.ceil ((4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2) : ℝ) :=
              Nat.le_ceil _
            have hb : (Nat.ceil ((4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2) : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast (Nat.le_succ _).trans hL_ge1
            linarith
          have hnn : 0 ≤ 4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε)) := by positivity
          calc 4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))
              = Real.sqrt ((4 * (U0.card : ℝ) / (Real.log 2 * ((n : ℝ) * ε))) ^ 2) :=
                (Real.sqrt_sq hnn).symm
            _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt h1
        have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL_r
        have hbound1 : (U0.card : ℝ) * ((4 / Real.log 2) * Real.sqrt (L : ℝ)) ≤
            ε * ((L : ℝ) * (n : ℝ)) := by
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < Real.log 2 * ((n : ℝ) * ε))).1 hsqL
          have hmul2 := mul_le_mul_of_nonneg_right hmul hsqL_pos.le
          have hr_eq : Real.sqrt (L : ℝ) * (Real.log 2 * ((n : ℝ) * ε)) * Real.sqrt (L : ℝ) =
              Real.log 2 * ((n : ℝ) * ε) * (L : ℝ) := by
            rw [mul_right_comm, Real.mul_self_sqrt hL_r.le]; ring
          rw [hr_eq] at hmul2
          have hstep := div_le_div_of_nonneg_right hmul2 hlog2.le
          have hl : 4 * (U0.card : ℝ) * Real.sqrt (L : ℝ) / Real.log 2 =
              (U0.card : ℝ) * ((4 / Real.log 2) * Real.sqrt (L : ℝ)) := by ring
          have hr : Real.log 2 * ((n : ℝ) * ε) * (L : ℝ) / Real.log 2 = ε * ((L : ℝ) * (n : ℝ)) := by
            field_simp [hlog2.ne']
          linarith
        rw [div_le_iff₀ (mul_pos hL_r hn_r)]
        calc (U0.card : ℝ) * Real.logb 2 ((L + 1 : ℕ) : ℝ)
            ≤ (U0.card : ℝ) * ((4 / Real.log 2) * Real.sqrt (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_sqrt (Nat.cast_nonneg _)
          _ ≤ ε * ((L : ℝ) * (n : ℝ)) := hbound1
      have hdiv := div_le_div_of_nonneg_right hlogTm (mul_pos hL_r hn_r).le
      have hlhs : ((L : ℝ) * RU - (U0.card : ℝ) * Real.logb 2 ((L + 1 : ℕ) : ℝ)) / ((L : ℝ) * (n : ℝ)) =
          RU / (n : ℝ) - (U0.card : ℝ) * Real.logb 2 ((L + 1 : ℕ) : ℝ) / ((L : ℝ) * (n : ℝ)) := by
        field_simp [hL_r.ne', hn_r.ne']
      linarith
    · -- Rate 2: `log₂ BL / (L * n) ≥ RV / n - ε`.
      rw [hlen_eq]
      -- In BOTH cases `BL = 1` and `BL ≥ 2`, `(DL / 2^{L δ}) / 2 ≤ BL`!
      have hBL_half : ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) / 2 ≤ (BL : ℝ) := by
        by_cases hfl : Nat.floor ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) ≤ 1
        · have hlt2 : (DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ) < 2 := by
            have := Nat.lt_floor_add_one ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ))
            have hle1 : (Nat.floor ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) : ℝ) ≤ 1 := by exact_mod_cast hfl
            linarith
          have hBL1 : (1 : ℝ) ≤ (BL : ℝ) := by exact_mod_cast hBL_pos
          linarith
        · push_neg at hfl
          have hBL_eq : BL = Nat.floor ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) := by
            dsimp [BL]; omega
          have hlt := Nat.lt_floor_add_one ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ))
          have hBL2 : (2 : ℝ) ≤ (BL : ℝ) := by exact_mod_cast (by omega : 2 ≤ BL)
          rw [← hBL_eq] at hlt
          linarith
      have hlogBL : (L : ℝ) * RV - (L : ℝ) * δ - 1 ≤ Real.logb 2 (BL : ℝ) := by
        have hpos : (0 : ℝ) < ((DL : ℝ) / (2 : ℝ) ^ ((L : ℝ) * δ)) / 2 :=
          div_pos (div_pos hDL_r (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hBL_half
        rw [Real.logb_div (div_pos hDL_r (Real.rpow_pos_of_pos (by norm_num) _)).ne' (by norm_num),
          Real.logb_div hDL_r.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_self_eq_one (by norm_num), hlogDL] at h1
        exact h1
      have hinvL : 1 / ((L : ℝ) * (n : ℝ)) ≤ ε / 2 := by
        have h1 : 2 / ((n : ℝ) * ε) ≤ (L : ℝ) := by
          have ha : 2 / ((n : ℝ) * ε) ≤ (Nat.ceil (2 / ((n : ℝ) * ε)) : ℝ) := Nat.le_ceil _
          have hb : (Nat.ceil (2 / ((n : ℝ) * ε)) : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (Nat.le_succ _).trans hL_ge2
          linarith
        rw [div_le_iff₀ (mul_pos hL_r hn_r)]
        have h2 := (div_le_iff₀ (mul_pos hn_r hε)).1 h1
        linarith
      have hdiv := div_le_div_of_nonneg_right hlogBL (mul_pos hL_r hn_r).le
      have hlhs : ((L : ℝ) * RV - (L : ℝ) * δ - 1) / ((L : ℝ) * (n : ℝ)) =
          RV / (n : ℝ) - ε / 2 - 1 / ((L : ℝ) * (n : ℝ)) := by
        dsimp [δ]; field_simp [hL_r.ne', hn_r.ne']
      linarith
  -- Conclude `SumCapacity W ≥ RU / n + RV / n = log₂ |E| / n`.
  have hle_sup := le_sumCapacity_of_achievable W (RU / (n : ℝ), RV / (n : ℝ)) hach
    (sumCapacity_bddAbove W)
  have hsum_eq : RU / (n : ℝ) + RV / (n : ℝ) =
      ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) +
        (1 / (n : ℝ)) * Real.logb 2 (boolVal H n) := by
    have h1 : RU / (n : ℝ) + RV / (n : ℝ) = Real.logb 2 (E.card : ℝ) / (n : ℝ) := by
      dsimp [RU, RV]; field_simp [hn_r.ne']; ring
    rw [h1, hE_card, Nat.cast_mul, maxGoodCard_eq_mul_boolVal]
    have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
    have hv_pos : 0 < boolVal H n := by
      have hmpos : (0 : ℝ) < (maxGoodCard H n : ℝ) :=
        Nat.cast_pos.2 (maxGoodCard_pos_of_nonempty H n)
      rw [maxGoodCard_eq_mul_boolVal] at hmpos
      exact (mul_pos_iff_of_pos_left (pow_pos hQpos n)).1 hmpos
    rw [Real.logb_mul (mul_pos (pow_pos hQpos n) hv_pos).ne' (by positivity),
      Real.logb_mul (pow_pos hQpos n).ne' hv_pos.ne',
      Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
    field_simp [hn_r.ne']
    push_cast
    ring
  linarith

/-- **Full Zero-Error Achievability Bound** (§6.2):
`((b₁ + b₂) : ℝ) + log₂ (H.qA * H.qB) + log₂ (boolRoot H) ≤ SumCapacity (hashMaskDMBC H b₁ b₂)`. -/
theorem hashMaskDMBC_sumCapacity_ge (H : BoolFreeGame) [Nonempty (WinQuad H)] (b₁ b₂ : ℕ) :
    ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) +
      Real.logb 2 (boolRoot H) ≤ SumCapacity (hashMaskDMBC H b₁ b₂) := by
  let P := ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ)
  have hC_ge : ∀ m : ℕ, (boolVal H (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (SumCapacity (hashMaskDMBC H b₁ b₂) - P) := by
    intro m
    have hlev := hashMaskDMBC_sumCapacity_ge_level H b₁ b₂ (m + 1) (Nat.succ_pos m)
    have hv_pos : 0 < boolVal H (m + 1) := by
      have hmpos : (0 : ℝ) < (maxGoodCard H (m + 1) : ℝ) :=
        Nat.cast_pos.2 (maxGoodCard_pos_of_nonempty H (m + 1))
      rw [maxGoodCard_eq_mul_boolVal] at hmpos
      have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
      exact (mul_pos_iff_of_pos_left (pow_pos hQpos (m + 1))).1 hmpos
    have hlog_le : Real.logb 2 ((boolVal H (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
        SumCapacity (hashMaskDMBC H b₁ b₂) - P := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hv_pos]
      dsimp only [P]; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hv_pos _)] at hpow
  have hroot_le : boolRoot H ≤ (2 : ℝ) ^ (SumCapacity (hashMaskDMBC H b₁ b₂) - P) := by
    unfold boolRoot ratRoot
    exact ciSup_le hC_ge
  have hroot_pos : 0 < boolRoot H := by
    have hv1 : 0 < boolVal H 1 := by
      have hmpos : (0 : ℝ) < (maxGoodCard H 1 : ℝ) :=
        Nat.cast_pos.2 (maxGoodCard_pos_of_nonempty H 1)
      rw [maxGoodCard_eq_mul_boolVal] at hmpos
      have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
      exact (mul_pos_iff_of_pos_left (pow_pos hQpos 1)).1 hmpos
    have hle1 := boolVal_le_pow_boolRoot H (by omega : 0 < 1)
    rw [pow_one] at hle1
    exact lt_of_lt_of_le hv1 hle1
  have hlog_root := Real.logb_le_logb_of_le (b := 2) (by norm_num) hroot_pos hroot_le
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_root
  dsimp only [P] at hlog_root
  linarith

end TypeBinningAchievability


end K2.BoolAndTransfer

end
