module

public import MIPRE.TailoredMIP
public import MIPRE.SubgroupTestValue

@[expose] public section

/-!
# A lossless rooted finite-action test

All words are read as products (rightmost letter first). A chart contains the ordered
subproducts of the distinct letters of one edge, including the sign flip `J`. The extra
multiplication checks make the chart closed under every letter of the edge. We test the
original controller at every chart point by conjugation, still using just one root.

This is the signed-coordinate compiler for the rooted finite-action test. On loops the two slots of
`consWord` use the same generators: repeated factors cancel on a passing chart. There is no
global commutation assumption on the input action. `sound` compares its uniform-root score
to a single synchronous strategy, with no factor depending on the number of constraints.
-/

namespace K2.FA

open SubgroupTestValue TailoredGameValue HaltingGameValue MIPRE.Tailored MIPRE.Tailored.Sofic

/-- Pointwise acceptance on the support, witnessed by one action with `σ.N_pos`. -/
def Perfect (T : SubgroupTestData) (σ : FiniteAction T.nGen) : Prop :=
  ∀ c ∈ T.challenges, 0 < c.1 → ∀ p, σ.Passes c.2.1 c.2.2 p

/-- The printed law is nonempty and uses neither of the out-of-range conventions
of `FiniteAction.letterPerm` and `FiniteAction.LitHolds`. -/
structure WellFormed (T : SubgroupTestData) : Prop where
  nGen_pos : 0 < T.nGen
  weight_pos : 0 < T.totalWeight
  in_range : ∀ c ∈ T.challenges,
    (∀ w ∈ c.2.1, ∀ l ∈ w, l.1 < T.nGen) ∧
    (∀ d ∈ c.2.2, ∀ l ∈ d, l.1 < c.2.1.length)

/-- The fixed-gap promise, with vertices sampled uniformly rather than orbits. -/
def HaltingReduction : Prop :=
  ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧
    ∀ c, 0 < (f c).nGen ∧ 0 < (f c).totalWeight ∧
      (HaltsOnEmptyInput c → ∃ σ, Perfect (f c) σ) ∧
      (¬HaltsOnEmptyInput c → ∀ σ, 1 / 2 ≤ 1 - (f c).value σ)

abbrev Test := List Word × List (List (ℕ × Bool))
abbrev Formula := List (List (Word × Bool))

def Holds {n : ℕ} (σ : FiniteAction n) (p : Fin σ.N) (F : Formula) : Prop :=
  ∃ c ∈ F, ∀ l ∈ c, decide (σ.InStab p l.1) = l.2

def queries (F : Formula) : List Word := F.flatMap fun c => c.map Prod.fst

def emit (F : Formula) : Test :=
  (queries F, F.map fun c => c.map fun l =>
    (@List.idxOf _ instBEqOfDecidableEq l.1 (queries F), l.2))

private theorem query_index {F : Formula} {c : List (Word × Bool)} {l : Word × Bool}
    (hc : c ∈ F) (hl : l ∈ c) : (queries F).idxOf l.1 < (queries F).length :=
  List.idxOf_lt_length_of_mem (List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩)

private theorem emit_indices (F : Formula) :
    ∀ d ∈ (emit F).2, ∀ l ∈ d, l.1 < (emit F).1.length := by
  simp only [emit, List.forall_mem_map]
  intro c hc l hl
  rw [← idxOf_word]
  exact query_index hc hl

theorem passes_emit {n : ℕ} (σ : FiniteAction n) (p : Fin σ.N) (F : Formula) :
    σ.Passes (emit F).1 (emit F).2 p ↔ Holds σ p F := by
  let K := queries F
  have hl : ∀ c ∈ F, ∀ l ∈ c, σ.LitHolds K p (K.idxOf l.1, l.2) ↔
      decide (σ.InStab p l.1) = l.2 := by
    intro c hc l hm
    have hi := query_index hc hm
    exact ⟨fun ⟨_, h⟩ => by simpa only [List.getElem_idxOf] using h,
      fun h => ⟨hi, by simpa only [List.getElem_idxOf] using h⟩⟩
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    refine ⟨c, hc, fun l h => (hl c hc l h).mp ?_⟩
    rw [idxOf_word]
    exact hp _ (List.mem_map_of_mem h)
  · rintro ⟨c, hc, hp⟩
    refine ⟨_, List.mem_map_of_mem hc, ?_⟩
    rw [List.forall_mem_map]
    intro l h
    rw [← idxOf_word]
    exact (hl c hc l h).mpr (hp l h)

def conjForm (F G : Formula) : Formula := F.flatMap fun c => G.map (c ++ ·)

theorem holds_conj {n : ℕ} (σ : FiniteAction n) (p : Fin σ.N) (F G : Formula) :
    Holds σ p (conjForm F G) ↔ Holds σ p F ∧ Holds σ p G := by
  constructor
  · rintro ⟨c, hc, hp⟩
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    rw [List.forall_mem_append] at hp
    exact ⟨⟨u, hu, hp.1⟩, v, hv, hp.2⟩
  · rintro ⟨⟨u, hu, hp⟩, ⟨v, hv, hq⟩⟩
    exact ⟨u ++ v, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩,
      List.forall_mem_append.mpr ⟨hp, hq⟩⟩

def translate (K : List Word) (u : Word) (l : ℕ × Bool) : Word × Bool :=
  if l.1 < K.length then (invW u ++ (K.getD l.1 [] ++ u), l.2) else ([], false)

def shifted (T : Test) (u : Word) : Formula :=
  T.2.map fun c => c.map (translate T.1 u)

def allShifted (T : Test) (U : List Word) : Formula :=
  U.foldr (fun u F => conjForm (shifted T u) F) [[]]

theorem holds_shifted {n : ℕ} (σ : FiniteAction n) (p : Fin σ.N) (T : Test) (u : Word) :
    Holds σ p (shifted T u) ↔ σ.Passes T.1 T.2 (σ.wordPerm u p) := by
  have hl (l : ℕ × Bool) : decide (σ.InStab p (translate T.1 u l).1) =
      (translate T.1 u l).2 ↔ σ.LitHolds T.1 (σ.wordPerm u p) l := by
    by_cases h : l.1 < T.1.length
    · simp only [translate, h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
        Option.getD_some, FiniteAction.InStab, wordPerm_append, wordPerm_invW',
        Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, FiniteAction.LitHolds]
      exact ⟨fun a => ⟨True.intro, a⟩, fun ⟨_, a⟩ => a⟩
    · simp [translate, h, FiniteAction.InStab, FiniteAction.LitHolds]
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, fun l h => (hl l).mp (hp _ (List.mem_map_of_mem h))⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨_, List.mem_map_of_mem hc, List.forall_mem_map.mpr fun l h => (hl l).mpr (hp l h)⟩

theorem holds_allShifted {n : ℕ} (σ : FiniteAction n) (p : Fin σ.N) (T : Test) (U : List Word) :
    Holds σ p (allShifted T U) ↔ ∀ u ∈ U, σ.Passes T.1 T.2 (σ.wordPerm u p) := by
  induction U with
  | nil => simp [allShifted, Holds]
  | cons u U ih =>
    change Holds σ p (conjForm (shifted T u) (allShifted T U)) ↔ _
    rw [holds_conj, holds_shifted, ih, List.forall_mem_cons]

/-! `triples L` enumerates `(f(a), f(b), f(a+b))` without performing free reduction. -/

abbrev Triple := Word × Word × Word

def chartStep (v : Word) (U : List Word) : List Word := U ++ U.map (v ++ ·)

def chart (L : List Word) : List Word := L.foldr chartStep [[]]

def extend (v : Word) (t : Triple) : List Triple :=
  [t, (v ++ t.1, t.2.1, v ++ t.2.2), (t.1, v ++ t.2.1, v ++ t.2.2),
    (v ++ t.1, v ++ t.2.1, t.2.2)]

def triples (L : List Word) : List Triple :=
  L.foldr (fun v ts => ts.flatMap (extend v)) [([], [], [])]

theorem mem_chart_cons {v u : Word} {L : List Word} :
    u ∈ chart (v :: L) ↔ u ∈ chart L ∨ ∃ w ∈ chart L, v ++ w = u :=
  List.mem_append.trans (or_congr Iff.rfl List.mem_map)

theorem nil_chart (L : List Word) : [] ∈ chart L := by
  induction L with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact mem_chart_cons.mpr (.inl ih)

theorem triple_of_mem {L : List Word} {u : Word} (hu : u ∈ chart L) :
    ([], u, u) ∈ triples L := by
  induction L generalizing u with
  | nil => simpa [chart, triples] using hu
  | cons v L ih =>
    rcases mem_chart_cons.mp hu with h | ⟨w, hw, rfl⟩
    · exact List.mem_flatMap.mpr ⟨_, ih h, List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_, ih hw, by simp [extend]⟩

theorem toggle {L : List Word} {v u : Word} (hv : v ∈ L) (hu : u ∈ chart L) :
    ∃ w ∈ chart L, (v, u, w) ∈ triples L := by
  induction L generalizing u with
  | nil => simp at hv
  | cons a L ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · rcases mem_chart_cons.mp hu with h | ⟨w, hw, rfl⟩
      · refine ⟨v ++ u, mem_chart_cons.mpr (.inr ⟨u, h, rfl⟩), ?_⟩
        exact List.mem_flatMap.mpr ⟨_, triple_of_mem h, by simp [extend]⟩
      · exact ⟨w, mem_chart_cons.mpr (.inl hw),
          List.mem_flatMap.mpr ⟨_, triple_of_mem hw, by simp [extend]⟩⟩
    · rcases mem_chart_cons.mp hu with h | ⟨w, hw, rfl⟩
      · obtain ⟨s, hs, ht⟩ := ih hv h
        exact ⟨s, mem_chart_cons.mpr (.inl hs), List.mem_flatMap.mpr ⟨_, ht, List.mem_cons_self⟩⟩
      · obtain ⟨s, hs, ht⟩ := ih hv hw
        exact ⟨a ++ s, mem_chart_cons.mpr (.inr ⟨s, hs, rfl⟩),
          List.mem_flatMap.mpr ⟨_, ht, by simp [extend]⟩⟩

def letters (q : Q) : List Word :=
  (wJ :: (varsAt q.1 q.2.1 ++ varsAt q.1 q.2.2)).dedup

def controller (q : Q) : Test :=
  (words q.1 q.2.1 q.2.2, clauses q.1 q.2.1 q.2.2)

def mulLit (t : Triple) : Word × Bool := (invW t.2.2 ++ (t.1 ++ t.2.1), true)

def edge (q : Q) : Test :=
  emit (conjForm [(triples (letters q)).map mulLit]
    (allShifted (controller q) (chart (letters q))))

/-- The ordered question grid with the game's integer weights, including its all-zero convention. -/
def compile (g : TailoredGameData) : SubgroupTestData where
  nGen := nGen g
  challenges := (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
    (qw g x y, edge (g, x, y))

variable {g : TailoredGameData}

theorem passes_edge (σ : FiniteAction (nGen g)) (p : Fin σ.N) (x y : ℕ) :
    σ.Passes (edge (g, x, y)).1 (edge (g, x, y)).2 p ↔
      (∀ t ∈ triples (letters (g, x, y)),
        σ.wordPerm t.1 (σ.wordPerm t.2.1 p) = σ.wordPerm t.2.2 p) ∧
      ∀ u ∈ chart (letters (g, x, y)),
        σ.Passes (words g x y) (clauses g x y) (σ.wordPerm u p) := by
  rw [edge, passes_emit, holds_conj, holds_allShifted]
  refine and_congr ?_ Iff.rfl
  simp only [Holds, List.mem_singleton, exists_eq_left, List.forall_mem_map, mulLit,
    decide_eq_true_eq, FiniteAction.InStab, wordPerm_append, wordPerm_invW',
    Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]

section Computability

open Primrec TailoredGameData

theorem primrec_queries : Primrec queries :=
  list_flatMap Primrec.id (list_map snd (fst.comp snd).to₂).to₂

theorem primrec_emit : Primrec emit :=
  primrec_queries.pair (list_map Primrec.id (list_map snd
    ((list_idxOf.comp (fst.comp snd) (primrec_queries.comp (fst.comp fst))).pair
      (snd.comp snd)).to₂).to₂)

theorem primrec_conjForm : Primrec₂ conjForm :=
  (list_flatMap fst (list_map (snd.comp fst) (list_append.comp (snd.comp fst) snd).to₂).to₂).to₂

theorem primrec_translate : Primrec₂ fun (p : Test × Word) l => translate p.1.1 p.2 l := by
  have K : Primrec fun p : (Test × Word) × (ℕ × Bool) => p.1.1.1 := fst.comp (fst.comp fst)
  have u : Primrec fun p : (Test × Word) × (ℕ × Bool) => p.1.2 := snd.comp fst
  exact (Primrec.ite (nat_lt.comp (fst.comp snd) (list_length.comp K))
    ((list_append.comp (primrec_invW.comp u) (list_append.comp
      ((list_getD []).comp K (fst.comp snd)) u)).pair (snd.comp snd)) (const ([], false))).to₂

theorem primrec_shifted : Primrec₂ shifted :=
  (list_map (snd.comp fst) (list_map snd
    (primrec_translate.comp (fst.comp fst) snd).to₂).to₂).to₂

theorem primrec_allShifted : Primrec₂ allShifted :=
  (list_foldr snd (const [[]]) (primrec_conjForm.comp
    (primrec_shifted.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂).to₂

theorem primrec_chartStep : Primrec₂ chartStep :=
  (list_append.comp snd (list_map snd (list_append.comp (fst.comp fst) snd).to₂)).to₂

theorem primrec_chart : Primrec chart :=
  list_foldr Primrec.id (const [[]]) (primrec_chartStep.comp (fst.comp snd) (snd.comp snd)).to₂

theorem primrec_extend : Primrec₂ extend := by
  have a : Primrec fun p : Word × Triple => p.2.1 := fst.comp snd
  have b : Primrec fun p : Word × Triple => p.2.2.1 := fst.comp (snd.comp snd)
  have c : Primrec fun p : Word × Triple => p.2.2.2 := snd.comp (snd.comp snd)
  have va := list_append.comp fst a
  have vb := list_append.comp fst b
  have vc := list_append.comp fst c
  exact (list_cons.comp snd (list_cons.comp (va.pair (b.pair vc))
    (list_cons.comp (a.pair (vb.pair vc)) (list_cons.comp (va.pair (vb.pair c)) (const []))))).to₂

theorem primrec_triples : Primrec triples :=
  list_foldr Primrec.id (const [([], [], [])]) (list_flatMap (snd.comp snd)
    (primrec_extend.comp (fst.comp (snd.comp fst)) snd).to₂).to₂

theorem primrec_letters : Primrec letters := by
  refine (list_foldr (list_cons.comp (const wJ) (list_append.comp primrec_varsX primrec_varsY))
    (const []) ((primrec_dedupStep (α := Word)).comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
      fun q => ?_
  rw [letters, dedup_eq_foldr]

theorem primrec_mulLit : Primrec mulLit :=
  (list_append.comp (primrec_invW.comp (snd.comp snd))
    (list_append.comp fst (fst.comp snd))).pair (const true)

theorem primrec_edge : Primrec edge :=
  primrec_emit.comp (primrec_conjForm.comp
    (list_cons.comp (list_map (primrec_triples.comp primrec_letters) (primrec_mulLit.comp snd).to₂)
      (const []))
    (primrec_allShifted.comp (primrec_words.pair primrec_clauses)
      (primrec_chart.comp primrec_letters)))

theorem primrec_qw : Primrec fun q : Q => qw q.1 q.2.1 q.2.2 := by
  refine (Primrec.ite (Primrec.eq.comp (primrec_totalWeightL.comp pg) (const 0))
    (Primrec.ite (PrimrecPred.and (Primrec.eq.comp px (const 0)) (Primrec.eq.comp py (const 0)))
      (const 1) (const 0)) primrec_questionWeight).of_eq fun q => ?_
  rw [qw, totalWeight_eq]

theorem primrec_compile : Primrec compile := by
  have grid : Primrec fun g : TailoredGameData =>
      (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
        (qw g x y, edge (g, x, y)) :=
    list_flatMap (list_range.comp (succ.comp primrec_nV))
      (list_map (list_range.comp (succ.comp (primrec_nV.comp fst)))
        ((primrec_qw.pair primrec_edge).comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂).to₂
  exact ((Primrec.of_equiv_symm (e := SubgroupTestData.equivTuple)).comp
    (primrec_nGen.pair grid)).of_eq fun _ => rfl

end Computability

theorem totalWeight_compile (g : TailoredGameData) : (compile g).totalWeight = qwTot g := by
  unfold SubgroupTestData.totalWeight compile qwTot
  rw [list_sum_map_square, ← Fin.sum_univ_eq_sum_range (fun x =>
    ∑ y ∈ Finset.range (g.nV + 1), qw g x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_eq_sum_range (qw g x)]

theorem mu_eq (x y : Fin (g.nV + 1)) :
    g.toGame.μ x y = (qw g x y : ℝ) / qwTot g := by
  change (if (wts g).totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0)
    else ((wts g).questionWeight x y : ℝ) / (wts g).totalWeight) = _
  by_cases h : (wts g).totalWeight = 0
  · have ht : qwTot g = 1 := by
      unfold qwTot
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp [qw, h]
      · intro z _ hz; simp [qw, h, hz]
      · simp
      · intro z _ hz; simp [qw, h, hz]
      · simp
    have hz (z : Fin (g.nV + 1)) : z.val = 0 ↔ z = 0 :=
      ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    simp [ht, qw, h, hz]
  · simp [qwTot_eq_of_ne g h, qw, h]

theorem value_compile (σ : FiniteAction (nGen g)) :
    (compile g).value σ = ∑ x : Fin (g.nV + 1), ∑ y : Fin (g.nV + 1),
      g.toGame.μ x y * σ.passProb (edge (g, x, y)).1 (edge (g, x, y)).2 := by
  unfold SubgroupTestData.value
  rw [totalWeight_compile]
  unfold compile
  rw [list_sum_map_square, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mu_eq]
  exact (div_mul_eq_mul_div _ _ _).symm

/-! ## Bounds on the printed words and predicate indices -/

private theorem queries_conj {P : Word → Prop} {F G : Formula}
    (hF : ∀ w ∈ queries F, P w) (hG : ∀ w ∈ queries G, P w) :
    ∀ w ∈ queries (conjForm F G), P w := by
  simp only [queries, conjForm, List.forall_mem_flatMap, List.forall_mem_map,
    List.forall_mem_append] at hF hG ⊢
  exact fun u hu v hv => ⟨hF u hu, hG v hv⟩

private theorem triples_wordOK {x y : ℕ} {L : List Word} (hL : ∀ u ∈ L, WordOK g x y u)
    {t : Triple} (ht : t ∈ triples L) :
    WordOK g x y t.1 ∧ WordOK g x y t.2.1 ∧ WordOK g x y t.2.2 := by
  induction L generalizing t with
  | nil =>
    simp [triples] at ht
    subst t
    exact ⟨wordOK_nil, wordOK_nil, wordOK_nil⟩
  | cons v L ih =>
    rw [List.forall_mem_cons] at hL
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨ha, hb, hc⟩ := ih hL.2 hs
    simp only [extend, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨ha, hb, hc⟩
    · exact ⟨wordOK_append hL.1 ha, hb, wordOK_append hL.1 hc⟩
    · exact ⟨ha, wordOK_append hL.1 hb, wordOK_append hL.1 hc⟩
    · exact ⟨wordOK_append hL.1 ha, wordOK_append hL.1 hb, hc⟩

theorem edge_wordOK (g : TailoredGameData) (x y : ℕ) :
    ∀ w ∈ (edge (g, x, y)).1, WordOK g x y w := by
  have hL : ∀ u ∈ letters (g, x, y), WordOK g x y u := by
    intro u hu
    rcases List.mem_cons.mp (List.mem_dedup.mp hu) with rfl | h
    · exact wordOK_wJ
    · exact (List.mem_append.mp h).elim wordOK_varsAt_x wordOK_varsAt_y
  have shift (U : List Word) (hU : ∀ u ∈ U, WordOK g x y u) :
      ∀ w ∈ queries (allShifted (controller (g, x, y)) U), WordOK g x y w := by
    induction U with
    | nil => simp [allShifted, queries]
    | cons u U ih =>
      rw [List.forall_mem_cons] at hU
      refine queries_conj ?_ (ih hU.2)
      simp only [queries, shifted, controller, List.forall_mem_flatMap, List.forall_mem_map]
      intro c _ l _
      unfold translate
      split
      · rename_i hi
        rw [List.getD_eq_getElem _ _ hi]
        exact wordOK_append (wordOK_invW hU.1)
          (wordOK_append (wordOK_words (List.getElem_mem hi)) hU.1)
      · exact wordOK_nil
  refine queries_conj ?_ (shift _ fun _ hu => (triples_wordOK hL (triple_of_mem hu)).2.1)
  simp only [queries, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_singleton]
  intro t ht
  obtain ⟨ha, hb, hc⟩ := triples_wordOK hL ht
  exact wordOK_append (wordOK_invW hc) (wordOK_append ha hb)

theorem compile_wellFormed (g : TailoredGameData) : WellFormed (compile g) := by
  refine ⟨genJ_lt_nGen, (totalWeight_compile g).symm ▸ qwTot_pos g, ?_⟩
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
  refine ⟨?_, emit_indices _⟩
  intro w hw l hl
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rcases edge_wordOK g x y w hw l hl with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · rw [h]; exact genJ_lt_nGen
  · rw [h]; exact genX_lt_nGen hx' (hi.trans_le (lenAt_le_ansLen hx'))
  · rw [h]; exact genX_lt_nGen hy' (hi.trans_le (lenAt_le_ansLen hy'))

/-! ## Perfect signed coordinates -/

theorem triple_comm {n : ℕ} (σ : FiniteAction n) {L : List Word} (v : Word)
    (hc : ∀ u ∈ L, σ.wordPerm u * σ.wordPerm v = σ.wordPerm v * σ.wordPerm u)
    {t : Triple} (ht : t ∈ triples L) :
    σ.wordPerm t.1 * σ.wordPerm v = σ.wordPerm v * σ.wordPerm t.1 := by
  induction L generalizing t with
  | nil => simp [triples] at ht; subst t; simp
  | cons a L ih =>
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    have h := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) hs
    have h' : σ.wordPerm (a ++ s.1) * σ.wordPerm v = σ.wordPerm v * σ.wordPerm (a ++ s.1) := by
      rw [wordPerm_append, mul_assoc, h, ← mul_assoc, hc a List.mem_cons_self, mul_assoc]
    simp only [extend, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact h
    · exact h'
    · exact h
    · exact h'

theorem triple_mul {n : ℕ} (σ : FiniteAction n) {L : List Word}
    (hsq : ∀ u ∈ L, σ.wordPerm u * σ.wordPerm u = 1)
    (hc : ∀ u ∈ L, ∀ v ∈ L, σ.wordPerm u * σ.wordPerm v = σ.wordPerm v * σ.wordPerm u)
    {t : Triple} (ht : t ∈ triples L) :
    σ.wordPerm t.1 * σ.wordPerm t.2.1 = σ.wordPerm t.2.2 := by
  induction L generalizing t with
  | nil => simp [triples] at ht; subst t; simp
  | cons v L ih =>
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    have h := ih (fun u hu => hsq u (List.mem_cons_of_mem _ hu))
      (fun u hu a ha => hc u (List.mem_cons_of_mem _ hu) a (List.mem_cons_of_mem _ ha)) hs
    have hv := triple_comm σ v
      (fun u hu => hc u (List.mem_cons_of_mem _ hu) v List.mem_cons_self) hs
    simp only [extend, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact h
    · simp only [wordPerm_append, mul_assoc, h]
    · simp only [wordPerm_append]
      rw [← mul_assoc, hv, mul_assoc, h]
    · simp only [wordPerm_append]
      rw [mul_assoc, ← mul_assoc (σ.wordPerm s.1), hv, mul_assoc (σ.wordPerm v) _ _,
        ← mul_assoc, hsq _ List.mem_cons_self, one_mul, h]

theorem mem_letters {x y : Fin (g.nV + 1)} {v : Word} :
    v ∈ letters (g, x, y) ↔ v = wJ ∨
      ∃ z : Fin (g.nV + 1), (z = x ∨ z = y) ∧ ∃ i < g.lenAt z, v = wX g z i := by
  simp only [letters, List.mem_dedup, List.mem_cons, List.mem_append, mem_varsAt]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩
  · rintro ⟨z, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

theorem lift_mul (S : PermStrategy g) (x y : Fin (g.nV + 1)) (hμ : 0 < g.toGame.μ x y)
    {t : Triple} (ht : t ∈ triples (letters (g, x, y))) :
    S.toZStrat.toAction.wordPerm t.1 * S.toZStrat.toAction.wordPerm t.2.1 =
      S.toZStrat.toAction.wordPerm t.2.2 := by
  have H := S.toZStrat.checks_toAction
  refine triple_mul _ ?_ ?_ ht
  · intro u hu
    rcases mem_letters.mp hu with rfl | ⟨z, _, i, hi, rfl⟩
    · rw [wordPerm_wJ]
      exact Equiv.ext H.J_invol
    · rw [wordPerm_wX]
      exact Equiv.ext (H.X_invol _ _ z.isLt hi)
  · intro u hu v hv
    rcases mem_letters.mp hu with rfl | ⟨z, hz, i, hi, rfl⟩ <;>
      rcases mem_letters.mp hv with rfl | ⟨z', hz', j, hj, rfl⟩
    · rfl
    · simpa only [wordPerm_wJ, wordPerm_wX] using H.J_comm _ _ z'.isLt hj
    · simpa only [wordPerm_wJ, wordPerm_wX] using (H.J_comm _ _ z.isLt hi).symm
    · rw [wordPerm_wX, wordPerm_wX, ZStrat.genPerm_toAction, ZStrat.genPerm_toAction,
        ← map_mul, ← map_mul]
      apply congrArg
      rw [← SignedPerm.toMatrix_inj, SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul,
        S.toZStrat.toMatrix_genSP_X z i hi, S.toZStrat.toMatrix_genSP_X z' j hj]
      have hi' := hi.trans_le (lenAt_le_ansLen_fin g z)
      have hj' := hj.trans_le (lenAt_le_ansLen_fin g z')
      simp only [ZStrat.Unat, dite_eq_left hi', dite_eq_left hj']
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
      · exact S.comm _ _ _
      · exact S.commEdges _ _ hμ _ _
      · exact (S.commEdges _ _ hμ _ _).symm
      · exact S.comm _ _ _

theorem lift_passes (S : PermStrategy g) (hS : S.value = 1)
    (x y : Fin (g.nV + 1)) (hμ : 0 < g.toGame.μ x y) (p : Fin S.toZStrat.toAction.N) :
    S.toZStrat.toAction.Passes (edge (g, x, y)).1 (edge (g, x, y)).2 p := by
  rw [passes_edge]
  refine ⟨fun t ht => DFunLike.congr_fun (lift_mul S x y hμ ht) p, ?_⟩
  suffices ∀ q, S.toZStrat.toAction.Passes (words g x y) (clauses g x y) q from
    fun _ _ => this _
  intro q
  obtain ⟨b, j, rfl⟩ := S.toZStrat.exists_pt q
  rw [passes_iff S.toZStrat.checks_toAction x.isLt y.isLt]
  intro e he hr
  rw [S.toZStrat.rdv_toAction] at hr
  unfold FiniteAction.InStab
  rw [S.toZStrat.wordPerm_toAction, liftHom_fix_iff]
  exact S.toZStrat.consMat_apply_self_eq_one hS x y hμ he j hr.symm

theorem lift_perfect (S : PermStrategy g) (hS : S.value = 1) :
    Perfect (compile g) S.toZStrat.toAction := by
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
  intro hw
  refine lift_passes S hS ⟨x, List.mem_range.mp hx⟩ ⟨y, List.mem_range.mp hy⟩ ?_
  rw [mu_eq]
  exact div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr (qwTot_pos g))

theorem complete (h : g.HasPerfectZPC) : ∃ σ, Perfect (compile g) σ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S.toZStrat.toAction, lift_perfect S hS⟩

/-! ## The passing region survives the common two-sheet repair -/

structure Region (σ : FiniteAction (nGen g)) (x y : Fin (g.nV + 1)) (B : Fin σ.N → Prop) : Prop where
  stable : ∀ {k}, GenOK g x y k → ∀ {p}, B p → B (genPerm σ k p)
  passes : ∀ {p}, B p → σ.Passes (words g x y) (clauses g x y) p

variable {σ : FiniteAction (nGen g)} {x y : Fin (g.nV + 1)} {B : Fin σ.N → Prop}

/-- Take the union of passing charts. Neither injectivity nor a common orbit size is needed. -/
theorem edge_region (σ : FiniteAction (nGen g)) (x y : Fin (g.nV + 1)) :
    ∃ B, Region σ x y B ∧
      ∀ p, σ.Passes (edge (g, x, y)).1 (edge (g, x, y)).2 p → B p := by
  let L := letters (g, x, y)
  let T := edge (g, x, y)
  refine ⟨fun p => ∃ q, σ.Passes T.1 T.2 q ∧ ∃ u ∈ chart L, σ.wordPerm u q = p,
    ⟨?_, ?_⟩, fun p hp => ⟨p, hp, [], nil_chart _, by simp⟩⟩
  · rintro k hk _ ⟨q, hq, u, hu, rfl⟩
    have hv : genW k ∈ L := by
      apply mem_letters.mpr
      rcases hk with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, Or.inl rfl, i, hi, rfl⟩
      · exact Or.inr ⟨y, Or.inr rfl, i, hi, rfl⟩
    obtain ⟨w, hw, ht⟩ := toggle hv hu
    refine ⟨q, hq, w, hw, ?_⟩
    simpa only [wordPerm_genW] using ((passes_edge σ q x y).mp hq).1 _ ht |>.symm
  · rintro _ ⟨q, hq, u, hu, rfl⟩
    exact ((passes_edge σ q x y).mp hq).2 u hu

theorem varOK {z : Fin (g.nV + 1)} (hz : z = x ∨ z = y) {i : ℕ} (hi : i < g.lenAt z) :
    GenOK g x y (genX g z i) := by
  rcases hz with rfl | rfl
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

theorem varMem {k : ℕ}
    (hk : (∃ i < g.lenAt x, k = genX g x i) ∨ (∃ i < g.lenAt y, k = genX g y i)) :
    genW k ∈ varsAt g x ++ varsAt g y := by
  rw [List.mem_append, mem_varsAt, mem_varsAt]
  rcases hk with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨i, h, rfl⟩

namespace Region

variable (H : Region σ x y B)
include H

theorem fixed {p} (hp : B p) {w : Word} (hw : (w, true) ∈ fixedLits g x y) :
    σ.wordPerm w p = p :=
  of_decide_eq_true (fixed_of_passes σ (H.passes hp) hw)

theorem sq {k} (hk : GenOK g x y k) {p} (hp : B p) :
    genPerm σ k (genPerm σ k p) = p := by
  have hw : (genW k ++ genW k, true) ∈ fixedLits g x y := by
    rcases hk with rfl | h
    · simp [fixedLits, wJ]
    · simp only [fixedLits, List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, varMem h, rfl⟩)))
  simpa only [wordPerm_append, wordPerm_genW, Equiv.Perm.mul_apply] using H.fixed hp hw

theorem comm {k l} (hk : GenOK g x y k) (hl : GenOK g x y l)
    (hw : (commW (genW k) (genW l), true) ∈ fixedLits g x y) {p} (hp : B p) :
    genPerm σ k (genPerm σ l p) = genPerm σ l (genPerm σ k p) := by
  have h := H.fixed (H.stable hl (H.stable hk hp)) hw
  simpa only [wordPerm_commW', wordPerm_genW, Equiv.Perm.mul_apply,
    Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using h

theorem J₂_eq (s : SwapData σ) {p} (hp : B p) : J₂ σ s p = genPerm σ genJ p := by
  have hf : genPerm σ genJ p ≠ p := by
    have h := fixed_of_passes σ (H.passes hp) (wb := (wJ, false)) (by simp [fixedLits])
    simpa [FiniteAction.InStab] using h
  change (if J₁ σ p = p then s.s p else J₁ σ p) = _
  rw [J₁, invFix_apply, ite_eq_left (H.sq (Or.inl rfl) hp), ite_eq_right hf]

theorem local_good (s : SwapData σ) {z : Fin (g.nV + 1)} (hz : z = x ∨ z = y) {p} (hp : B p) :
    LocGood (Xv g σ z) (g.lenAt z) (g.lenRAt z) (J₂ σ s) p := by
  refine ⟨?_, fun i hi => H.sq (varOK hz hi) hp, ?_, ?_⟩
  · intro i hi j hj
    refine H.comm (varOK hz hi) (varOK hz hj) ?_ hp
    have h : (commW (wX g z i) (wX g z j), true) ∈
        (varsAt g z).flatMap (fun u => (varsAt g z).map fun v => (commW u v, true)) :=
      List.mem_flatMap.mpr ⟨_, mem_varsAt.mpr ⟨i, hi, rfl⟩,
        List.mem_map.mpr ⟨_, mem_varsAt.mpr ⟨j, hj, rfl⟩, rfl⟩⟩
    simp only [fixedLits, List.mem_append]
    rcases hz with rfl | rfl
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · intro i hi
    have hk := varOK hz hi
    rw [H.J₂_eq s (H.stable hk hp), H.J₂_eq s hp]
    refine H.comm (Or.inl rfl) hk ?_ hp
    have h : wX g z i ∈ varsAt g x ++ varsAt g y := by
      rw [List.mem_append, mem_varsAt, mem_varsAt]
      rcases hz with rfl | rfl
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    simp only [fixedLits, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩))))
  · intro i hi
    have hm : wX g z i ∈ readVars g x y := by
      rw [readVars, List.mem_append]
      rcases hz with rfl | rfl
      · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hr := read_of_passes σ (H.passes hp) hm
    simp only [FiniteAction.InStab, wordPerm_append, wordPerm_wJ, wordPerm_wX,
      Equiv.Perm.mul_apply] at hr
    rw [H.J₂_eq s hp]
    exact hr.imp_right fun h => (genPerm σ genJ).injective
      (h.trans (H.sq (Or.inl rfl) hp).symm)

theorem ordProd_stable {z : Fin (g.nV + 1)} (hz : z = x ∨ z = y) (A : Finset ℕ)
    {p} (hp : B p) (j n : ℕ) (h : j + n ≤ g.lenAt z) :
    B (ordProd (Xv g σ z) A j n p) := by
  induction n generalizing j with
  | zero => exact hp
  | succ n ih =>
    rw [ordProd_succ, Equiv.Perm.mul_apply]
    have hq := ih (j + 1) (by omega)
    split_ifs
    · exact H.stable (varOK hz (i := j) (by omega)) hq
    · exact hq

theorem keep_X (s : SwapData σ) {z : Fin (g.nV + 1)} (hz : z = x ∨ z = y)
    {i : ℕ} (hi : i < g.lenAt z) {p} (hp : B p) :
    genPerm (perturbed σ s) (genX g z i) p = genPerm σ (genX g z i) p := by
  have hq : B (J₂ σ s p) := by
    rw [H.J₂_eq s hp]
    exact H.stable (Or.inl rfl) hp
  rw [perturbed_X σ s z.isLt hi, Xfix]
  apply commFix_of_good hi
  intro A _
  exact ⟨H.local_good s hz (H.ordProd_stable hz A hp 0 _ (by simp)),
    H.local_good s hz (H.ordProd_stable hz A hq 0 _ (by simp))⟩

theorem keep (s : SwapData σ) {k} (hk : GenOK g x y k) {p} (hp : B p) :
    genPerm (perturbed σ s) k p = genPerm σ k p := by
  rcases hk with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [perturbed_J]
    exact H.J₂_eq s hp
  · exact H.keep_X s (Or.inl rfl) hi hp
  · exact H.keep_X s (Or.inr rfl) hi hp

theorem keep_letter (s : SwapData σ) (l : Letter) (hk : GenOK g x y l.1) {p} (hp : B p) :
    B (σ.letterPerm l p) ∧ σ.letterPerm l p = (perturbed σ s).letterPerm l p := by
  obtain ⟨k, b⟩ := l
  change GenOK g x y k at hk
  have hf := H.stable hk hp
  rw [letterPerm_eq, letterPerm_eq]
  cases b
  · exact ⟨hf, (H.keep s hk hp).symm⟩
  · have h₁ : (genPerm σ k)⁻¹ p = genPerm σ k p :=
      Equiv.Perm.inv_eq_iff_eq.mpr (H.sq hk hp).symm
    have h₂ : (genPerm (perturbed σ s) k)⁻¹ p = genPerm σ k p :=
      Equiv.Perm.inv_eq_iff_eq.mpr ((H.keep s hk hf).trans (H.sq hk hp)).symm
    exact ⟨h₁.symm ▸ hf, h₁.trans h₂.symm⟩

theorem keep_word (s : SwapData σ) {w} (hw : WordOK g x y w) {p} (hp : B p) :
    B (σ.wordPerm w p) ∧ σ.wordPerm w p = (perturbed σ s).wordPerm w p := by
  induction w with
  | nil => exact ⟨hp, rfl⟩
  | cons l w ih =>
    obtain ⟨hb, he⟩ := ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    rw [wordPerm_cons, wordPerm_cons]
    have hl := H.keep_letter s l (hw l List.mem_cons_self) hb
    exact ⟨hl.1, hl.2.trans (congrArg ((perturbed σ s).letterPerm l) he)⟩

theorem repaired (s : SwapData σ) : Region (perturbed σ s) x y B where
  stable := fun {_} hk {_} hp => (congrArg B (H.keep s hk hp)).mpr (H.stable hk hp)
  passes {p} hp :=
    (passes_iff_of_agree σ (ρPert σ s) _ _ p
      (fun _ hw => (H.keep_word s (wordOK_words hw) hp).2)).mp (H.passes hp)

end Region

/-! ## Uniform vertices and the odd coordinates of the repaired action -/

section Sector

open Matrix Classical

abbrev Coord (σ : FiniteAction (nGen g)) := Fin (Fintype.card (Reps (genPerm σ genJ)))

noncomputable def sector (σ : FiniteAction (nGen g)) (B : Fin σ.N → Prop) :
    Matrix (Coord σ) (Coord σ) ℂ :=
  diagonal fun j => if B (repPt σ j) then 1 else 0

theorem sector_star (σ : FiniteAction (nGen g)) (B : Fin σ.N → Prop) :
    (sector σ B)ᴴ = sector σ B := by
  ext i j
  by_cases h : i = j
  · subst i
    simp [sector, apply_ite]
  · simp [sector, h, Ne.symm h]

theorem sector_idem (σ : FiniteAction (nGen g)) (B : Fin σ.N → Prop) :
    sector σ B * sector σ B = sector σ B := by
  rw [sector, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

def sheets {N} {J : Equiv.Perm (Fin N)} (h : FFInvol J) : Bool × Reps J ≃ Fin N where
  toFun t := if t.1 then J t.2.1 else t.2.1
  invFun p := (!decide (p < J p), ⟨rep J p, h.rep_lt p⟩)
  left_inv := by
    rintro ⟨b, ⟨p, hp⟩⟩
    cases b <;> simp [h.decide_lt_J_J, h.rep_J, FFInvol.rep_of_lt hp, hp]
  right_inv p := by
    by_cases hp : p < J p <;> simp [hp, rep, h.1]

noncomputable def coordinates (hσ : Checks g σ) : Bool × Coord σ ≃ Fin σ.N :=
  (Equiv.prodCongr (Equiv.refl _) (repEquiv σ).symm).trans (sheets hσ.ffInvol)

theorem twice_quot_dimension (hσ : Checks g σ) : 2 * (quotStrat σ hσ).m = σ.N := by
  simpa only [Fintype.card_prod, Fintype.card_bool, Coord, Fintype.card_fin] using
    Fintype.card_congr (coordinates hσ)

theorem Region.stable_iff (H : Region σ x y B) {k} (hk : GenOK g x y k) (p) :
    B (genPerm σ k p) ↔ B p := by
  refine ⟨fun hp => ?_, H.stable hk⟩
  have e : genPerm σ k (genPerm σ k p) = p := (genPerm σ k).injective (H.sq hk hp)
  simpa only [e] using H.stable hk hp

theorem Region.rep_iff (H : Region σ x y B) (p) : B (rep (genPerm σ genJ) p) ↔ B p := by
  rcases FFInvol.rep_eq (J := genPerm σ genJ) p with h | h <;> rw [h]
  exact H.stable_iff (Or.inl rfl) p

/-- Each odd coordinate accounts for exactly two vertices, both inside or both outside `B`. -/
theorem Region.mass (H : Region σ x y B) (hσ : Checks g σ) :
    ((Finset.univ.filter B).card : ℝ) / σ.N =
      (sector σ B).trace.re / (quotStrat σ hσ).m := by
  have hc : (Finset.univ.filter B).card =
      ((Finset.univ : Finset Bool) ×ˢ
        (Finset.univ.filter fun j : Coord σ => B (repPt σ j))).card := by
    symm
    apply Finset.card_equiv (coordinates hσ)
    rintro ⟨b, j⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
    cases b
    · exact Iff.rfl
    · exact (H.stable_iff (Or.inl rfl) (repPt σ j)).symm
  rw [hc, Finset.card_product, Finset.card_univ, Fintype.card_bool, sector, trace_diagonal,
    Finset.sum_boole, Complex.natCast_re, ← congrArg (Nat.cast : ℕ → ℝ) (twice_quot_dimension hσ)]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem repPt_indF (hσ : Checks g σ) {τ : Equiv.Perm (Fin σ.N)} (hc : CommJ (genPerm σ genJ) τ)
    (j : Coord σ) :
    repPt σ ((indF σ τ).perm j) = rep (genPerm σ genJ) (τ (repPt σ j)) := by
  simp only [repPt, indF, SignedPerm.map, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    ind_perm_apply hσ.ffInvol hc]

theorem Region.comm_sector (H : Region σ x y B) (hσ : Checks g σ) (b : Fin g.ansLen → Bool) :
    Commute (sector σ B) ((quotStrat σ hσ).proj y b) := by
  apply Commute.fourierProj_right
  intro i
  change Commute _ (quotU σ y i)
  rw [quotU]
  split_ifs with hi
  · let τ := genPerm σ (genX g y i)
    have e (j : Coord σ) : B (repPt σ ((indF σ τ).perm j)) ↔ B (repPt σ j) := by
      rw [repPt_indF hσ (hσ.commJ_X y.isLt hi), H.rep_iff]
      exact H.stable_iff (varOK (Or.inr rfl) hi) _
    change sector σ B * (indF σ τ).toMatrix = (indF σ τ).toMatrix * sector σ B
    ext r j
    rw [sector, diagonal_mul, mul_diagonal, SignedPerm.toMatrix_apply]
    by_cases h : (indF σ τ).perm j = r
    · subst r
      rw [e]
      exact mul_comm _ _
    · simp [h]
  · exact Commute.one_right _

theorem Region.cons_diag (H : Region σ x y B) (hσ : Checks g σ)
    {e} (he : e ∈ consAt g x y) (j : Coord σ) (hb : B (repPt σ j))
    (hr : e.2.2.1 = (quotStrat σ hσ).rsgn x j ++ (quotStrat σ hσ).rsgn y j) :
    (quotStrat σ hσ).consMat x y e.2.2.2 j j = 1 := by
  rw [rsgn_quotStrat hσ] at hr
  obtain ⟨hc, hM⟩ := consWord_indF hσ x y e.2.2.2
  rw [hM, toMatrix_apply_self_eq_one_iff, indF_fix_iff hσ hc]
  exact (passes_iff hσ x.isLt y.isLt _).mp (H.passes hb) e he hr

end Sector

/-! ## Trace on a passing region

Cut down by the projection onto its odd coordinates *before* using the trace identity.
The rejection on that summand vanishes for each row separately, without a union-bound
loss. Only the complementary summand needs to be charged.
-/

section Trace

open Matrix

open ComplexOrder in
theorem cut_nonneg (S : ZStrat g) (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool)
    (D : Matrix (Fin S.m) (Fin S.m) ℂ) (hd : Dᴴ = D) (hi : D * D = D)
    (hc : Commute D (S.proj y b)) : 0 ≤ (S.proj x a * S.proj y b * D).trace.re := by
  let P := S.proj x a
  let Q := S.proj y b * D
  have hP : Pᴴ = P := S.star_proj x a
  have hQ : Qᴴ = Q := by
    rw [show Q = S.proj y b * D from rfl, conjTranspose_mul, hd,
      show (S.proj y b)ᴴ = S.proj y b from S.star_proj y b, hc.eq]
  have hp : P * P = P := (S.isPVMIn_proj x).idem a
  have hq : Q * Q = Q := by
    unfold Q
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (S.proj y b) D, hc.eq, ← Matrix.mul_assoc,
      (S.isPVMIn_proj y).idem b, Matrix.mul_assoc, hi]
  have ht : ((P * Q)ᴴ * (P * Q)).trace = (P * Q).trace := by
    rw [conjTranspose_mul, hP, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc P P,
      hp, trace_mul_comm, Matrix.mul_assoc, hq]
  rw [Matrix.mul_assoc]
  change 0 ≤ (P * Q).trace.re
  rw [← ht]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P * Q)).trace_nonneg).1

theorem Region.row_zero (H : Region σ x y B) (hσ : Checks g σ) {e} (he : e ∈ consAt g x y)
    (a b : Fin g.ansLen → Bool) (hr : e.2.2.1 = g.readable x a ++ g.readable y b)
    (hv : ¬TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true])) :
    ((quotStrat σ hσ).proj x a * (quotStrat σ hσ).proj y b * sector σ B).trace.re = 0 := by
  classical
  let S := quotStrat σ hσ
  let D := sector σ B
  let X := ((1 / 2 : ℂ) • (1 - S.consMat x y e.2.2.2)) * D
  let G := fun r => e.2.2.1 = r
  have hsum := S.sum_trace_proj_mul_mul_proj x y G X
  have hz : ∀ j, (if G (S.rsgn x j ++ S.rsgn y j) then X j j else 0) = 0 := by
    intro j
    split_ifs with hj
    · unfold X D sector
      rw [mul_diagonal]
      by_cases hb : B (repPt σ j)
      · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, H.cons_diag hσ he j hb hj]
        simp
      · rw [ite_eq_right hb, mul_zero]
    · rfl
  rw [Finset.sum_eq_zero (fun j _ => hz j)] at hsum
  have hreal := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.zero_re] at hreal
  have heq (u v : Fin g.ansLen → Bool) :
      S.proj x u * X * S.proj y v =
        (if TailoredGameData.Satisfies e.2.2.2 (g.full x u ++ g.full y v ++ [true])
        then (0 : ℂ) else 1) • (S.proj x u * S.proj y v) * D := by
    unfold X
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ D, (H.comm_sector hσ v).eq,
      ← Matrix.mul_assoc, S.ite_satisfies_smul]
  have hnn (u v : Fin g.ansLen → Bool) :
      0 ≤ (if G (g.readable x u ++ g.readable y v) then
        (S.proj x u * X * S.proj y v).trace else 0).re := by
    rw [heq]
    split_ifs
    · simp
    · rw [one_smul]
      exact cut_nonneg S x y u v D (sector_star _ _) (sector_idem _ _) (H.comm_sector hσ v)
    · simp
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => hnn u v).mp hreal a (Finset.mem_univ _)
  have hab := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn a v).mp ha b (Finset.mem_univ _)
  rw [ite_eq_left hr, heq, ite_eq_right hv, one_smul] at hab
  exact hab

theorem Region.reject_zero (H : Region σ x y B) (hσ : Checks g σ)
    (a b : Fin g.ansLen → Bool) (hr : ¬g.Accepts x y a b) :
    ((quotStrat σ hσ).proj x a * (quotStrat σ hσ).proj y b * sector σ B).trace.re = 0 := by
  let S := quotStrat σ hσ
  by_cases h : (x = y ∧ a ≠ b) ∨ ¬g.WellFormatted x a ∨ ¬g.WellFormatted y b
  · have h0 : S.proj x a * S.proj y b = 0 := by
      rcases h with ⟨rfl, hne⟩ | ha | hb
      · exact S.proj_mul_proj_of_ne _ hne
      · rw [S.proj_eq_zero_of_not_wellFormatted _ _ ha, Matrix.zero_mul]
      · rw [S.proj_eq_zero_of_not_wellFormatted _ _ hb, Matrix.mul_zero]
    rw [h0, Matrix.zero_mul, trace_zero, Complex.zero_re]
  push Not at h
  obtain ⟨hxy, ha, hb⟩ := h
  by_contra hn
  refine hr ⟨hxy, ha, hb, ?_⟩
  intro e he hx hy hread
  exact of_not_not fun hbad =>
    hn (H.row_zero hσ (mem_consAt.mpr ⟨he, hx, hy⟩) a b hread hbad)

open Classical in
theorem Region.lower (H : Region σ x y B) (hσ : Checks g σ) :
    ((Finset.univ.filter B).card : ℝ) / σ.N ≤ 1 - (quotStrat σ hσ).rej x y := by
  rw [H.mass hσ, le_sub_comm]
  let S := quotStrat σ hσ
  let D := sector σ B
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have hd : (1 - D)ᴴ = 1 - D := by rw [conjTranspose_sub, conjTranspose_one, sector_star]
  have hi : (1 - D) * (1 - D) = 1 - D := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sector_idem,
      sub_self, sub_zero]
  have hsum : (∑ a, ∑ b, S.proj x a * S.proj y b * (1 - D)) = 1 - D := by
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.isPVMIn_proj y).sum_eq_one,
      Matrix.mul_one, (S.isPVMIn_proj x).sum_eq_one, Matrix.one_mul]
  calc
    S.rej x y ≤ ∑ a, ∑ b, (S.proj x a * S.proj y b * (1 - D)).trace.re / (S.m : ℝ) := by
      unfold ZStrat.rej
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases ha : g.Accepts x y a b
      · rw [ite_eq_left ha, zero_mul]
        exact div_nonneg (cut_nonneg S x y a b _ hd hi
          ((Commute.one_left _).sub_left (H.comm_sector hσ b))) hm.le
      · rw [ite_eq_right ha, one_mul, Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re,
          H.reject_zero hσ a b ha, sub_zero]
    _ = 1 - D.trace.re / (S.m : ℝ) := by
      simp_rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum]
      rw [hsum, trace_sub, trace_one, Fintype.card_fin, Complex.sub_re, Complex.natCast_re,
        sub_div, div_self hm.ne']

end Trace

theorem edge_bound (τ : FiniteAction (nGen g)) (s : SwapData τ) (x y : Fin (g.nV + 1)) :
    τ.passProb (edge (g, x, y)).1 (edge (g, x, y)).2 ≤
      1 - (quotStrat (perturbed τ s) (checks_perturbed τ s)).rej x y := by
  classical
  obtain ⟨B, H, hB⟩ := edge_region τ x y
  refine le_trans ?_ ((H.repaired s).lower (checks_perturbed τ s))
  unfold FiniteAction.passProb
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.monotone_filter_right _ (fun p _ => hB p)))) (Nat.cast_nonneg _)

/-- R07.1 before averaging: the two-sheet repair yields one strategy of the original
dimension for all ordered edges, even when the number of vertices is odd. -/
theorem sound_strategy (σ : FiniteAction (nGen g)) :
    ∃ S : ZStrat g, S.m = σ.N ∧ ∀ x y : Fin (g.nV + 1),
      σ.passProb (edge (g, x, y)).1 (edge (g, x, y)).2 ≤ 1 - S.rej x y := by
  let τ := double σ
  let s := dblSwapData σ
  refine ⟨quotStrat (perturbed τ s) (checks_perturbed τ s), ?_, fun x y => ?_⟩
  · exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
      (twice_quot_dimension (checks_perturbed τ s))
  · rw [← double_passProb σ]
    exact edge_bound τ s x y

theorem sound (σ : FiniteAction (nGen g)) : (compile g).value σ ≤ gameValue g.toGame := by
  obtain ⟨S, _, hS⟩ := sound_strategy σ
  refine le_trans ?_ S.value_le_gameValue
  rw [value_compile, S.value_eq_sum_rej]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hS x y) (g.toGame.μ_nonneg x y)

theorem of_tailored_wellFormed (h : TailoredHaltingReduction) :
    ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧ ∀ c, WellFormed (f c) ∧
      (HaltsOnEmptyInput c → ∃ σ, Perfect (f c) σ) ∧
      (¬HaltsOnEmptyInput c → ∀ σ, 1 / 2 ≤ 1 - (f c).value σ) := by
  obtain ⟨f, hf, hred⟩ := h
  refine ⟨compile ∘ f, primrec_compile.to_comp.comp hf, fun c =>
    ⟨compile_wellFormed _, fun hh => complete ((hred c).1 hh), ?_⟩⟩
  intro hn σ
  have hv := (sound (g := f c) σ).trans ((hred c).2 hn)
  change (1 : ℝ) / 2 ≤ 1 - (compile (f c)).value σ
  linarith

theorem of_tailored (h : TailoredHaltingReduction) : HaltingReduction := by
  obtain ⟨f, hf, hr⟩ := of_tailored_wellFormed h
  exact ⟨f, hf, fun c => ⟨(hr c).1.nGen_pos, (hr c).1.weight_pos, (hr c).2⟩⟩

theorem halting_reduction : HaltingReduction :=
  of_tailored TailoredGameValue.tailored_halting_reduction

open MIPRE.Tailored.Sofic.Measure in
/-- The same promise on explicit permutation tables. `numC` counts passing
challenge-root pairs with integer multiplicity, not passing orbits. -/
theorem halting_reduction_coded :
    ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧ ∀ c, WellFormed (f c) ∧
      ((c.eval 0).Dom → ∃ a : ActCode, ValidC (f c).nGen a ∧
        ∀ ch ∈ (f c).challenges, 0 < ch.1 → ∀ p < a.1, passC a.2 ch.2.1 ch.2.2 p = true) ∧
      (¬(c.eval 0).Dom → ∀ a : ActCode, ValidC (f c).nGen a →
        2 * numC (f c) a ≤ a.1 * (f c).totalWeight) := by
  obtain ⟨f, hf, hr⟩ := of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨f, hf, fun c => ?_⟩
  obtain ⟨hw, hy, hn⟩ := hr c
  refine ⟨hw, ?_, ?_⟩
  · intro hh
    obtain ⟨σ, hσ⟩ := hy hh
    refine ⟨codeOf σ, (represents_codeOf σ).valid, ?_⟩
    intro ch hch hp p hlt
    exact ((represents_codeOf σ).passC_eq ch.2.1 ch.2.2 ⟨p, hlt⟩).trans
      (decide_eq_true (hσ ch hch hp _))
  · intro hh a ha
    have hv : (f c).value (decodeAct _ a ha) ≤ 1 / 2 := by
      linarith [hn hh (decodeAct _ a ha)]
    rw [(represents_decodeAct _ a ha).value_eq (f c) rfl,
      div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos ha.1 hw.weight_pos)) (by norm_num),
      one_mul, mul_comm] at hv
    exact_mod_cast hv

/-- Even a search over candidate tables cannot separate the two promises: a single
rejecting index in the NO case would suffice to enumerate nonhalting programs. -/
theorem no_enumerated_separator (reject : SubgroupTestData → ℕ → Bool) (h : Computable₂ reject)
    (yes : ∀ T : SubgroupTestData, 0 < T.nGen → 0 < T.totalWeight →
      ∀ σ, Perfect T σ → ∀ k, reject T k = false)
    (no : ∀ T : SubgroupTestData, 0 < T.nGen → 0 < T.totalWeight →
      (∀ σ, 1 / 2 ≤ 1 - T.value σ) → ∃ k, reject T k = true) : False := by
  obtain ⟨f, hf, hred⟩ := halting_reduction
  have hsearch := MIPRE.REPred.of_computable_exists (test := reject) h
  apply ComputablePred.halting_problem_not_re 0
  refine (MIPRE.REPred.comp' hsearch hf).of_eq fun c => ?_
  obtain ⟨hg, hw, hh, hn⟩ := hred c
  refine ⟨?_, fun hc => no _ hg hw (hn hc)⟩
  rintro ⟨k, hk⟩ hc
  obtain ⟨σ, hσ⟩ := hh hc
  exact Bool.false_ne_true ((yes _ hg hw σ hσ k).symm.trans hk)

def HaltingReductionVar : Prop :=
  ∃ (f : Nat.Partrec.Code → SubgroupTestData) (d : Nat.Partrec.Code → ℕ),
    Computable f ∧ Computable d ∧ ∀ c,
      0 < (f c).nGen ∧ 0 < (f c).totalWeight ∧ 0 < d c ∧
      (HaltsOnEmptyInput c → ∃ σ, Perfect (f c) σ) ∧
      (¬HaltsOnEmptyInput c → ∀ σ, 1 / (d c : ℝ) ≤ 1 - (f c).value σ)

theorem halting_reduction_var : HaltingReductionVar := by
  obtain ⟨f, hf, hr⟩ := halting_reduction
  refine ⟨f, fun _ => 2, hf, Computable.const 2, fun c => ?_⟩
  obtain ⟨hg, ht, hy, hn⟩ := hr c
  exact ⟨hg, ht, Nat.zero_lt_succ 1, hy, by simpa using hn⟩

end K2.FA

#print axioms K2.FA.primrec_compile
#print axioms K2.FA.compile_wellFormed
#print axioms K2.FA.lift_perfect
#print axioms K2.FA.complete
#print axioms K2.FA.sound_strategy
#print axioms K2.FA.sound
#print axioms K2.FA.of_tailored
#print axioms K2.FA.no_enumerated_separator
#print axioms K2.FA.halting_reduction_var

/-- info: 'K2.FA.halting_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2.FA.halting_reduction

/-- info: 'K2.FA.halting_reduction_coded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2.FA.halting_reduction_coded

end
