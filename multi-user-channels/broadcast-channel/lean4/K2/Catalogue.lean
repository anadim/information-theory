module

public import K2.Catalogue.Certificate
public import K2.Catalogue.Counts
public import K2.Catalogue.Printer

@[expose] public section

/-! Broadcast core, sections 1 and 2. A single directory serves every repetition
length. The finite action is used only to construct a strategy, never a game. -/

open scoped Classical
noncomputable section

namespace K2.Catalogue

open SubgroupTestValue (SubgroupTestData FiniteAction)

set_option synthInstance.maxSize 1536

def threshold (T : SubgroupTestData) (η : ℕ) : RatRep := ⟨false, 1, denominator T η - 1⟩

theorem threshold_eq (T : SubgroupTestData) (η : ℕ) :
    (threshold T η).toRat = u T.nGen (width T η) := by
  have h : 0 < denominator T η := by unfold denominator; positivity
  simp [threshold, RatRep.toRat, RatRep.den, u_fraction, Nat.sub_add_cancel h]

theorem primrec_threshold : Primrec₂ threshold :=
  (RatRep.primrec_mk.comp ((Primrec.const false).pair ((Primrec.const 1).pair
    (Primrec.nat_sub.comp (primrec_denominator.comp Primrec.fst Primrec.snd) (Primrec.const 1))))).to₂

theorem PortTest.honest_le_val {G H C : Type} [Fintype G] [Fintype H] [Fintype C]
    [Nonempty H] [Nonempty C] {D n : ℕ} (M : PortTest (Label G C D) H)
    (P : G → Equiv.Perm (Fin n)) (test : (↥(words G D) → Prop) → Prop) :
    M.honestValue P test ≤ (M.ratGame test).val n := by
  apply le_trans _ (M.score_le_val test n (report P D) (opposite P))
  exact (congrArg (fun inst : Fintype (Questions G (Fin n) C H) =>
    @avg _ inst (M.honestPay P test)) (Subsingleton.elim _ _)).le

theorem source_yes {T : SubgroupTestData} {η : ℕ} (C : SourceBook T η) (σ : FiniteAction T.nGen)
    (hy : ∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) :
    (u T.nGen (width T η) : ℝ)^σ.N ≤ (C.table.ratGame (accepts T)).val σ.N :=
  (source_honest C σ hy).trans (C.table.honest_le_val σ.σ (accepts T))

theorem source_root {T : SubgroupTestData} {η : ℕ} (C : SourceBook T η) (σ : FiniteAction T.nGen)
    (hy : ∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) :
    (u T.nGen (width T η) : ℝ) ≤ (C.table.ratGame (accepts T)).root :=
  RatFreeGame.le_root_of_pow_le_val _ σ.N_pos (Rat.cast_nonneg.mpr (u_pos _ _).le)
    (source_yes C σ hy)

/-- Broadcast core, §§1–2. Choose one certified catalogue before the action, the
restriction and the colors. The NO event is existence of any legal report. -/
theorem source_catalogue (T : SubgroupTestData) (η : ℕ) :
    let s := width T η
    ∃ C : SourceBook T η,
      Certificate (blockDot (scale s)) C.A C.θ ((3*scale s)^3) ((3*scale s)^4) ∧
      (∀ σ : FiniteAction T.nGen,
        (∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) →
        (u T.nGen s : ℝ)^σ.N ≤ (C.table.ratGame (accepts T)).val σ.N) ∧
      ∀ (σ : FiniteAction T.nGen) (J : Finset (Fin T.nGen × Fin σ.N)),
        (T.nGen * σ.N - J.card) * s^10 ≤ 2 * T.nGen * σ.N →
        (unsafeRoots σ.σ J (depth T)).card * s^9 ≤ 2 * σ.N ∧
        (∀ z : Fin σ.N → Palette s, ((eligible σ.σ J (accepts T) z).card : ℝ) ≤
          (2:ℝ) ^ (2 * (bits s:ℝ) * σ.N / (s:ℝ)^9)) ∧
        (0 < T.totalWeight → 0 < η → 1 / (η:ℝ) ≤ 1 - T.value σ →
          legalProbability (Palette s) σ.σ J (accepts T) ≤
            (2:ℝ) ^ (-((bits s:ℝ) * σ.N / (5 * (s:ℝ)^2)))) := by
  intro s
  obtain ⟨C,hC⟩ := source_certified T η
  refine ⟨C,hC,source_yes C,fun σ J hJ => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le (by decide) (width_min T η)
  have h := partial_bounds σ.σ J (accepts T) (C := Palette s) (Fintype.card_fin _) hs
    (width_words T η) (by simpa only [Fintype.card_fin] using hJ)
  rw [Fintype.card_fin] at h
  exact ⟨h.1,h.2,fun hw hη hgap => source_no T hw hη σ hgap J hJ⟩

theorem Directory.dimensions {G : Type} [Fintype G] {D s : ℕ}
    (C : Directory G D s) (test : (↥(words G D) → Prop) → Prop) (hs : 65536 ≤ s) :
    let R := C.table.ratGame test
    let h := handSize (Fintype.card G) s
    let c := 2 ^ bits s
    (R.qA, R.qB, R.aA, R.aB) = (c*h, h, c^wordCount (Fintype.card G) D*h, h) := by
  change (Fintype.card (AliceQ G (Palette s) (Half (Block (scale s)))),
    Fintype.card (Hands G (Half (Block (scale s)))),
    Fintype.card (AliceA G (Palette s) (Half (Block (scale s))) D),
    Fintype.card (Hands G (Half (Block (scale s))))) = _
  rw [Fintype.card_prod (Palette s), Fintype.card_prod (Chart G (Palette s) D),
    hands_card hs, Fintype.card_fun, Fintype.card_coe, words_count, Fintype.card_fin]

theorem source_dimensions {T : SubgroupTestData} {η : ℕ} (C : SourceBook T η) :
    let R := C.table.ratGame (accepts T)
    (R.qA, R.qB, R.aA, R.aB) = alphabets T η := by
  have h := C.dimensions (accepts T) (width_min T η)
  simp only [Fintype.card_fin] at h
  exact h

namespace Printer

def halfSize (s : ℕ) := 2 ^ (2 * (3*scale s)^4)

def number (T : SubgroupTestData) :
    Half (Block (scale (width T 2))) ≃ Fin (halfSize (width T 2)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, binary_card (E := Block _), block_rank (scale_large (width_min T 2)),
      ← pow_add, halfSize, two_mul])

def candidate (T : SubgroupTestData) (k : ℕ) :=
  table (number T) T (2^bits (width T 2)) (t := 2^scale (width T 2)) (by positivity) k

def family (T : SubgroupTestData) (k : ℕ) : RatFreeGame :=
  game (number T) T (c := 2^bits (width T 2)) (t := 2^scale (width T 2))
    (by positivity) (by unfold halfSize; positivity) (by positivity) k

open Primrec in
theorem primrec_family : Primrec₂ family := by
  have hs : Primrec fun p : SubgroupTestData × ℕ => width p.1 2 :=
    primrec_width.comp fst (const 2)
  have hr := primrec_scale.comp hs
  have hc := primrec_pow.comp (const 2) (primrec_bits.comp hs)
  have hq : Primrec fun p : SubgroupTestData × ℕ => halfSize (width p.1 2) :=
    primrec_pow.comp (const 2) (nat_mul.comp (const 2)
      (primrec_pow.comp (nat_mul.comp (const 3) hr) (const 4)))
  have hraw : Primrec fun p : SubgroupTestData × ℕ => (family p.1 p.2).toRaw := by
    refine (pr_flat fst hc hq (primrec_pow.comp (const 2) hr) snd).of_eq fun p => ?_
    exact (game_raw (number p.1) p.1 (by positivity)
      (by unfold halfSize; positivity) (by positivity) p.2).symm
  exact Primrec₂.encode_iff.mp (Primrec.encode.comp hraw).to₂

theorem floor_eq {s : ℕ} (hs : 65536 ≤ s) :
    floor (2^scale s) = (1 - (2:ℝ)⁻¹) * price (Extension (scale s)) (Secret (scale s)) ^ 2 := by
  rw [price_cube (field_cube (scale_large hs)), Fintype.card_fin, floor]

theorem candidate_yes (T : SubgroupTestData) (σ : FiniteAction T.nGen)
    (hy : ∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) (k : ℕ) :
    (u T.nGen (width T 2) : ℝ)^σ.N ≤ ((candidate T k).ratGame (accepts T)).val σ.N := by
  have hs := width_min T 2
  have h := (candidate T k).honest_score σ.σ (accepts T)
    (fun i => (accepts_iff T σ i).mpr fun c hc hp => hy c hc hp i)
    (palette_large hs (width_words T 2)) (floor_nonneg (2^scale (width T 2)))
    (sampled_floor (number T) (labelNo (D := (depth T).pred)) (by positivity) k)
  rw [Fintype.card_fin, Fintype.card_fin, floor_eq hs] at h
  rw [← benchmark_eq hs]
  refine le_trans ?_ ((candidate T k).honest_le_val σ.σ (accepts T))
  have hb := benchmark_le (le_refl 2) (price (Extension (scale (width T 2)))
    (Secret (scale (width T 2)))) T.nGen σ.N
  rw [Nat.cast_ofNat] at hb
  exact hb.trans h

theorem candidate_covers {T : SubgroupTestData} (C : SourceBook T 2) :
    ∃ k, candidate T k = C.table := by
  have hs := width_min T 2
  let B := physical (blockDot (scale (width T 2)))
  refine sampled_contains (number T) (labelNo (D := (depth T).pred)) labelNo_inj
    (t := 2^scale (width T 2)) (by positivity) C.table ?_ ?_
  · intro l x y
    let S := B.successes (chart C.A) C.θ l x y
    refine ⟨S.card, (Finset.card_le_univ S).trans_eq (Fintype.card_fin _), ?_⟩
    change (S.card:ℚ) / Fintype.card (Secret _) = _
    rw [Fintype.card_fin]
  · intro l
    rw [floor_eq hs]
    apply le_trans _ (B.edge_mean (chart C.A) C.θ l)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply sub_le_sub_left
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast port_large hs)

end Printer

/-- info: 'K2.Catalogue.source_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms source_catalogue

#print axioms source_yes
#print axioms source_root
#print axioms primrec_threshold
#print axioms source_dimensions
#print axioms Printer.primrec_family
#print axioms Printer.candidate_yes
#print axioms Printer.candidate_covers

end K2.Catalogue
