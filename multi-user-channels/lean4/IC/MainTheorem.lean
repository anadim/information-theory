module

public import IC.Defs
public import IC.ChannelAndConverse
public import K2.Defs
public import K2.ZPCtoFA

@[expose] public section

/-!
# Deterministic & General Two-User Interference Channel: Parallel Grouping Amplification & Main Theorems

This module provides:
1. **Section 8 `t`-parallel channel grouping amplification (`DetIC2.group W t`, i.e., `W^{\otimes t}`)**:
   - Computable parallel tensor product `DetIC2.tensor` and `t`-fold grouping `DetIC2.group`
     with primitive-recursive table certificates (`DetIC2.primrec₂_tensor`, `DetIC2.primrec₂_group`,
     `DetIC2.computable₂_group`).
   - Exact capacity-region scaling (`inICCapacityRegion_group`):
     `InICCapacityRegion (W.group t) R ↔ InICCapacityRegion W (R.1 / t, R.2 / t)` for `0 < t`.
   - Exact sum-capacity scaling (`icSumCapacity_group`):
     `ICSumCapacity (W.group t) = (t : ℝ) * ICSumCapacity W` for `0 < t`.
   - Exact zero-error sum-capacity scaling (`icZeroErrorSumCapacity_group`):
     `ICZeroErrorSumCapacity (W.group t) = (t : ℝ) * ICZeroErrorSumCapacity W` for `0 < t`.
2. **Reduction from a single-instance rational halting gap (`ICHaltingGap` / `ICFAReduction`) to
   all uncomputability, threshold-undecidability, Post's-theorem non-RE, and general DM-IC
   transfer theorems** (using `t`-parallel channel grouping amplification and
   `K2.FA.halting_reduction`).
3. **Section 7 Unconditional Assembly** (combining `IC.Channel` and `IC.ChannelAndConverse`):
   - `IC.IC_sum_capacity_uncomputable`
   - `IC.IC_zero_error_uncomputable`
   - `IC.IC_capacity_region_uncomputable`
   - `IC.no_computable_IC_alphabet_family`
   - Unconditional threshold/pair/finite-zero-error undecidability, Post's theorem
     (`IC.no_re_IC_zeroError_le`), El Gamal–Costa non-injectivity of `detIC2OfFA T` and its
     `t`-parallel groupings, and general rational 2-user DM-IC uncomputability.
-/

namespace IC

open scoped BigOperators Classical
open SubgroupTestValue (SubgroupTestData FiniteAction)

/-! ## Section 1: Section 8 `t`-Parallel Channel Grouping (`DetIC2.group`) -/

/-- Trivial 1-by-1 unit deterministic two-user interference channel (`W^{\otimes 0}`). -/
def DetIC2.unit : DetIC2 where
  a1 := 1
  a2 := 1
  b1 := 1
  b2 := 1
  a1_pos := Nat.one_pos
  a2_pos := Nat.one_pos
  b1_pos := Nat.one_pos
  b2_pos := Nat.one_pos
  f1 _ _ := 0
  f2 _ _ := 0

/-- Parallel product of two independent deterministic two-user interference channels. -/
def DetIC2.tensor (W₁ W₂ : DetIC2) : DetIC2 where
  a1 := W₁.a1 * W₂.a1
  a2 := W₁.a2 * W₂.a2
  b1 := W₁.b1 * W₂.b1
  b2 := W₁.b2 * W₂.b2
  a1_pos := Nat.mul_pos W₁.a1_pos W₂.a1_pos
  a2_pos := Nat.mul_pos W₁.a2_pos W₂.a2_pos
  b1_pos := Nat.mul_pos W₁.b1_pos W₂.b1_pos
  b2_pos := Nat.mul_pos W₁.b2_pos W₂.b2_pos
  f1 x y :=
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    finProdFinEquiv (W₁.f1 px.1 py.1, W₂.f1 px.2 py.2)
  f2 x y :=
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    finProdFinEquiv (W₁.f2 px.1 py.1, W₂.f2 px.2 py.2)

/-- Group `t` independent parallel uses of `W` into a single deterministic channel use
`W^{\otimes t}`. -/
def DetIC2.group (W : DetIC2) : ℕ → DetIC2
  | 0 => DetIC2.unit
  | t + 1 => (W.group t).tensor W

private lemma primrec_option_getD_pair :
    Primrec (fun o : Option (ℕ × ℕ) => o.getD (0, 0)) := by
  refine (Primrec.option_casesOn Primrec.id (Primrec.const (0, 0)) Primrec₂.right).of_eq fun o => ?_
  cases o <;> rfl

theorem DetIC2.primrec₂_tensor : Primrec₂ DetIC2.tensor := by
  have hd : Primrec fun p : DetIC2 × DetIC2 => (p.1.tensor p.2).dims := by
    have ha1 := Primrec.nat_mul.comp (primrec_a1.comp Primrec.fst) (primrec_a1.comp Primrec.snd)
    have ha2 := Primrec.nat_mul.comp (primrec_a2.comp Primrec.fst) (primrec_a2.comp Primrec.snd)
    have hb1 := Primrec.nat_mul.comp (primrec_b1.comp Primrec.fst) (primrec_b1.comp Primrec.snd)
    have hb2 := Primrec.nat_mul.comp (primrec_b2.comp Primrec.fst) (primrec_b2.comp Primrec.snd)
    exact ha1.pair (ha2.pair (hb1.pair hb2))
  let table : (DetIC2 × DetIC2) → ℕ × ℕ → ℕ × ℕ := fun p xy =>
    let x1 := xy.1 / p.2.a1
    let x2 := xy.1 % p.2.a1
    let y1 := xy.2 / p.2.a2
    let y2 := xy.2 % p.2.a2
    let o1 := (p.1.lookup (x1, y1)).getD (0, 0)
    let o2 := (p.2.lookup (x2, y2)).getD (0, 0)
    (o2.1 + p.2.b1 * o1.1, o2.2 + p.2.b2 * o1.2)
  have ht : Primrec₂ table := by
    have p1 : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have p2 : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have qx : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have qy : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have a1₂ : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.2.a1 :=
      primrec_a1.comp p2
    have a2₂ : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.2.a2 :=
      primrec_a2.comp p2
    have b1₂ : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.2.b1 :=
      primrec_b1.comp p2
    have b2₂ : Primrec fun q : (DetIC2 × DetIC2) × (ℕ × ℕ) => q.1.2.b2 :=
      primrec_b2.comp p2
    have x1 := Primrec.nat_div.comp qx a1₂
    have x2 := Primrec.nat_mod.comp qx a1₂
    have y1 := Primrec.nat_div.comp qy a2₂
    have y2 := Primrec.nat_mod.comp qy a2₂
    have o1 := primrec_option_getD_pair.comp (primrec₂_lookup.comp p1 (x1.pair y1))
    have o2 := primrec_option_getD_pair.comp (primrec₂_lookup.comp p2 (x2.pair y2))
    exact (Primrec.nat_add.comp (Primrec.fst.comp o2)
        (Primrec.nat_mul.comp b1₂ (Primrec.fst.comp o1))).pair
      (Primrec.nat_add.comp (Primrec.snd.comp o2)
        (Primrec.nat_mul.comp b2₂ (Primrec.snd.comp o1)))
  refine primrec_of_table (fun p : DetIC2 × DetIC2 => p.1.tensor p.2) hd ht ?_
  rintro ⟨W₁, W₂⟩ x y
  dsimp only [table, tensor]
  have hx1 : x.val / W₂.a1 = (finProdFinEquiv.symm x).1.val := rfl
  have hx2 : x.val % W₂.a1 = (finProdFinEquiv.symm x).2.val := rfl
  have hy1 : y.val / W₂.a2 = (finProdFinEquiv.symm y).1.val := rfl
  have hy2 : y.val % W₂.a2 = (finProdFinEquiv.symm y).2.val := rfl
  rw [hx1, hx2, hy1, hy2, lookup_fin, lookup_fin]
  rfl

theorem DetIC2.primrec₂_group : Primrec₂ DetIC2.group := by
  have hstep : Primrec₂ (fun (p : DetIC2 × ℕ) (ih : ℕ × DetIC2) => ih.2.tensor p.1) :=
    primrec₂_tensor.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const DetIC2.unit) hstep).of_eq ?_
  rintro ⟨W, t⟩
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (·.tensor W) ih

theorem DetIC2.computable₂_group : Computable₂ DetIC2.group :=
  DetIC2.primrec₂_group.to_comp

/-- Coordinate equivalence `(Fin t → α) × α ≃ (Fin (t + 1) → α)`. -/
def snocEquiv (α : Type*) (t : ℕ) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f

/-- Trivial equivalence `Fin 1 ≃ (Fin 0 → α)`. -/
def fin1EquivFin0Fun (α : Type*) : Fin 1 ≃ (Fin 0 → α) where
  toFun _ := Fin.elim0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := funext fun x => Fin.elim0 x

/-- Coordinate decomposition of the first input alphabet of `W.group t`. -/
def groupA1Equiv (W : DetIC2) : (t : ℕ) → Fin (W.group t).a1 ≃ (Fin t → Fin W.a1)
  | 0 => fin1EquivFin0Fun (Fin W.a1)
  | t + 1 =>
    finProdFinEquiv.symm.trans
      (((groupA1Equiv W t).prodCongr (Equiv.refl (Fin W.a1))).trans (snocEquiv (Fin W.a1) t))

/-- Coordinate decomposition of the second input alphabet of `W.group t`. -/
def groupA2Equiv (W : DetIC2) : (t : ℕ) → Fin (W.group t).a2 ≃ (Fin t → Fin W.a2)
  | 0 => fin1EquivFin0Fun (Fin W.a2)
  | t + 1 =>
    finProdFinEquiv.symm.trans
      (((groupA2Equiv W t).prodCongr (Equiv.refl (Fin W.a2))).trans (snocEquiv (Fin W.a2) t))

/-- Coordinate decomposition of the first output alphabet of `W.group t`. -/
def groupB1Equiv (W : DetIC2) : (t : ℕ) → Fin (W.group t).b1 ≃ (Fin t → Fin W.b1)
  | 0 => fin1EquivFin0Fun (Fin W.b1)
  | t + 1 =>
    finProdFinEquiv.symm.trans
      (((groupB1Equiv W t).prodCongr (Equiv.refl (Fin W.b1))).trans (snocEquiv (Fin W.b1) t))

/-- Coordinate decomposition of the second output alphabet of `W.group t`. -/
def groupB2Equiv (W : DetIC2) : (t : ℕ) → Fin (W.group t).b2 ≃ (Fin t → Fin W.b2)
  | 0 => fin1EquivFin0Fun (Fin W.b2)
  | t + 1 =>
    finProdFinEquiv.symm.trans
      (((groupB2Equiv W t).prodCongr (Equiv.refl (Fin W.b2))).trans (snocEquiv (Fin W.b2) t))

theorem groupB1Equiv_f1 (W : DetIC2) :
    ∀ (t : ℕ) (x : Fin (W.group t).a1) (y : Fin (W.group t).a2) (k : Fin t),
      groupB1Equiv W t ((W.group t).f1 x y) k =
        W.f1 (groupA1Equiv W t x k) (groupA2Equiv W t y k)
  | 0, _, _, k => Fin.elim0 k
  | t + 1, x, y, k => by
    let px : Fin (W.group t).a1 × Fin W.a1 := finProdFinEquiv.symm x
    let py : Fin (W.group t).a2 × Fin W.a2 := finProdFinEquiv.symm y
    let q : Fin ((W.group t).b1 * W.b1) :=
      finProdFinEquiv ((W.group t).f1 px.1 py.1, W.f1 px.2 py.2)
    have hq : finProdFinEquiv.symm q = ((W.group t).f1 px.1 py.1, W.f1 px.2 py.2) :=
      Equiv.symm_apply_apply _ _
    have hL0 : groupB1Equiv W (t + 1) q k =
        Fin.snoc (α := fun _ => Fin W.b1) (groupB1Equiv W t (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2 k := rfl
    have hR1 : groupA1Equiv W (t + 1) x k =
        Fin.snoc (α := fun _ => Fin W.a1) (groupA1Equiv W t px.1) px.2 k := rfl
    have hR2 : groupA2Equiv W (t + 1) y k =
        Fin.snoc (α := fun _ => Fin W.a2) (groupA2Equiv W t py.1) py.2 k := rfl
    change groupB1Equiv W (t + 1) q k = _
    rw [hL0, hq, hR1, hR2]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp
    · simp only [Fin.snoc_castSucc]
      exact groupB1Equiv_f1 W t px.1 py.1 i

theorem groupB2Equiv_f2 (W : DetIC2) :
    ∀ (t : ℕ) (x : Fin (W.group t).a1) (y : Fin (W.group t).a2) (k : Fin t),
      groupB2Equiv W t ((W.group t).f2 x y) k =
        W.f2 (groupA1Equiv W t x k) (groupA2Equiv W t y k)
  | 0, _, _, k => Fin.elim0 k
  | t + 1, x, y, k => by
    let px : Fin (W.group t).a1 × Fin W.a1 := finProdFinEquiv.symm x
    let py : Fin (W.group t).a2 × Fin W.a2 := finProdFinEquiv.symm y
    let q : Fin ((W.group t).b2 * W.b2) :=
      finProdFinEquiv ((W.group t).f2 px.1 py.1, W.f2 px.2 py.2)
    have hq : finProdFinEquiv.symm q = ((W.group t).f2 px.1 py.1, W.f2 px.2 py.2) :=
      Equiv.symm_apply_apply _ _
    have hL0 : groupB2Equiv W (t + 1) q k =
        Fin.snoc (α := fun _ => Fin W.b2) (groupB2Equiv W t (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2 k := rfl
    have hR1 : groupA1Equiv W (t + 1) x k =
        Fin.snoc (α := fun _ => Fin W.a1) (groupA1Equiv W t px.1) px.2 k := rfl
    have hR2 : groupA2Equiv W (t + 1) y k =
        Fin.snoc (α := fun _ => Fin W.a2) (groupA2Equiv W t py.1) py.2 k := rfl
    change groupB2Equiv W (t + 1) q k = _
    rw [hL0, hq, hR1, hR2]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp
    · simp only [Fin.snoc_castSucc]
      exact groupB2Equiv_f2 W t px.1 py.1 i

/-! ### Code Transformations Between `W` and `W.group t` -/

/-- Run `t` independent parallel copies of a length-`n` code `C` over `W.group t`. -/
def ICCode.parPow {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) (t : ℕ) :
    ICCode (W.group t) n (M1 ^ t) (M2 ^ t) where
  enc1 i s := (groupA1Equiv W t).symm fun k => C.enc1 (finFunctionFinEquiv.symm i k) s
  enc2 j s := (groupA2Equiv W t).symm fun k => C.enc2 (finFunctionFinEquiv.symm j k) s
  dec1 y := finFunctionFinEquiv fun k => C.dec1 fun s => groupB1Equiv W t (y s) k
  dec2 y := finFunctionFinEquiv fun k => C.dec2 fun s => groupB2Equiv W t (y s) k

theorem ICCode.correct_parPow {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) (t : ℕ)
    (i : Fin (M1 ^ t)) (j : Fin (M2 ^ t)) :
    (C.parPow t).Correct i j ↔
      ∀ k : Fin t, C.Correct (finFunctionFinEquiv.symm i k) (finFunctionFinEquiv.symm j k) := by
  unfold ICCode.Correct
  have h1 : (C.parPow t).dec1 ((C.parPow t).out1 i j) = i ↔
      ∀ k : Fin t,
        C.dec1 (C.out1 (finFunctionFinEquiv.symm i k) (finFunctionFinEquiv.symm j k)) =
          finFunctionFinEquiv.symm i k := by
    rw [← finFunctionFinEquiv.symm.injective.eq_iff]
    simp only [parPow, out1, groupB1Equiv_f1, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact funext_iff
  have h2 : (C.parPow t).dec2 ((C.parPow t).out2 i j) = j ↔
      ∀ k : Fin t,
        C.dec2 (C.out2 (finFunctionFinEquiv.symm i k) (finFunctionFinEquiv.symm j k)) =
          finFunctionFinEquiv.symm j k := by
    rw [← finFunctionFinEquiv.symm.injective.eq_iff]
    simp only [parPow, out2, groupB2Equiv_f2, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact funext_iff
  rw [h1, h2, ← forall_and]

theorem ICCode.zeroError_parPow {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) (t : ℕ)
    (hz : C.ZeroError) : (C.parPow t).ZeroError := fun i j =>
  (C.correct_parPow t i j).mpr fun _k => hz _ _

private lemma one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ t : ℕ, 1 - (1 - x) ^ t ≤ (t : ℝ) * x
  | 0 => by simp
  | t + 1 => by
    have ih := one_sub_one_sub_pow_le hx0 hx1 t
    have hpow : (1 - x) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : (1 - x) ^ t * x ≤ x := by nlinarith
    push_cast
    rw [pow_succ]
    linarith

theorem ICCode.avgJointError_parPow_le {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) (t : ℕ) :
    (C.parPow t).avgJointError ≤ (t : ℝ) * C.avgJointError := by
  have hM1 : 0 < M1 := C.M1_pos
  have hM2 : 0 < M2 := C.M2_pos
  have hden : (0 : ℝ) < (M1 : ℝ) * M2 := mul_pos (Nat.cast_pos.mpr hM1) (Nat.cast_pos.mpr hM2)
  have hdenT : (0 : ℝ) < ((M1 ^ t : ℕ) : ℝ) * ((M2 ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← mul_pow]
    exact pow_pos hden t
  let good : Finset (Fin M1 × Fin M2) := Finset.univ.filter fun p => C.Correct p.1 p.2
  let goodT : Finset (Fin (M1 ^ t) × Fin (M2 ^ t)) :=
    Finset.univ.filter fun p => (C.parPow t).Correct p.1 p.2
  have hcard : goodT.card = good.card ^ t := by
    let e : { p : Fin (M1 ^ t) × Fin (M2 ^ t) // (C.parPow t).Correct p.1 p.2 } ≃
        (Fin t → { q : Fin M1 × Fin M2 // C.Correct q.1 q.2 }) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ k =>
          ⟨(finFunctionFinEquiv.symm i k, finFunctionFinEquiv.symm j k),
            (C.correct_parPow t i j).mp hij k⟩
        invFun := fun f =>
          ⟨(finFunctionFinEquiv (fun k => (f k).1.1), finFunctionFinEquiv (fun k => (f k).1.2)),
            (C.correct_parPow t _ _).mpr fun k => by
              simp only [Equiv.symm_apply_apply]
              exact (f k).2⟩
        left_inv := fun ⟨⟨i, j⟩, _⟩ => by
          apply Subtype.ext
          exact Prod.ext (by simp) (by simp)
        right_inv := fun f => by
          funext k
          apply Subtype.ext
          simp }
    have hc := Fintype.card_congr e
    simpa [good, goodT, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] using hc
  have hpart : good.card + C.errors.card = M1 * M2 := by
    have hunion : good ∪ C.errors = Finset.univ := by
      ext p; simp [good, ICCode.errors, em]
    have hdisj : Disjoint good C.errors := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [good, ICCode.errors, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp2 hp1
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  have hpartT : goodT.card + (C.parPow t).errors.card = M1 ^ t * M2 ^ t := by
    have hunion : goodT ∪ (C.parPow t).errors = Finset.univ := by
      ext p; simp [goodT, ICCode.errors, em]
    have hdisj : Disjoint goodT (C.parPow t).errors := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [goodT, ICCode.errors, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp2 hp1
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  have h1sub : 1 - C.avgJointError = (good.card : ℝ) / ((M1 : ℝ) * M2) := by
    unfold ICCode.avgJointError
    have hp : (good.card : ℝ) + (C.errors.card : ℝ) = (M1 : ℝ) * M2 := by exact_mod_cast hpart
    rw [one_sub_div hden.ne']
    congr 1
    linarith
  have h1subT : 1 - (C.parPow t).avgJointError = (1 - C.avgJointError) ^ t := by
    rw [h1sub]
    unfold ICCode.avgJointError
    have hp : (goodT.card : ℝ) + ((C.parPow t).errors.card : ℝ) =
        ((M1 ^ t : ℕ) : ℝ) * ((M2 ^ t : ℕ) : ℝ) := by exact_mod_cast hpartT
    rw [one_sub_div hdenT.ne', div_pow]
    have hnum : ((M1 ^ t : ℕ) : ℝ) * ((M2 ^ t : ℕ) : ℝ) - ((C.parPow t).errors.card : ℝ) =
        (good.card : ℝ) ^ t := by
      have : (goodT.card : ℝ) = (good.card : ℝ) ^ t := by exact_mod_cast hcard
      linarith
    rw [hnum, Nat.cast_pow, Nat.cast_pow, ← mul_pow]
  have hle := one_sub_one_sub_pow_le C.avgJointError_nonneg C.avgJointError_le_one t
  linarith

/-- Flatten a length-`m` code over `W.group t` into a length-`(m * t)` code over `W`. -/
def ICCode.flatten {W : DetIC2} {t m M1 M2 : ℕ} (C : ICCode (W.group t) m M1 M2) :
    ICCode W (m * t) M1 M2 where
  enc1 i u := groupA1Equiv W t (C.enc1 i (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2
  enc2 j u := groupA2Equiv W t (C.enc2 j (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2
  dec1 y := C.dec1 fun s => (groupB1Equiv W t).symm fun k => y (finProdFinEquiv (s, k))
  dec2 y := C.dec2 fun s => (groupB2Equiv W t).symm fun k => y (finProdFinEquiv (s, k))

@[simp] theorem ICCode.correct_flatten {W : DetIC2} {t m M1 M2 : ℕ}
    (C : ICCode (W.group t) m M1 M2) (i : Fin M1) (j : Fin M2) :
    C.flatten.Correct i j ↔ C.Correct i j := by
  have h1 : C.flatten.dec1 (C.flatten.out1 i j) = C.dec1 (C.out1 i j) := by
    dsimp only [flatten, out1]
    congr 1
    funext s
    apply (groupB1Equiv W t).injective
    simp only [Equiv.apply_symm_apply]
    funext k
    simp only [Equiv.symm_apply_apply]
    exact (groupB1Equiv_f1 W t _ _ k).symm
  have h2 : C.flatten.dec2 (C.flatten.out2 i j) = C.dec2 (C.out2 i j) := by
    dsimp only [flatten, out2]
    congr 1
    funext s
    apply (groupB2Equiv W t).injective
    simp only [Equiv.apply_symm_apply]
    funext k
    simp only [Equiv.symm_apply_apply]
    exact (groupB2Equiv_f2 W t _ _ k).symm
  simp only [Correct, h1, h2]

theorem ICCode.zeroError_flatten {W : DetIC2} {t m M1 M2 : ℕ}
    (C : ICCode (W.group t) m M1 M2) (hz : C.ZeroError) : C.flatten.ZeroError := fun i j =>
  (C.correct_flatten i j).mpr (hz i j)

@[simp] theorem ICCode.avgJointError_flatten {W : DetIC2} {t m M1 M2 : ℕ}
    (C : ICCode (W.group t) m M1 M2) : C.flatten.avgJointError = C.avgJointError := by
  simp only [avgJointError, errors, correct_flatten]

/-! ### Exact Scaling of Capacity Region, Sum Capacity, and Zero-Error Sum Capacity -/

/-- Grouping `t ≥ 1` uses of `W` scales the capacity region by exactly `t`. -/
theorem inICCapacityRegion_group (W : DetIC2) {t : ℕ} (ht : 0 < t) (R : ℝ × ℝ) :
    InICCapacityRegion (W.group t) R ↔ InICCapacityRegion W (R.1 / t, R.2 / t) := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have htge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  constructor
  · rintro ⟨hR1, hR2, hach⟩
    refine ⟨div_nonneg hR1 htpos.le, div_nonneg hR2 htpos.le, fun ε hε => ?_⟩
    obtain ⟨M₀, hM₀⟩ := hach (ε / 2) (by linarith)
    let N := max (max M₀ 1 * t + t) (Nat.ceil (2 * (R.1 + R.2) / ε) + 1)
    refine ⟨N, fun n hnN hn0 => ?_⟩
    let m := n / t
    let r := n % t
    have hm_ge_M₀ : M₀ ≤ m := by
      have h1 : max M₀ 1 * t ≤ n := by
        have : max M₀ 1 * t + t ≤ n := le_trans (le_max_left _ _) hnN
        omega
      exact le_trans (le_max_left M₀ 1) ((Nat.le_div_iff_mul_le ht).mpr h1)
    have hm_pos : 0 < m := by
      have h1 : 1 * t ≤ n := by
        have : max M₀ 1 * t + t ≤ n := le_trans (le_max_left _ _) hnN
        have h2 : 1 ≤ max M₀ 1 := le_max_right _ _
        nlinarith
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one ((Nat.le_div_iff_mul_le ht).mpr h1)
    obtain ⟨M1, M2, C, h1, h2, hr1, hr2, herr⟩ := hM₀ m hm_ge_M₀ hm_pos
    have hmt_le : m * t ≤ n := Nat.div_mul_le_self n t
    let C' : ICCode W n M1 M2 := C.flatten.pad hmt_le
    have herr' : C'.avgJointError ≤ ε := by
      rw [ICCode.avgJointError_pad, ICCode.avgJointError_flatten]
      linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmr_eq : (m : ℝ) * (t : ℝ) + (r : ℝ) = (n : ℝ) := by
      have hdm : t * m + r = n := Nat.div_add_mod n t
      have : m * t + r = n := by rw [Nat.mul_comm]; exact hdm
      exact_mod_cast this
    have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt (Nat.mod_lt n ht)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hsum_loss : (R.1 + R.2) / (n : ℝ) ≤ ε / 2 := by
      have hceil : 2 * (R.1 + R.2) / ε ≤ (n : ℝ) := by
        have h1' : 2 * (R.1 + R.2) / ε ≤ (Nat.ceil (2 * (R.1 + R.2) / ε) : ℝ) := Nat.le_ceil _
        have h2' : (Nat.ceil (2 * (R.1 + R.2) / ε) : ℝ) ≤ (n : ℝ) := by
          have : Nat.ceil (2 * (R.1 + R.2) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hnN
          exact_mod_cast (by omega : Nat.ceil (2 * (R.1 + R.2) / ε) ≤ n)
        linarith
      rw [div_le_iff₀ hnpos]
      have := (div_le_iff₀ hε).mp hceil
      linarith
    have hstep : ∀ x : ℝ, 0 ≤ x → x / (n : ℝ) ≤ ε / 2 →
        ∀ L : ℝ, x - ε / 2 ≤ L / (m : ℝ) → x / (t : ℝ) - ε ≤ L / (n : ℝ) := by
      intro x hx0 hxn L hL
      have hmL : (m : ℝ) * (x - ε / 2) ≤ L := by
        have := (le_div_iff₀ hmpos).mp hL
        linarith
      have hdivL : ((m : ℝ) / (n : ℝ)) * (x - ε / 2) ≤ L / (n : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hmL hnpos.le
      have hid : ((m : ℝ) / (n : ℝ)) * (x - ε / 2) =
          x / (t : ℝ) - (ε / 2) / (t : ℝ) - ((r : ℝ) / ((n : ℝ) * (t : ℝ))) * x +
            ((r : ℝ) / ((n : ℝ) * (t : ℝ))) * (ε / 2) := by
        have hmt : (m : ℝ) = ((n : ℝ) - (r : ℝ)) / (t : ℝ) := by
          rw [eq_div_iff htpos.ne']; linarith
        rw [hmt]
        field_simp
        ring
      have hterm1 : (ε / 2) / (t : ℝ) ≤ ε / 2 := div_le_self (by linarith) htge1
      have hterm2 : ((r : ℝ) / ((n : ℝ) * (t : ℝ))) * x ≤ x / (n : ℝ) := by
        have hfrac : (r : ℝ) / ((n : ℝ) * (t : ℝ)) ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hnpos htpos) hnpos]
          nlinarith
        have := mul_le_mul_of_nonneg_right hfrac hx0
        simpa [one_div, inv_mul_eq_div] using this
      have hterm3 : 0 ≤ ((r : ℝ) / ((n : ℝ) * (t : ℝ))) * (ε / 2) := by positivity
      linarith
    refine ⟨M1, M2, C', h1, h2, ?_, ?_, herr'⟩
    · exact hstep R.1 hR1 (by
        have : R.1 / (n : ℝ) ≤ (R.1 + R.2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hnpos.le
        linarith) _ hr1
    · exact hstep R.2 hR2 (by
        have : R.2 / (n : ℝ) ≤ (R.1 + R.2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hnpos.le
        linarith) _ hr2
  · rintro ⟨hR1, hR2, hach⟩
    have hR1' : 0 ≤ R.1 := by
      have := mul_nonneg hR1 htpos.le
      rwa [div_mul_cancel₀ _ htpos.ne'] at this
    have hR2' : 0 ≤ R.2 := by
      have := mul_nonneg hR2 htpos.le
      rwa [div_mul_cancel₀ _ htpos.ne'] at this
    refine ⟨hR1', hR2', fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hach (ε / t) (div_pos hε htpos)
    refine ⟨N, fun n hnN hn0 => ?_⟩
    obtain ⟨M1, M2, C, h1, h2, hr1, hr2, herr⟩ := hN n hnN hn0
    refine ⟨M1 ^ t, M2 ^ t, C.parPow t, pow_pos h1 t, pow_pos h2 t, ?_, ?_, ?_⟩
    · rw [Nat.cast_pow, Real.logb_pow, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hr1 htpos.le
      have hmul : (t : ℝ) * (R.1 / (t : ℝ) - ε / (t : ℝ)) = R.1 - ε := by
        field_simp
      linarith
    · rw [Nat.cast_pow, Real.logb_pow, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hr2 htpos.le
      have hmul : (t : ℝ) * (R.2 / (t : ℝ) - ε / (t : ℝ)) = R.2 - ε := by
        field_simp
      linarith
    · calc (C.parPow t).avgJointError
          ≤ (t : ℝ) * C.avgJointError := C.avgJointError_parPow_le t
        _ ≤ (t : ℝ) * (ε / (t : ℝ)) := mul_le_mul_of_nonneg_left herr htpos.le
        _ = ε := mul_div_cancel₀ ε htpos.ne'

/-- **Section 8 Average-Error Grouping Amplification**:
`ICSumCapacity (W.group t) = t * ICSumCapacity W` for every `t > 0`. -/
theorem icSumCapacity_group (W : DetIC2) {t : ℕ} (ht : 0 < t) :
    ICSumCapacity (W.group t) = (t : ℝ) * ICSumCapacity W := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  apply le_antisymm
  · refine csSup_le (icSumCapacity_nonempty (W.group t)) ?_
    rintro s ⟨R, hR, rfl⟩
    have hW := (inICCapacityRegion_group W ht R).mp hR
    have hle : R.1 / (t : ℝ) + R.2 / (t : ℝ) ≤ ICSumCapacity W :=
      le_icSumCapacity hW
    have := mul_le_mul_of_nonneg_left hle htpos.le
    have hmul : (t : ℝ) * (R.1 / (t : ℝ) + R.2 / (t : ℝ)) = R.1 + R.2 := by
      field_simp
    linarith
  · rw [← le_div_iff₀' htpos]
    refine csSup_le (icSumCapacity_nonempty W) ?_
    rintro s ⟨R, hR, rfl⟩
    have hG : InICCapacityRegion (W.group t) ((t : ℝ) * R.1, (t : ℝ) * R.2) := by
      rw [inICCapacityRegion_group W ht]
      simpa [mul_div_cancel_left₀ _ htpos.ne'] using hR
    have hle : (t : ℝ) * R.1 + (t : ℝ) * R.2 ≤ ICSumCapacity (W.group t) :=
      le_icSumCapacity hG
    rw [le_div_iff₀' htpos]
    linarith

/-- **Section 8 Zero-Error Grouping Amplification**:
`ICZeroErrorSumCapacity (W.group t) = t * ICZeroErrorSumCapacity W` for every `t > 0`. -/
theorem icZeroErrorSumCapacity_group (W : DetIC2) {t : ℕ} (ht : 0 < t) :
    ICZeroErrorSumCapacity (W.group t) = (t : ℝ) * ICZeroErrorSumCapacity W := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  apply le_antisymm
  · refine csSup_le (icZeroErrorSumCapacity_nonempty (W.group t)) ?_
    rintro s ⟨m, M1, M2, C, hm, _h1, _h2, hz, rfl⟩
    have hmem : Real.logb 2 M1 / ((m * t : ℕ) : ℝ) + Real.logb 2 M2 / ((m * t : ℕ) : ℝ) ≤
        ICZeroErrorSumCapacity W :=
      le_icZeroErrorSumCapacity (C := C.flatten) (Nat.mul_pos hm ht) (C.zeroError_flatten hz)
    have := mul_le_mul_of_nonneg_left hmem htpos.le
    have hmul : (t : ℝ) * (Real.logb 2 M1 / ((m * t : ℕ) : ℝ) +
        Real.logb 2 M2 / ((m * t : ℕ) : ℝ)) =
        Real.logb 2 M1 / (m : ℝ) + Real.logb 2 M2 / (m : ℝ) := by
      rw [Nat.cast_mul]
      field_simp
    linarith
  · rw [← le_div_iff₀' htpos]
    refine csSup_le (icZeroErrorSumCapacity_nonempty W) ?_
    rintro s ⟨n, M1, M2, C, hn, _h1, _h2, hz, rfl⟩
    have hmem : Real.logb 2 ((M1 ^ t : ℕ) : ℝ) / (n : ℝ) +
        Real.logb 2 ((M2 ^ t : ℕ) : ℝ) / (n : ℝ) ≤ ICZeroErrorSumCapacity (W.group t) :=
      le_icZeroErrorSumCapacity (C := C.parPow t) hn (C.zeroError_parPow t hz)
    rw [Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow] at hmem
    rw [le_div_iff₀' htpos]
    have hmul : (t : ℝ) * (Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ)) =
        (t : ℝ) * Real.logb 2 (M1 : ℝ) / (n : ℝ) + (t : ℝ) * Real.logb 2 (M2 : ℝ) / (n : ℝ) := by
      ring
    linarith

/-- The 1-by-1 unit channel has zero average-error sum capacity. -/
theorem icSumCapacity_unit : ICSumCapacity DetIC2.unit = 0 := by
  apply le_antisymm
  · refine csSup_le (icSumCapacity_nonempty DetIC2.unit) ?_
    rintro s ⟨R, hR, rfl⟩
    have hle := hR.sum_le
    simpa [DetIC2.unit] using hle
  · exact icSumCapacity_nonneg DetIC2.unit

/-- The 1-by-1 unit channel has zero zero-error sum capacity. -/
theorem icZeroErrorSumCapacity_unit : ICZeroErrorSumCapacity DetIC2.unit = 0 :=
  le_antisymm ((icZeroErrorSumCapacity_le_icSumCapacity DetIC2.unit).trans_eq icSumCapacity_unit)
    (icZeroErrorSumCapacity_nonneg DetIC2.unit)

/-- `ICSumCapacity (W.group t) = t * ICSumCapacity W` for all `t : ℕ` (including `t = 0`). -/
theorem icSumCapacity_group_all (W : DetIC2) :
    ∀ t : ℕ, ICSumCapacity (W.group t) = (t : ℝ) * ICSumCapacity W
  | 0 => by simp [DetIC2.group, icSumCapacity_unit]
  | t + 1 => icSumCapacity_group W (Nat.succ_pos t)

/-- `ICZeroErrorSumCapacity (W.group t) = t * ICZeroErrorSumCapacity W` for all `t : ℕ`
(including `t = 0`). -/
theorem icZeroErrorSumCapacity_group_all (W : DetIC2) :
    ∀ t : ℕ, ICZeroErrorSumCapacity (W.group t) = (t : ℝ) * ICZeroErrorSumCapacity W
  | 0 => by simp [DetIC2.group, icZeroErrorSumCapacity_unit]
  | t + 1 => icZeroErrorSumCapacity_group W (Nat.succ_pos t)

/-! ## Section 3: Halting-Gap Amplification & Generic Uncomputability Reductions -/

/-- Finite positive-length zero-error attainment of a natural rate pair `(R1, R2)` by an
exact power-of-two Cartesian product code (`M1 = 2^(n * R1)`, `M2 = 2^(n * R2)`). -/
def HasFiniteZeroErrorPow2Code (W : DetIC2) (R1 R2 : ℕ) : Prop :=
  ∃ (n : ℕ) (C : ICCode W n (2 ^ (n * R1)) (2 ^ (n * R2))), 0 < n ∧ C.ZeroError

/-- Finite positive-length zero-error attainment of a real rate pair `(R1, R2)`. -/
def HasFiniteZeroErrorCode (W : DetIC2) (R1 R2 : ℝ) : Prop :=
  ∃ (n M1 M2 : ℕ) (C : ICCode W n M1 M2),
    0 < n ∧ 0 < M1 ∧ 0 < M2 ∧ C.ZeroError ∧
    R1 ≤ Real.logb 2 M1 / n ∧ R2 ≤ Real.logb 2 M2 / n

private lemma logb_two_pow_mul_div {n R : ℕ} (hn : 0 < n) :
    Real.logb 2 ((2 ^ (n * R) : ℕ) : ℝ) / (n : ℝ) = (R : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem HasFiniteZeroErrorPow2Code.hasFiniteZeroErrorCode {W : DetIC2} {R1 R2 : ℕ}
    (h : HasFiniteZeroErrorPow2Code W R1 R2) :
    HasFiniteZeroErrorCode W (R1 : ℝ) (R2 : ℝ) := by
  obtain ⟨n, C, hn, hz⟩ := h
  exact ⟨n, 2 ^ (n * R1), 2 ^ (n * R2), C, hn, Nat.two_pow_pos _, Nat.two_pow_pos _, hz,
    (logb_two_pow_mul_div hn).ge, (logb_two_pow_mul_div hn).ge⟩

theorem HasFiniteZeroErrorPow2Code.inICCapacityRegion {W : DetIC2} {R1 R2 : ℕ}
    (h : HasFiniteZeroErrorPow2Code W R1 R2) :
    InICCapacityRegion W ((R1 : ℝ), (R2 : ℝ)) := by
  obtain ⟨n, C, hn, hz⟩ := h
  have hmem := C.inICCapacityRegion_of_zeroError hn hz
  rwa [logb_two_pow_mul_div hn, logb_two_pow_mul_div hn] at hmem

theorem HasFiniteZeroErrorCode.sum_le_icZeroErrorSumCapacity {W : DetIC2} {R1 R2 : ℝ}
    (h : HasFiniteZeroErrorCode W R1 R2) :
    R1 + R2 ≤ ICZeroErrorSumCapacity W := by
  obtain ⟨n, M1, M2, C, hn, _h1, _h2, hz, hr1, hr2⟩ := h
  exact (add_le_add hr1 hr2).trans (le_icZeroErrorSumCapacity hn hz)

theorem HasFiniteZeroErrorPow2Code.sum_le_icZeroErrorSumCapacity {W : DetIC2} {R1 R2 : ℕ}
    (h : HasFiniteZeroErrorPow2Code W R1 R2) :
    ((R1 + R2 : ℕ) : ℝ) ≤ ICZeroErrorSumCapacity W := by
  push_cast
  exact h.hasFiniteZeroErrorCode.sum_le_icZeroErrorSumCapacity

/-- Single-instance computable rational halting gap for deterministic two-user interference
channels: on halting `c`, `ICZeroErrorSumCapacity (chan c) ≥ B c`; on nonhalting `c`,
`ICSumCapacity (chan c) ≤ B c - epsNum c / epsDen c` with computable positive integers
`epsNum c, epsDen c`. Section 8's `t`-parallel grouping amplifies this into any fixed
additive error `E > 0`. -/
def ICHaltingGap : Prop :=
  ∃ (chan : Nat.Partrec.Code → DetIC2)
    (B epsNum epsDen : Nat.Partrec.Code → ℕ),
    Computable chan ∧ Computable B ∧ Computable epsNum ∧ Computable epsDen ∧
    ∀ c : Nat.Partrec.Code,
      0 < epsNum c ∧ 0 < epsDen c ∧
      (K2.HaltsOnEmptyInput c →
        (B c : ℝ) ≤ ICZeroErrorSumCapacity (chan c)) ∧
      (¬ K2.HaltsOnEmptyInput c →
        ICSumCapacity (chan c) ≤ (B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ))

/-- Pointwise finite-action to deterministic two-user interference channel reduction
(Sections 2–7 of `two-user-interference.md`). Composes directly with `K2.FA.halting_reduction`
(in its `WellFormed` form `K2.FA.of_tailored_wellFormed`). -/
def ICFAReduction : Prop :=
  ∃ (detIC2OfFA : SubgroupTestData → DetIC2)
    (B epsNum epsDen : SubgroupTestData → ℕ),
    Computable detIC2OfFA ∧ Computable B ∧ Computable epsNum ∧ Computable epsDen ∧
    ∀ T : SubgroupTestData, K2.FA.WellFormed T →
      0 < epsNum T ∧ 0 < epsDen T ∧
      ((∃ σ : FiniteAction T.nGen, K2.FA.Perfect T σ) →
        (B T : ℝ) ≤ ICZeroErrorSumCapacity (detIC2OfFA T)) ∧
      ((∀ σ : FiniteAction T.nGen, (1 : ℝ) / 2 ≤ 1 - T.value σ) →
        ICSumCapacity (detIC2OfFA T) ≤ (B T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ))

/-- Compose any pointwise FA-to-IC reduction with `K2.FA` to obtain `ICHaltingGap`. -/
theorem icHaltingGap_of_faReduction (hred : ICFAReduction) : ICHaltingGap := by
  obtain ⟨detIC2OfFA, B, epsNum, epsDen, hchan, hB, heN, heD, hspec⟩ := hred
  obtain ⟨f, hf, hfa⟩ := K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨detIC2OfFA ∘ f, B ∘ f, epsNum ∘ f, epsDen ∘ f,
    hchan.comp hf, hB.comp hf, heN.comp hf, heD.comp hf, fun c => ?_⟩
  obtain ⟨hwf, hyes_fa, hno_fa⟩ := hfa c
  obtain ⟨heNpos, heDpos, hyes_ic, hno_ic⟩ := hspec (f c) hwf
  exact ⟨heNpos, heDpos, fun hh => hyes_ic (hyes_fa hh), fun hnh => hno_ic (hno_fa hnh)⟩

/-- Bridge between `ICRat` (`Bool × ℕ × ℕ`) and `K2.RatRep`. -/
private def icRatToK2 (q : ICRat) : K2.RatRep := K2.RatRep.equivTriple.symm q

private lemma primrec_icRatToK2 : Primrec icRatToK2 := Primrec.of_equiv_symm

private lemma icRatToK2_toReal (q : ICRat) : (icRatToK2 q).toReal = q.toReal := rfl

private lemma primrec_k2ToICRat : Primrec (K2.RatRep.equivTriple : K2.RatRep → ICRat) :=
  Primrec.of_equiv

/-- Shared decision-contradiction core for any capacity functional `Φ : DetIC2 → ℝ`
sandwiched between `ICZeroErrorSumCapacity` and `ICSumCapacity` and scaling linearly
under `DetIC2.group`. -/
private theorem uncomputable_of_grouped_gap
    (hgap : ICHaltingGap)
    (Φ : DetIC2 → ℝ)
    (hscale : ∀ W (t : ℕ), 0 < t → Φ (W.group t) = (t : ℝ) * Φ W)
    (hlo_bound : ∀ W, ICZeroErrorSumCapacity W ≤ Φ W)
    (hhi_bound : ∀ W, Φ W ≤ ICSumCapacity W) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
      ∀ W, |(f W).toReal - Φ W| ≤ ε := by
  obtain ⟨chan, B, epsNum, epsDen, hchan, hB, heN, heD, hspec⟩ := hgap
  intro ε hε ⟨f, hf, happrox⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  let t : Nat.Partrec.Code → ℕ := fun c => (2 * m + 1) * epsDen c
  have ht_comp : Computable t :=
    (Primrec.nat_mul.to_comp).comp (Computable.const (2 * m + 1)) heD
  let W : Nat.Partrec.Code → DetIC2 := fun c => (chan c).group (t c)
  have hW_comp : Computable W := DetIC2.computable₂_group.comp hchan ht_comp
  let R : Nat.Partrec.Code → ℕ := fun c => t c * B c
  have hR_comp : Computable R := (Primrec.nat_mul.to_comp).comp ht_comp hB
  let decideHalt : Nat.Partrec.Code → Bool := fun c =>
    ((icRatToK2 (f (W c))).add (K2.RatRep.ofNat m)).geNatSubHalf (R c)
  have hdec_comp : Computable decideHalt := by
    have hfW : Computable (fun c => icRatToK2 (f (W c))) :=
      primrec_icRatToK2.to_comp.comp (hf.comp hW_comp)
    have hadd : Computable (fun c => (icRatToK2 (f (W c))).add (K2.RatRep.ofNat m)) :=
      K2.RatRep.primrec₂_add.to_comp.comp hfW (Computable.const (K2.RatRep.ofNat m))
    exact K2.RatRep.primrec₂_geNatSubHalf.to_comp.comp hadd hR_comp
  have hiff : ∀ c : Nat.Partrec.Code, decideHalt c = true ↔ K2.HaltsOnEmptyInput c := by
    intro c
    simp only [decideHalt, K2.RatRep.geNatSubHalf_eq_true_iff, K2.RatRep.toReal_add,
      K2.RatRep.toReal_ofNat, icRatToK2_toReal]
    obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
    have htpos : 0 < t c := Nat.mul_pos (by omega) heDpos
    have ha := happrox (W c)
    have hlo : Φ (W c) - ε ≤ (f (W c)).toReal := by linarith [(abs_le.mp ha).1]
    have hhi : (f (W c)).toReal ≤ Φ (W c) + ε := by linarith [(abs_le.mp ha).2]
    have hΦeq : Φ (W c) = (t c : ℝ) * Φ (chan c) := hscale (chan c) (t c) htpos
    have hRcast : (R c : ℝ) = (t c : ℝ) * (B c : ℝ) := by dsimp only [R]; push_cast; rfl
    constructor
    · intro hge
      by_contra hnh
      have hcap : Φ (chan c) ≤ (B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ) :=
        le_trans (hhi_bound (chan c)) (hno hnh)
      have hteps : (t c : ℝ) * ((epsNum c : ℝ) / (epsDen c : ℝ)) =
          (2 * (m : ℝ) + 1) * (epsNum c : ℝ) := by
        dsimp only [t]
        have hde : (epsDen c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heDpos.ne'
        push_cast
        field_simp
      have heN1 : (1 : ℝ) ≤ (epsNum c : ℝ) := by exact_mod_cast heNpos
      have hamp : 2 * (m : ℝ) + 1 ≤ (t c : ℝ) * ((epsNum c : ℝ) / (epsDen c : ℝ)) := by
        rw [hteps]
        nlinarith
      have hΦle : Φ (W c) ≤ (R c : ℝ) - (2 * (m : ℝ) + 1) := by
        rw [hΦeq, hRcast]
        have := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (t c))
        linarith
      linarith
    · intro hh
      have hcap : (B c : ℝ) ≤ Φ (chan c) := le_trans (hyes hh) (hlo_bound (chan c))
      have hΦge : (R c : ℝ) ≤ Φ (W c) := by
        rw [hΦeq, hRcast]
        exact mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (t c))
      linarith
  have hpred : ComputablePred K2.HaltsOnEmptyInput := by
    have hpredBool : ComputablePred (fun c : Nat.Partrec.Code => decideHalt c = true) :=
      Computable.computablePred (p := fun c : Nat.Partrec.Code => decideHalt c = true)
        (hdec_comp.of_eq fun c => by cases decideHalt c <;> rfl)
    exact hpredBool.of_eq hiff
  exact ComputablePred.halting_problem 0 hpred

/-- **Master Reduction 1**: Any `ICHaltingGap` implies `ICSumCapacityUncomputable`. -/
theorem icSumCapacityUncomputable_of_haltingGap (hgap : ICHaltingGap) :
    ICSumCapacityUncomputable :=
  uncomputable_of_grouped_gap hgap ICSumCapacity
    (fun W _t ht => icSumCapacity_group W ht)
    icZeroErrorSumCapacity_le_icSumCapacity
    (fun _ => le_rfl)

/-- **Master Reduction 2**: Any `ICHaltingGap` implies `ICZeroErrorUncomputable`. -/
theorem icZeroErrorUncomputable_of_haltingGap (hgap : ICHaltingGap) :
    ICZeroErrorUncomputable :=
  uncomputable_of_grouped_gap hgap ICZeroErrorSumCapacity
    (fun W _t ht => icZeroErrorSumCapacity_group W ht)
    (fun _ => le_rfl)
    icZeroErrorSumCapacity_le_icSumCapacity

/-- **Master Reduction 3**: Uniform `ε`-approximation of `ICCapacityRegion W` in Hausdorff
`ℓ∞`-distance yields a `2ε`-approximation of `ICSumCapacity W`. -/
theorem icCapacityRegionUncomputable_of_sumCapacityUncomputable
    (hsum : ICSumCapacityUncomputable) : ICCapacityRegionUncomputable := by
  intro ε hε ⟨f, hf, happrox⟩
  let toK2List : List (ICRat × ICRat) → List (K2.RatRep × K2.RatRep) :=
    List.map fun p => (icRatToK2 p.1, icRatToK2 p.2)
  have htoK2List : Primrec toK2List :=
    Primrec.list_map Primrec.id
      ((primrec_icRatToK2.comp (Primrec.fst.comp Primrec.snd)).pair
        (primrec_icRatToK2.comp (Primrec.snd.comp Primrec.snd)))
  let g : DetIC2 → ICRat := fun W =>
    K2.RatRep.equivTriple (K2.RatRep.maxPairSum (toK2List (f W)))
  have hg : Computable g :=
    primrec_k2ToICRat.to_comp.comp
      (K2.RatRep.primrec_maxPairSum.to_comp.comp (htoK2List.to_comp.comp hf))
  refine hsum (2 * ε) (by linarith) ⟨g, hg, fun W => ?_⟩
  rcases happrox W with ⟨hcov, hsound⟩
  have hg_real : (g W).toReal = (K2.RatRep.maxPairSum (toK2List (f W))).toReal := by
    change (K2.RatRep.equivTriple.symm
      (K2.RatRep.equivTriple (K2.RatRep.maxPairSum (toK2List (f W))))).toReal = _
    rw [Equiv.symm_apply_apply]
  have hne : toK2List (f W) ≠ [] := by
    rcases hcov (0, 0) (zero_mem_icCapacityRegion W) with ⟨p, hp, _, _⟩
    intro hemp
    have hmem : (icRatToK2 p.1, icRatToK2 p.2) ∈ toK2List (f W) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  have hhi : (g W).toReal ≤ ICSumCapacity W + 2 * ε := by
    rw [hg_real]
    rcases K2.RatRep.exists_eq_toReal_maxPairSum hne with ⟨q, hq, heq⟩
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rcases hsound p hp with ⟨R, hR, h1, h2⟩
    have hsumR : R.1 + R.2 ≤ ICSumCapacity W := le_icSumCapacity hR
    have hp1 : p.1.toReal ≤ R.1 + ε := by linarith [(abs_le.mp h1).1]
    have hp2 : p.2.toReal ≤ R.2 + ε := by linarith [(abs_le.mp h2).1]
    rw [heq, icRatToK2_toReal, icRatToK2_toReal]
    linarith
  have hlo : ICSumCapacity W ≤ (g W).toReal + 2 * ε := by
    rw [hg_real]
    refine csSup_le (icSumCapacity_nonempty W) ?_
    rintro s ⟨R, hR, rfl⟩
    rcases hcov R hR with ⟨p, hp, h1, h2⟩
    have hmem : (icRatToK2 p.1, icRatToK2 p.2) ∈ toK2List (f W) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    have hpmax := K2.RatRep.le_toReal_maxPairSum hmem
    rw [icRatToK2_toReal, icRatToK2_toReal] at hpmax
    have hR1 : R.1 ≤ p.1.toReal + ε := by linarith [(abs_le.mp h1).2]
    have hR2 : R.2 ≤ p.2.toReal + ε := by linarith [(abs_le.mp h2).2]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Master Reduction 4**: `ICCapacityRegionUncomputable` rules out any computable
alphabet-indexed family of capacity-region approximation algorithms. -/
theorem noComputableICAlphabetFamily_of_capacityRegionUncomputable
    (huncomp : ICCapacityRegionUncomputable) : NoComputableICAlphabetFamily :=
  huncomp.noComputableICAlphabetFamily

/-- Section 8 rational-threshold undecidability helper: `r = (R : ℝ) - 1/2` as an `ICRat`. -/
private def natSubHalfICRat (R : ℕ) : ICRat :=
  if R = 0 then (true, 1, 1) else (false, 2 * R - 1, 1)

private lemma primrec_natSubHalfICRat : Primrec natSubHalfICRat := by
  have hzero : PrimrecPred (fun R : ℕ => R = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  have hpos : Primrec (fun R : ℕ => (false, 2 * R - 1, 1)) :=
    (Primrec.const false).pair
      ((Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 1)).pair (Primrec.const 1))
  exact Primrec.ite hzero (Primrec.const (true, 1, 1)) hpos

private lemma natSubHalfICRat_toReal (R : ℕ) :
    (natSubHalfICRat R).toReal = (R : ℝ) - 1 / 2 := by
  unfold natSubHalfICRat
  split_ifs with h
  · subst h
    simp [ICRat.toReal, ICRat.toRat]
  · have hpos : 1 ≤ 2 * R := by omega
    simp only [ICRat.toReal, ICRat.toRat, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    push_cast
    ring

/-- **Section 8 Threshold Undecidability**: Any `ICHaltingGap` rules out any computable
predicate on `(W, r) : DetIC2 × ICRat` separating `r.toReal < Φ W` from `Φ W < r.toReal`
(for `Φ = ICSumCapacity` or `Φ = ICZeroErrorSumCapacity`). -/
private theorem no_decidable_threshold_of_haltingGap
    (hgap : ICHaltingGap)
    (Φ : DetIC2 → ℝ)
    (hscale : ∀ W (t : ℕ), 0 < t → Φ (W.group t) = (t : ℝ) * Φ W)
    (hlo : ∀ W, ICZeroErrorSumCapacity W ≤ Φ W)
    (hhi : ∀ W, Φ W ≤ ICSumCapacity W)
    (P : DetIC2 × ICRat → Prop)
    (hYES : ∀ W r, r.toReal < Φ W → P (W, r))
    (hNO : ∀ W r, Φ W < r.toReal → ¬ P (W, r)) :
    ¬ ComputablePred P := by
  obtain ⟨chan, B, epsNum, epsDen, hchan, hB, _heN, heD, hspec⟩ := hgap
  intro hP
  let W : Nat.Partrec.Code → DetIC2 := fun c => (chan c).group (epsDen c)
  have hW : Computable W := DetIC2.computable₂_group.comp hchan heD
  let r : Nat.Partrec.Code → ICRat := fun c => natSubHalfICRat (epsDen c * B c)
  have hr : Computable r :=
    primrec_natSubHalfICRat.to_comp.comp ((Primrec.nat_mul.to_comp).comp heD hB)
  obtain ⟨_, hdec⟩ := hP
  have hcomp : ComputablePred (fun c => P (W c, r c)) :=
    Computable.computablePred (hdec.comp (hW.pair hr))
  have hiff : ∀ c, P (W c, r c) ↔ K2.HaltsOnEmptyInput c := by
    intro c
    obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
    have hΦeq : Φ (W c) = (epsDen c : ℝ) * Φ (chan c) := hscale (chan c) (epsDen c) heDpos
    have hrc : (r c).toReal = (epsDen c : ℝ) * (B c : ℝ) - 1 / 2 := by
      dsimp only [r]
      rw [natSubHalfICRat_toReal]
      push_cast
      rfl
    constructor
    · intro hp
      by_contra hnh
      have hcap : Φ (chan c) ≤ (B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ) :=
        le_trans (hhi (chan c)) (hno hnh)
      have hde : (epsDen c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heDpos.ne'
      have hmul : (epsDen c : ℝ) * ((B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ)) =
          (epsDen c : ℝ) * (B c : ℝ) - (epsNum c : ℝ) := by field_simp
      have heN1 : (1 : ℝ) ≤ (epsNum c : ℝ) := by exact_mod_cast heNpos
      have hlt : Φ (W c) < (r c).toReal := by
        have := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (epsDen c))
        linarith
      exact hNO (W c) (r c) hlt hp
    · intro hh
      have hcap : (B c : ℝ) ≤ Φ (chan c) := le_trans (hyes hh) (hlo (chan c))
      have hgt : (r c).toReal < Φ (W c) := by
        have := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (epsDen c))
        linarith
      exact hYES (W c) (r c) hgt
  exact ComputablePred.halting_problem 0 (hcomp.of_eq hiff)

/-- Strict rational sum-capacity threshold `r < ICSumCapacity W` is undecidable. -/
theorem no_decidable_sumCapacity_gt_of_haltingGap (hgap : ICHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal < ICSumCapacity p.1) :=
  no_decidable_threshold_of_haltingGap hgap ICSumCapacity
    (fun W _t ht => icSumCapacity_group W ht)
    icZeroErrorSumCapacity_le_icSumCapacity (fun _ => le_rfl)
    (fun p => p.2.toReal < ICSumCapacity p.1)
    (fun _ _ h => h) (fun _ _ h => not_lt_of_gt h)

/-- Weak rational sum-capacity threshold `r ≤ ICSumCapacity W` is undecidable. -/
theorem no_decidable_sumCapacity_ge_of_haltingGap (hgap : ICHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal ≤ ICSumCapacity p.1) :=
  no_decidable_threshold_of_haltingGap hgap ICSumCapacity
    (fun W _t ht => icSumCapacity_group W ht)
    icZeroErrorSumCapacity_le_icSumCapacity (fun _ => le_rfl)
    (fun p => p.2.toReal ≤ ICSumCapacity p.1)
    (fun _ _ h => le_of_lt h) (fun _ _ h => not_le_of_gt h)

/-- Strict rational zero-error sum-capacity threshold `r < ICZeroErrorSumCapacity W` is
undecidable. -/
theorem no_decidable_zeroError_gt_of_haltingGap (hgap : ICHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal < ICZeroErrorSumCapacity p.1) :=
  no_decidable_threshold_of_haltingGap hgap ICZeroErrorSumCapacity
    (fun W _t ht => icZeroErrorSumCapacity_group W ht)
    (fun _ => le_rfl) icZeroErrorSumCapacity_le_icSumCapacity
    (fun p => p.2.toReal < ICZeroErrorSumCapacity p.1)
    (fun _ _ h => h) (fun _ _ h => not_lt_of_gt h)

/-- Weak rational zero-error sum-capacity threshold `r ≤ ICZeroErrorSumCapacity W` is
undecidable. -/
theorem no_decidable_zeroError_ge_of_haltingGap (hgap : ICHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal ≤ ICZeroErrorSumCapacity p.1) :=
  no_decidable_threshold_of_haltingGap hgap ICZeroErrorSumCapacity
    (fun W _t ht => icZeroErrorSumCapacity_group W ht)
    (fun _ => le_rfl) icZeroErrorSumCapacity_le_icSumCapacity
    (fun p => p.2.toReal ≤ ICZeroErrorSumCapacity p.1)
    (fun _ _ h => le_of_lt h) (fun _ _ h => not_le_of_gt h)

/-- **Post's Theorem (threshold-gap synergy)**: Because the strict lower cut
`r < ICZeroErrorSumCapacity W` is computably enumerable (`IC.icZeroErrorSumCapacity_gt_re`)
yet undecidable (`no_decidable_zeroError_gt_of_haltingGap`), its complementary weak upper cut
`ICZeroErrorSumCapacity W ≤ r` is NOT computably enumerable (`¬ REPred`). -/
theorem no_re_zeroError_le_of_haltingGap (hgap : ICHaltingGap) :
    ¬ REPred (fun p : DetIC2 × ICRat => ICZeroErrorSumCapacity p.1 ≤ p.2.toReal) := by
  intro hle
  have hcompl : REPred (fun p : DetIC2 × ICRat => ¬ (p.2.toReal < ICZeroErrorSumCapacity p.1)) :=
    hle.of_eq fun p => not_lt.symm
  have hcomp : ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal < ICZeroErrorSumCapacity p.1) :=
    ComputablePred.computable_iff_re_compl_re.mpr ⟨icZeroErrorSumCapacity_gt_re, hcompl⟩
  exact no_decidable_zeroError_gt_of_haltingGap hgap hcomp

/-- Compositional Post's theorem directly from `ICFAReduction`. -/
theorem no_re_zeroError_le_of_faReduction (hred : ICFAReduction) :
    ¬ REPred (fun p : DetIC2 × ICRat => ICZeroErrorSumCapacity p.1 ≤ p.2.toReal) :=
  no_re_zeroError_le_of_haltingGap (icHaltingGap_of_faReduction hred)

/-- Compositional master theorems from `ICFAReduction`. -/
theorem icSumCapacityUncomputable_of_faReduction (hred : ICFAReduction) :
    ICSumCapacityUncomputable :=
  icSumCapacityUncomputable_of_haltingGap (icHaltingGap_of_faReduction hred)

theorem icZeroErrorUncomputable_of_faReduction (hred : ICFAReduction) :
    ICZeroErrorUncomputable :=
  icZeroErrorUncomputable_of_haltingGap (icHaltingGap_of_faReduction hred)

theorem icCapacityRegionUncomputable_of_faReduction (hred : ICFAReduction) :
    ICCapacityRegionUncomputable :=
  icCapacityRegionUncomputable_of_sumCapacityUncomputable
    (icSumCapacityUncomputable_of_faReduction hred)

theorem noComputableICAlphabetFamily_of_faReduction (hred : ICFAReduction) :
    NoComputableICAlphabetFamily :=
  noComputableICAlphabetFamily_of_capacityRegionUncomputable
    (icCapacityRegionUncomputable_of_faReduction hred)

/-! ## Section 4: Pair-Level Attainment Undecidability & Extended Uncomputability Variants -/

/-- Pair-level computable halting gap with finite zero-error attainment of `(B1 c, B2 c)`
in the YES case and sum-capacity deficit `epsNum c / epsDen c > 0` in the NO case. -/
def ICPairHaltingGap : Prop :=
  ∃ (chan : Nat.Partrec.Code → DetIC2)
    (B1 B2 epsNum epsDen : Nat.Partrec.Code → ℕ),
    Computable chan ∧ Computable B1 ∧ Computable B2 ∧
    Computable epsNum ∧ Computable epsDen ∧
    ∀ c : Nat.Partrec.Code,
      0 < epsNum c ∧ 0 < epsDen c ∧
      (K2.HaltsOnEmptyInput c →
        HasFiniteZeroErrorPow2Code (chan c) (B1 c) (B2 c)) ∧
      (¬ K2.HaltsOnEmptyInput c →
        ICSumCapacity (chan c) ≤
          ((B1 c + B2 c : ℕ) : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ))

/-- Pointwise FA-to-IC reduction with finite zero-error attainment of `(B1 T, B2 T)` on YES. -/
def ICPairFAReduction : Prop :=
  ∃ (detIC2OfFA : SubgroupTestData → DetIC2)
    (B1 B2 epsNum epsDen : SubgroupTestData → ℕ),
    Computable detIC2OfFA ∧ Computable B1 ∧ Computable B2 ∧
    Computable epsNum ∧ Computable epsDen ∧
    ∀ T : SubgroupTestData, K2.FA.WellFormed T →
      0 < epsNum T ∧ 0 < epsDen T ∧
      ((∃ σ : FiniteAction T.nGen, K2.FA.Perfect T σ) →
        HasFiniteZeroErrorPow2Code (detIC2OfFA T) (B1 T) (B2 T)) ∧
      ((∀ σ : FiniteAction T.nGen, (1 : ℝ) / 2 ≤ 1 - T.value σ) →
        ICSumCapacity (detIC2OfFA T) ≤
          ((B1 T + B2 T : ℕ) : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ))

theorem icPairHaltingGap_of_pairFAReduction (hred : ICPairFAReduction) :
    ICPairHaltingGap := by
  obtain ⟨detIC2OfFA, B1, B2, epsNum, epsDen, hchan, hB1, hB2, heN, heD, hspec⟩ := hred
  obtain ⟨f, hf, hfa⟩ := K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨detIC2OfFA ∘ f, B1 ∘ f, B2 ∘ f, epsNum ∘ f, epsDen ∘ f,
    hchan.comp hf, hB1.comp hf, hB2.comp hf, heN.comp hf, heD.comp hf, fun c => ?_⟩
  obtain ⟨hwf, hyes_fa, hno_fa⟩ := hfa c
  obtain ⟨heNpos, heDpos, hyes_ic, hno_ic⟩ := hspec (f c) hwf
  exact ⟨heNpos, heDpos, fun hh => hyes_ic (hyes_fa hh), fun hnh => hno_ic (hno_fa hnh)⟩

theorem icHaltingGap_of_pairHaltingGap (hgap : ICPairHaltingGap) : ICHaltingGap := by
  obtain ⟨chan, B1, B2, epsNum, epsDen, hchan, hB1, hB2, heN, heD, hspec⟩ := hgap
  refine ⟨chan, fun c => B1 c + B2 c, epsNum, epsDen,
    hchan, (Primrec.nat_add.to_comp).comp hB1 hB2, heN, heD, fun c => ?_⟩
  obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
  exact ⟨heNpos, heDpos, fun hh => (hyes hh).sum_le_icZeroErrorSumCapacity, hno⟩

theorem icFAReduction_of_pairFAReduction (hred : ICPairFAReduction) : ICFAReduction := by
  obtain ⟨detIC2OfFA, B1, B2, epsNum, epsDen, hchan, hB1, hB2, heN, heD, hspec⟩ := hred
  refine ⟨detIC2OfFA, fun T => B1 T + B2 T, epsNum, epsDen,
    hchan, (Primrec.nat_add.to_comp).comp hB1 hB2, heN, heD, fun T hwf => ?_⟩
  obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec T hwf
  exact ⟨heNpos, heDpos, fun hh => (hyes hh).sum_le_icZeroErrorSumCapacity, hno⟩

private def natToICRat (n : ℕ) : ICRat := (false, n, 0)

private lemma primrec_natToICRat : Primrec natToICRat :=
  (Primrec.const false).pair (Primrec.id.pair (Primrec.const 0))

private lemma natToICRat_toReal (n : ℕ) : (natToICRat n).toReal = (n : ℝ) := by
  simp [natToICRat, ICRat.toReal, ICRat.toRat]

/-- **Section 8 Pair-Predicate Undecidability Core**: any predicate on `(W, R1, R2)`
implied by `HasFiniteZeroErrorPow2Code W R1 R2` and implying `R1 + R2 ≤ ICSumCapacity W`
is undecidable given `ICPairHaltingGap`. -/
private theorem no_decidable_natPair_of_pairHaltingGap
    (hgap : ICPairHaltingGap)
    (P : DetIC2 × ℕ × ℕ → Prop)
    (hYES : ∀ W R1 R2, HasFiniteZeroErrorPow2Code W R1 R2 → P (W, R1, R2))
    (hNO : ∀ W R1 R2, P (W, R1, R2) → ((R1 + R2 : ℕ) : ℝ) ≤ ICSumCapacity W) :
    ¬ ComputablePred P := by
  obtain ⟨chan, B1, B2, _epsNum, _epsDen, hchan, hB1, hB2, _heN, _heD, hspec⟩ := hgap
  intro hP
  obtain ⟨_, hdec⟩ := hP
  have hcomp : ComputablePred (fun c => P (chan c, B1 c, B2 c)) :=
    Computable.computablePred (hdec.comp (hchan.pair (hB1.pair hB2)))
  have hiff : ∀ c, P (chan c, B1 c, B2 c) ↔ K2.HaltsOnEmptyInput c := by
    intro c
    obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
    constructor
    · intro hp
      by_contra hnh
      have hge := hNO (chan c) (B1 c) (B2 c) hp
      have hle := hno hnh
      have hpos : (0 : ℝ) < (_epsNum c : ℝ) / (_epsDen c : ℝ) :=
        div_pos (Nat.cast_pos.mpr heNpos) (Nat.cast_pos.mpr heDpos)
      linarith
    · intro hh
      exact hYES (chan c) (B1 c) (B2 c) (hyes hh)
  exact ComputablePred.halting_problem 0 (hcomp.of_eq hiff)

/-- **Section 8**: Membership of an integer rate pair `(R1, R2)` in `ICCapacityRegion W`
is undecidable. -/
theorem no_decidable_inICCapacityRegion_nat_of_pairHaltingGap (hgap : ICPairHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      InICCapacityRegion p.1 ((p.2.1 : ℝ), (p.2.2 : ℝ))) :=
  no_decidable_natPair_of_pairHaltingGap hgap
    (fun p => InICCapacityRegion p.1 ((p.2.1 : ℝ), (p.2.2 : ℝ)))
    (fun _ _ _ h => h.inICCapacityRegion)
    (fun _ _ _ h => by push_cast; exact le_icSumCapacity h)

/-- **Section 8**: Membership of a rational rate pair `(r1, r2)` in `ICCapacityRegion W`
is undecidable. -/
theorem no_decidable_inICCapacityRegion_rat_of_pairHaltingGap (hgap : ICPairHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      InICCapacityRegion p.1 (p.2.1.toReal, p.2.2.toReal)) := by
  intro hP
  obtain ⟨_, hdec⟩ := hP
  have hnat : ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      InICCapacityRegion p.1 ((p.2.1 : ℝ), (p.2.2 : ℝ))) := by
    let emb : DetIC2 × ℕ × ℕ → DetIC2 × ICRat × ICRat :=
      fun p => (p.1, natToICRat p.2.1, natToICRat p.2.2)
    have hemb : Computable emb :=
      Computable.fst.pair
        ((primrec_natToICRat.to_comp.comp (Computable.fst.comp Computable.snd)).pair
          (primrec_natToICRat.to_comp.comp (Computable.snd.comp Computable.snd)))
    exact (Computable.computablePred (hdec.comp hemb)).of_eq fun p => by
      simp [emb, natToICRat_toReal]
  exact no_decidable_inICCapacityRegion_nat_of_pairHaltingGap hgap hnat

/-- **Section 8**: Deciding whether `(R1, R2)` is achieved by a finite positive-length
zero-error exact power-of-two product code is undecidable. -/
theorem no_decidable_hasFiniteZeroErrorPow2Code_of_pairHaltingGap (hgap : ICPairHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorPow2Code p.1 p.2.1 p.2.2) :=
  no_decidable_natPair_of_pairHaltingGap hgap
    (fun p => HasFiniteZeroErrorPow2Code p.1 p.2.1 p.2.2)
    (fun _ _ _ h => h)
    (fun W _ _ h => h.sum_le_icZeroErrorSumCapacity.trans (icZeroErrorSumCapacity_le_icSumCapacity W))

/-- **Section 8**: Deciding whether an integer rate pair `(R1, R2)` is achieved by any
finite positive-length zero-error product code is undecidable. -/
theorem no_decidable_hasFiniteZeroErrorCode_nat_of_pairHaltingGap (hgap : ICPairHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorCode p.1 (p.2.1 : ℝ) (p.2.2 : ℝ)) :=
  no_decidable_natPair_of_pairHaltingGap hgap
    (fun p => HasFiniteZeroErrorCode p.1 (p.2.1 : ℝ) (p.2.2 : ℝ))
    (fun _ _ _ h => h.hasFiniteZeroErrorCode)
    (fun W _ _ h => by
      push_cast
      exact h.sum_le_icZeroErrorSumCapacity.trans (icZeroErrorSumCapacity_le_icSumCapacity W))

/-- **Section 8**: Deciding whether a rational rate pair `(r1, r2)` is achieved by any
finite positive-length zero-error product code is undecidable. -/
theorem no_decidable_hasFiniteZeroErrorCode_rat_of_pairHaltingGap (hgap : ICPairHaltingGap) :
    ¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      HasFiniteZeroErrorCode p.1 p.2.1.toReal p.2.2.toReal) := by
  intro hP
  obtain ⟨_, hdec⟩ := hP
  have hnat : ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorCode p.1 (p.2.1 : ℝ) (p.2.2 : ℝ)) := by
    let emb : DetIC2 × ℕ × ℕ → DetIC2 × ICRat × ICRat :=
      fun p => (p.1, natToICRat p.2.1, natToICRat p.2.2)
    have hemb : Computable emb :=
      Computable.fst.pair
        ((primrec_natToICRat.to_comp.comp (Computable.fst.comp Computable.snd)).pair
          (primrec_natToICRat.to_comp.comp (Computable.snd.comp Computable.snd)))
    exact (Computable.computablePred (hdec.comp hemb)).of_eq fun p => by
      simp [emb, natToICRat_toReal]
  exact no_decidable_hasFiniteZeroErrorCode_nat_of_pairHaltingGap hgap hnat

/-- Two-sided Hausdorff approximation in the Euclidean (`ℓ₂`) norm. -/
def ApproximatesICCapacityRegionL2 (W : DetIC2) (L : List (ICRat × ICRat)) (ε : ℝ) : Prop :=
  (∀ R, InICCapacityRegion W R →
    ∃ p ∈ L, (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2) ∧
  (∀ p ∈ L, ∃ R, InICCapacityRegion W R ∧
    (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2)

/-- No uniform computable algorithm approximates `ICCapacityRegion W` within any fixed
Euclidean (`ℓ₂`) Hausdorff error `ε > 0`. -/
def ICCapacityRegionUncomputableL2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → List (ICRat × ICRat), Computable f ∧
    ∀ W, ApproximatesICCapacityRegionL2 W (f W) ε

theorem ApproximatesICCapacityRegionL2.toLInf {W : DetIC2} {L : List (ICRat × ICRat)} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ApproximatesICCapacityRegionL2 W L ε) :
    ApproximatesICCapacityRegion W L ε := by
  have hcoord : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ ε ^ 2 → |a| ≤ ε ∧ |b| ≤ ε := by
    intro a b hab
    have ha2 : a ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg b]
    have hb2 : b ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg a]
    exact ⟨by nlinarith [sq_abs a, abs_nonneg a], by nlinarith [sq_abs b, abs_nonneg b]⟩
  refine ⟨fun R hR => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, h2⟩ := h.1 R hR
    exact ⟨p, hp, hcoord _ _ h2⟩
  · obtain ⟨R, hR, h2⟩ := h.2 p hp
    exact ⟨R, hR, hcoord _ _ h2⟩

theorem icCapacityRegionUncomputableL2_of_capacityRegionUncomputable
    (h : ICCapacityRegionUncomputable) : ICCapacityRegionUncomputableL2 := by
  intro ε hε ⟨f, hf, hspec⟩
  exact h ε hε ⟨f, hf, fun W => (hspec W).toLInf hε.le⟩

/-- Maximum alphabet size `max(a1, a2, b1, b2)` of a deterministic two-user IC. -/
def DetIC2.maxDim (W : DetIC2) : ℕ := max (max W.a1 W.a2) (max W.b1 W.b2)

private lemma primrec₂_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have hle : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) :=
    Primrec.nat_le.comp Primrec.fst Primrec.snd
  exact (Primrec.ite hle Primrec.snd Primrec.fst).of_eq fun p => by
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (Nat.le_of_not_ge h)).symm

theorem DetIC2.primrec_maxDim : Primrec DetIC2.maxDim :=
  primrec₂_nat_max.comp
    (primrec₂_nat_max.comp DetIC2.primrec_a1 DetIC2.primrec_a2)
    (primrec₂_nat_max.comp DetIC2.primrec_b1 DetIC2.primrec_b2)

theorem DetIC2.computable_maxDim : Computable DetIC2.maxDim :=
  DetIC2.primrec_maxDim.to_comp

/-- No computable generator produces capacity-region algorithms indexed by the maximum
alphabet size `max(a1, a2, b1, b2)`. -/
def NoComputableICMaxAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ W : DetIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ (gen W.maxDim).eval (Encodable.encode W) ∧
      ApproximatesICCapacityRegion W L ε

theorem noComputableICMaxAlphabetFamily_of_noComputableICAlphabetFamily
    (h : NoComputableICAlphabetFamily) : NoComputableICMaxAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let maxTuple : ℕ × ℕ × ℕ × ℕ → ℕ := fun d => max (max d.1 d.2.1) (max d.2.2.1 d.2.2.2)
  have hmaxT : Primrec maxTuple :=
    primrec₂_nat_max.comp
      (primrec₂_nat_max.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec₂_nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact h ε hε ⟨gen ∘ maxTuple, hgen.comp hmaxT.to_comp, fun W => hspec W⟩

/-- No computable generator produces sum-capacity approximation algorithms indexed by the
four alphabet sizes `(a1, a2, b1, b2)`. -/
def NoComputableICSumCapacityAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ W : DetIC2, ∃ q : ICRat,
      Encodable.encode q ∈ (gen W.dims).eval (Encodable.encode W) ∧
      |q.toReal - ICSumCapacity W| ≤ ε

/-- No computable generator produces zero-error sum-capacity approximation algorithms
indexed by `(a1, a2, b1, b2)`. -/
def NoComputableICZeroErrorAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ W : DetIC2, ∃ q : ICRat,
      Encodable.encode q ∈ (gen W.dims).eval (Encodable.encode W) ∧
      |q.toReal - ICZeroErrorSumCapacity W| ≤ ε

theorem noComputableICSumCapacityAlphabetFamily_of_sumCapacityUncomputable
    (h : ICSumCapacityUncomputable) : NoComputableICSumCapacityAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  choose f hf happrox using hspec
  have hg : Partrec (fun W : DetIC2 => (gen W.dims).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp DetIC2.computable_dims) Computable.encode
  exact h ε hε ⟨f, Computable.encode_iff.mp (hg.of_eq_tot hf), happrox⟩

theorem noComputableICZeroErrorAlphabetFamily_of_zeroErrorUncomputable
    (h : ICZeroErrorUncomputable) : NoComputableICZeroErrorAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  choose f hf happrox using hspec
  have hg : Partrec (fun W : DetIC2 => (gen W.dims).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp DetIC2.computable_dims) Computable.encode
  exact h ε hε ⟨f, Computable.encode_iff.mp (hg.of_eq_tot hf), happrox⟩

/-- No uniform computable approximation scheme approximates `ICSumCapacity W` within
`1 / (k + 1)` given `(W, k)`. -/
def NoICSumCapacityApproximationScheme : Prop :=
  ¬ ∃ f : DetIC2 → ℕ → ICRat, Computable₂ f ∧
    ∀ (W : DetIC2) (k : ℕ), |(f W k).toReal - ICSumCapacity W| ≤ 1 / ((k : ℝ) + 1)

/-- No uniform computable approximation scheme approximates `ICZeroErrorSumCapacity W`
within `1 / (k + 1)` given `(W, k)`. -/
def NoICZeroErrorApproximationScheme : Prop :=
  ¬ ∃ f : DetIC2 → ℕ → ICRat, Computable₂ f ∧
    ∀ (W : DetIC2) (k : ℕ), |(f W k).toReal - ICZeroErrorSumCapacity W| ≤ 1 / ((k : ℝ) + 1)

/-- No uniform computable approximation scheme approximates `ICCapacityRegion W` within
Hausdorff `ℓ∞`-error `1 / (k + 1)` given `(W, k)`. -/
def NoICCapacityRegionApproximationScheme : Prop :=
  ¬ ∃ f : DetIC2 → ℕ → List (ICRat × ICRat), Computable₂ f ∧
    ∀ (W : DetIC2) (k : ℕ), ApproximatesICCapacityRegion W (f W k) (1 / ((k : ℝ) + 1))

theorem noICSumCapacityApproximationScheme_of_sumCapacityUncomputable
    (h : ICSumCapacityUncomputable) : NoICSumCapacityApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0),
    fun W => by simpa using hspec W 0⟩

theorem noICZeroErrorApproximationScheme_of_zeroErrorUncomputable
    (h : ICZeroErrorUncomputable) : NoICZeroErrorApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0),
    fun W => by simpa using hspec W 0⟩

theorem noICCapacityRegionApproximationScheme_of_capacityRegionUncomputable
    (h : ICCapacityRegionUncomputable) : NoICCapacityRegionApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0),
    fun W => by simpa using hspec W 0⟩

/-! ## Section 5: El Gamal–Costa Injective-Interference Characterization -/

/-- Receiver 1 has El Gamal–Costa injective interference: `W.f1 x1 x2` factors through a
fixed function `v2(x2)` that is recoverable from `(x1, W.f1 x1 x2)`. -/
def HasInjectiveInterference1 (W : DetIC2) : Prop :=
  ∃ (V : Type) (v2 : Fin W.a2 → V) (h1 : Fin W.a1 → V → Fin W.b1),
    (∀ x1, Function.Injective (h1 x1)) ∧ ∀ x1 x2, W.f1 x1 x2 = h1 x1 (v2 x2)

/-- Receiver 2 has El Gamal–Costa injective interference: `W.f2 x1 x2` factors through a
fixed function `v1(x1)` that is recoverable from `(x2, W.f2 x1 x2)`. -/
def HasInjectiveInterference2 (W : DetIC2) : Prop :=
  ∃ (V : Type) (v1 : Fin W.a1 → V) (h2 : Fin W.a2 → V → Fin W.b2),
    (∀ x2, Function.Injective (h2 x2)) ∧ ∀ x1 x2, W.f2 x1 x2 = h2 x2 (v1 x1)

/-- A deterministic two-user interference channel lies in the El Gamal–Costa
injective-interference class when both receivers have injective interference. -/
def IsElGamalCostaInjective (W : DetIC2) : Prop :=
  HasInjectiveInterference1 W ∧ HasInjectiveInterference2 W

/-- **Section 8 Characterization**: Receiver 2 has El Gamal–Costa injective interference if
and only if the indistinguishability relation `W.f2 x1 x2 = W.f2 x1' x2` on first-sender
inputs does not depend on the second-sender input `x2`. -/
theorem hasInjectiveInterference2_iff (W : DetIC2) :
    HasInjectiveInterference2 W ↔
      ∀ x1 x1' : Fin W.a1, ∀ x2 x2' : Fin W.a2,
        W.f2 x1 x2 = W.f2 x1' x2 → W.f2 x1 x2' = W.f2 x1' x2' := by
  constructor
  · rintro ⟨V, v1, h2, hinj, hfac⟩ x1 x1' x2 x2' heq
    rw [hfac x1 x2, hfac x1' x2] at heq
    have hv : v1 x1 = v1 x1' := hinj x2 heq
    rw [hfac x1 x2', hfac x1' x2', hv]
  · intro hind
    let x2₀ : Fin W.a2 := ⟨0, W.a2_pos⟩
    let V := Set.range (fun x1 : Fin W.a1 => W.f2 x1 x2₀)
    let v1 : Fin W.a1 → V := fun x1 => ⟨W.f2 x1 x2₀, ⟨x1, rfl⟩⟩
    let h2 : Fin W.a2 → V → Fin W.b2 := fun x2 v => W.f2 (Classical.choose v.2) x2
    refine ⟨V, v1, h2, ?_, ?_⟩
    · intro x2 u v huv
      have h0 : W.f2 (Classical.choose u.2) x2₀ = W.f2 (Classical.choose v.2) x2₀ :=
        hind _ _ x2 x2₀ huv
      exact Subtype.ext ((Classical.choose_spec u.2).symm.trans (h0.trans (Classical.choose_spec v.2)))
    · intro x1 x2
      exact (hind _ _ x2₀ x2 (Classical.choose_spec (v1 x1).2)).symm

/-- Any pair of first-sender inputs indistinguishable under one second-sender input `x2`
and distinguishable under another `x2'` certifies that `W` lies outside the El Gamal–Costa
injective-interference class. -/
theorem not_isElGamalCostaInjective_of_witness {W : DetIC2}
    (x1 x1' : Fin W.a1) (x2 x2' : Fin W.a2)
    (heq : W.f2 x1 x2 = W.f2 x1' x2) (hne : W.f2 x1 x2' ≠ W.f2 x1' x2') :
    ¬ IsElGamalCostaInjective W := by
  intro ⟨_, h2⟩
  exact hne ((hasInjectiveInterference2_iff W).mp h2 x1 x1' x2 x2' heq)

/-- Failure of El Gamal–Costa injective interference at Receiver 2 is preserved under
taking parallel products on the left. -/
theorem not_hasInjectiveInterference2_tensor_left {W1 W2 : DetIC2}
    (h : ¬ HasInjectiveInterference2 W1) :
    ¬ HasInjectiveInterference2 (W1.tensor W2) := by
  intro hten
  apply h
  rw [hasInjectiveInterference2_iff]
  intro x1 x1' x2 x2' heq
  let y1 : Fin W2.a1 := ⟨0, W2.a1_pos⟩
  let y2 : Fin W2.a2 := ⟨0, W2.a2_pos⟩
  have h1 : (W1.tensor W2).f2 (finProdFinEquiv (x1, y1)) (finProdFinEquiv (x2, y2)) =
      (W1.tensor W2).f2 (finProdFinEquiv (x1', y1)) (finProdFinEquiv (x2, y2)) := by
    simp [DetIC2.tensor, heq]
  have h2 := (hasInjectiveInterference2_iff (W1.tensor W2)).mp hten
    (finProdFinEquiv (x1, y1)) (finProdFinEquiv (x1', y1))
    (finProdFinEquiv (x2, y2)) (finProdFinEquiv (x2', y2)) h1
  simp only [DetIC2.tensor, Equiv.symm_apply_apply] at h2
  exact congrArg Prod.fst (finProdFinEquiv.injective h2)

/-- Failure of El Gamal–Costa injective interference at Receiver 2 is preserved under
taking parallel products on the right. -/
theorem not_hasInjectiveInterference2_tensor_right {W1 W2 : DetIC2}
    (h : ¬ HasInjectiveInterference2 W2) :
    ¬ HasInjectiveInterference2 (W1.tensor W2) := by
  intro hten
  apply h
  rw [hasInjectiveInterference2_iff]
  intro x1 x1' x2 x2' heq
  let y1 : Fin W1.a1 := ⟨0, W1.a1_pos⟩
  let y2 : Fin W1.a2 := ⟨0, W1.a2_pos⟩
  have h1 : (W1.tensor W2).f2 (finProdFinEquiv (y1, x1)) (finProdFinEquiv (y2, x2)) =
      (W1.tensor W2).f2 (finProdFinEquiv (y1, x1')) (finProdFinEquiv (y2, x2)) := by
    simp [DetIC2.tensor, heq]
  have h2 := (hasInjectiveInterference2_iff (W1.tensor W2)).mp hten
    (finProdFinEquiv (y1, x1)) (finProdFinEquiv (y1, x1'))
    (finProdFinEquiv (y2, x2)) (finProdFinEquiv (y2, x2')) h1
  simp only [DetIC2.tensor, Equiv.symm_apply_apply] at h2
  exact congrArg Prod.snd (finProdFinEquiv.injective h2)

/-- For every `t ≥ 1`, grouping preserves non-membership in the El Gamal–Costa
injective-interference class. -/
theorem not_isElGamalCostaInjective_group {W : DetIC2} {t : ℕ} (ht : 0 < t)
    (h : ¬ HasInjectiveInterference2 W) :
    ¬ IsElGamalCostaInjective (W.group t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  intro ⟨_, h2⟩
  exact not_hasInjectiveInterference2_tensor_right h h2

/-! ## Section 6: General Rational 2-User DM-IC Embedding & Uncomputability Transfer -/

/-- Nonnegative rational probability `(p.1 : ℝ) / (p.2 + 1 : ℝ)`. -/
noncomputable def probVal (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / ((p.2 : ℝ) + 1)

theorem probVal_nonneg (p : ℕ × ℕ) : 0 ≤ probVal p := by
  unfold probVal
  positivity

@[simp] theorem probVal_zero : probVal (0, 0) = 0 := by simp [probVal]

@[simp] theorem probVal_one : probVal (1, 0) = 1 := by simp [probVal]

/-- Exact primitive-recursive addition of nonnegative rational probabilities. -/
def addProb (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * (q.2 + 1) + q.1 * (p.2 + 1), (p.2 + 1) * (q.2 + 1) - 1)

theorem primrec₂_addProb : Primrec₂ addProb := by
  have p1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have q1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have pd := Primrec.succ.comp p2
  have qd := Primrec.succ.comp q2
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp p1 qd) (Primrec.nat_mul.comp q1 pd)).pair
    (Primrec.pred.comp (Primrec.nat_mul.comp pd qd))

theorem probVal_addProb (p q : ℕ × ℕ) :
    probVal (addProb p q) = probVal p + probVal q := by
  have hpd : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have hqd : (0 : ℝ) < (q.2 : ℝ) + 1 := by positivity
  have hmul : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hden : (((p.2 + 1) * (q.2 + 1) - 1 : ℕ) : ℝ) + 1 = ((p.2 : ℝ) + 1) * ((q.2 : ℝ) + 1) := by
    rw [Nat.cast_sub hmul]
    push_cast
    ring
  unfold probVal addProb
  rw [hden]
  push_cast
  field_simp [hpd.ne', hqd.ne']

theorem probVal_eq_one_iff (p : ℕ × ℕ) : probVal p = 1 ↔ p.1 = p.2 + 1 := by
  have hd : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  unfold probVal
  rw [div_eq_one_iff_eq hd.ne']
  exact_mod_cast Iff.rfl

/-- Primitive-recursive rational sum of `k` entries starting at `base` in `l`. -/
def rowSumAux (l : List (ℕ × ℕ)) (base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | c + 1 => addProb (rowSumAux l base c) ((l[base + c]?).getD (0, 0))

theorem probVal_rowSumAux (l : List (ℕ × ℕ)) (base : ℕ) :
    ∀ k : ℕ, probVal (rowSumAux l base k) =
      ∑ c : Fin k, probVal ((l[base + c.val]?).getD (0, 0))
  | 0 => by simp [rowSumAux]
  | k + 1 => by
      rw [rowSumAux, probVal_addProb, probVal_rowSumAux l base k, Fin.sum_univ_castSucc]
      rfl

/-- Check that each of the first `rows` blocks of length `m` in `l` sums to `1`. -/
def allRowsSumOne (l : List (ℕ × ℕ)) (m : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
      allRowsSumOne l m r &&
        decide ((rowSumAux l (r * m) m).1 = (rowSumAux l (r * m) m).2 + 1)

theorem allRowsSumOne_eq_true_iff (l : List (ℕ × ℕ)) (m : ℕ) :
    ∀ rows : ℕ, allRowsSumOne l m rows = true ↔
      ∀ r : Fin rows, ∑ c : Fin m, probVal ((l[r.val * m + c.val]?).getD (0, 0)) = 1
  | 0 => by simp [allRowsSumOne]
  | rows + 1 => by
      simp only [allRowsSumOne, Bool.and_eq_true, decide_eq_true_eq,
        allRowsSumOne_eq_true_iff l m rows, ← probVal_eq_one_iff, probVal_rowSumAux]
      constructor
      · intro ⟨hprev, hlast⟩ r
        refine Fin.lastCases ?_ ?_ r
        · exact hlast
        · intro r'
          exact hprev r'
      · intro h
        exact ⟨fun r' => h r'.castSucc, h (Fin.last rows)⟩

/-- A general discrete memoryless two-user interference channel with nonnegative rational
transition probabilities `trans x1 x2 y1 y2` summing to `1` over `(y1, y2)` for every
input pair `(x1, x2)`. -/
structure RatDMIC2 where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  a1_pos : 0 < a1
  a2_pos : 0 < a2
  b1_pos : 0 < b1
  b2_pos : 0 < b2
  trans : Fin a1 → Fin a2 → Fin b1 → Fin b2 → ℕ × ℕ
  sum_one : ∀ x1 x2, ∑ y1 : Fin b1, ∑ y2 : Fin b2, probVal (trans x1 x2 y1 y2) = 1

namespace RatDMIC2

def dims (N : RatDMIC2) : ℕ × ℕ × ℕ × ℕ := (N.a1, N.a2, N.b1, N.b2)

/-- Printed rational transition table: four alphabet sizes followed by `a1 * a2 * b1 * b2`
pairs `(num, denPred)` representing `num / (denPred + 1)`. -/
abbrev Raw := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)

def toRaw (N : RatDMIC2) : Raw :=
  (N.dims, List.ofFn fun idx : Fin ((N.a1 * N.a2) * (N.b1 * N.b2)) =>
    let rc := finProdFinEquiv.symm idx
    let x := finProdFinEquiv.symm rc.1
    let y := finProdFinEquiv.symm rc.2
    N.trans x.1 x.2 y.1 y.2)

def validRaw (t : Raw) : Bool :=
  let (a1, a2, b1, b2) := t.1
  decide (0 < a1 ∧ 0 < a2 ∧ 0 < b1 ∧ 0 < b2 ∧ t.2.length = (a1 * a2) * (b1 * b2)) &&
    allRowsSumOne t.2 (b1 * b2) (a1 * a2)

private theorem primrec_rowSumAux :
    Primrec (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => rowSumAux p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : (List (ℕ × ℕ) × ℕ) × ℕ) (ih : ℕ × (ℕ × ℕ)) =>
      addProb ih.2 ((p.1.1[p.1.2 + ih.1]?).getD (0, 0))) := by
    have hl : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hb : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hc : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hacc : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hent := primrec_option_getD_pair.comp
      (Primrec.list_getElem?.comp hl (Primrec.nat_add.comp hb hc))
    exact primrec₂_addProb.comp hacc hent
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const (0, 0)) hstep).of_eq ?_
  rintro ⟨⟨l, base⟩, k⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun acc => addProb acc ((l[base + k]?).getD (0, 0))) ih

private theorem primrec_allRowsSumOne :
    Primrec (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => allRowsSumOne p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : (List (ℕ × ℕ) × ℕ) × ℕ) (ih : ℕ × Bool) =>
      ih.2 && decide ((rowSumAux p.1.1 (ih.1 * p.1.2) p.1.2).1 =
        (rowSumAux p.1.1 (ih.1 * p.1.2) p.1.2).2 + 1)) := by
    have hl : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × Bool) => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hm : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × Bool) => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hr : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × Bool) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hacc : Primrec fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × Bool) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hs := primrec_rowSumAux.comp ((hl.pair (Primrec.nat_mul.comp hr hm)).pair hm)
    have hok := (Primrec.eq.comp (Primrec.fst.comp hs)
      (Primrec.succ.comp (Primrec.snd.comp hs))).decide
    exact (Primrec.and.comp hacc hok).of_eq fun _ => rfl
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const true) hstep).of_eq ?_
  rintro ⟨⟨l, m⟩, rows⟩
  induction rows with
  | zero => rfl
  | succ rows ih =>
      simp only [allRowsSumOne, ih]

theorem primrec_validRaw : Primrec validRaw := by
  have ha1 : Primrec fun t : Raw => t.1.1 := Primrec.fst.comp Primrec.fst
  have ha2 : Primrec fun t : Raw => t.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb1 : Primrec fun t : Raw => t.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb2 : Primrec fun t : Raw => t.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hl : Primrec fun t : Raw => t.2 := Primrec.snd
  have hm := Primrec.nat_mul.comp hb1 hb2
  have hr := Primrec.nat_mul.comp ha1 ha2
  have hdims : Primrec fun t : Raw =>
      decide (0 < t.1.1 ∧ 0 < t.1.2.1 ∧ 0 < t.1.2.2.1 ∧ 0 < t.1.2.2.2 ∧
        t.2.length = (t.1.1 * t.1.2.1) * (t.1.2.2.1 * t.1.2.2.2)) := by
    have p1 := (Primrec.nat_lt.comp (Primrec.const 0) ha1).decide
    have p2 := (Primrec.nat_lt.comp (Primrec.const 0) ha2).decide
    have p3 := (Primrec.nat_lt.comp (Primrec.const 0) hb1).decide
    have p4 := (Primrec.nat_lt.comp (Primrec.const 0) hb2).decide
    have p5 := (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.nat_mul.comp hr hm)).decide
    exact (Primrec.and.comp p1 (Primrec.and.comp p2
      (Primrec.and.comp p3 (Primrec.and.comp p4 p5)))).of_eq fun t => by simp
  have hrows := primrec_allRowsSumOne.comp ((hl.pair hm).pair hr)
  exact (Primrec.and.comp hdims hrows).of_eq fun t => rfl

theorem finProd_val {m1 m2 : ℕ} (r : Fin m1) (c : Fin m2) :
    (finProdFinEquiv (r, c)).val = r.val * m2 + c.val := by
  show c.val + m2 * r.val = r.val * m2 + c.val
  ring

theorem validRaw_toRaw (N : RatDMIC2) : validRaw N.toRaw = true := by
  unfold validRaw
  simp only [toRaw, dims, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq,
    allRowsSumOne_eq_true_iff]
  refine ⟨⟨N.a1_pos, N.a2_pos, N.b1_pos, N.b2_pos, trivial⟩, fun r => ?_⟩
  let x := finProdFinEquiv.symm r
  let g : Fin ((N.a1 * N.a2) * (N.b1 * N.b2)) → ℕ × ℕ := fun idx =>
    let rc := finProdFinEquiv.symm idx
    let x' := finProdFinEquiv.symm rc.1
    let y' := finProdFinEquiv.symm rc.2
    N.trans x'.1 x'.2 y'.1 y'.2
  have hsum : ∑ c : Fin (N.b1 * N.b2),
      probVal (((List.ofFn g)[r.val * (N.b1 * N.b2) + c.val]?).getD (0, 0)) =
      ∑ y1 : Fin N.b1, ∑ y2 : Fin N.b2, probVal (N.trans x.1 x.2 y1 y2) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun c => ?_
    have hi : r.val * (N.b1 * N.b2) + c.val = (finProdFinEquiv (r, c)).val := (finProd_val r c).symm
    have hlt : (finProdFinEquiv (r, c)).val < (List.ofFn g).length := by
      rw [List.length_ofFn]
      exact (finProdFinEquiv (r, c)).isLt
    rw [hi, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, List.getElem_ofFn, Fin.eta, g, Equiv.symm_apply_apply, x]
  exact hsum.trans (N.sum_one x.1 x.2)

def ofValidRaw (t : { r : Raw // validRaw r = true }) : RatDMIC2 := by
  have hv := t.2
  unfold validRaw at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, allRowsSumOne_eq_true_iff] at hv
  rcases hv with ⟨⟨ha1, ha2, hb1, hb2, _⟩, hrows⟩
  refine
    { a1 := t.1.1.1
      a2 := t.1.1.2.1
      b1 := t.1.1.2.2.1
      b2 := t.1.1.2.2.2
      a1_pos := ha1
      a2_pos := ha2
      b1_pos := hb1
      b2_pos := hb2
      trans := fun x1 x2 y1 y2 =>
        (t.1.2[(finProdFinEquiv (finProdFinEquiv (x1, x2), finProdFinEquiv (y1, y2))).val]?).getD (0, 0)
      sum_one := fun x1 x2 => ?_ }
  rw [← Fintype.sum_prod_type']
  have hr := hrows (finProdFinEquiv (x1, x2))
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun y => ?_).trans hr
  rw [finProd_val]

def equivValidRaw : RatDMIC2 ≃ { r : Raw // validRaw r = true } where
  toFun N := ⟨N.toRaw, validRaw_toRaw N⟩
  invFun := ofValidRaw
  left_inv N := by
    cases N with
    | mk a1 a2 b1 b2 ha1 ha2 hb1 hb2 trans hsum =>
      simp only [ofValidRaw, toRaw, dims]
      congr 1
      funext x1 x2 y1 y2
      let idx : Fin ((a1 * a2) * (b1 * b2)) :=
        finProdFinEquiv (finProdFinEquiv (x1, x2), finProdFinEquiv (y1, y2))
      have hlt : idx.val < (List.ofFn fun j : Fin ((a1 * a2) * (b1 * b2)) =>
          let rc := finProdFinEquiv.symm j
          let x := finProdFinEquiv.symm rc.1
          let y := finProdFinEquiv.symm rc.2
          trans x.1 x.2 y.1 y.2).length := by
        rw [List.length_ofFn]
        exact idx.isLt
      change ((List.ofFn fun j : Fin ((a1 * a2) * (b1 * b2)) =>
          let rc := finProdFinEquiv.symm j
          let x := finProdFinEquiv.symm rc.1
          let y := finProdFinEquiv.symm rc.2
          trans x.1 x.2 y.1 y.2)[idx.val]?).getD (0, 0) = trans x1 x2 y1 y2
      rw [List.getElem?_eq_getElem hlt]
      simp only [Option.getD_some, List.getElem_ofFn, Fin.eta, idx, Equiv.symm_apply_apply]
  right_inv t := by
    apply Subtype.ext
    have hv := t.2
    unfold validRaw at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hlen := hv.1.2.2.2.2
    apply Prod.ext
    · rfl
    · apply List.ext_getElem
      · simp [ofValidRaw, toRaw, hlen]
      · intro i h1 h2
        let j : Fin ((t.1.1.1 * t.1.1.2.1) * (t.1.1.2.2.1 * t.1.1.2.2.2)) := ⟨i, hlen ▸ h2⟩
        simp only [ofValidRaw, toRaw, List.getElem_ofFn]
        change (t.1.2[(finProdFinEquiv
            (finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm j).1),
             finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm j).2))).val]?).getD (0, 0) =
          t.1.2[i]
        have hidx : (finProdFinEquiv
            (finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm j).1),
             finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm j).2))).val = i := by
          simp only [Equiv.apply_symm_apply, Prod.mk.eta, j]
        rw [hidx, List.getElem?_eq_getElem h2]
        rfl

instance : Primcodable RatDMIC2 :=
  letI : Primcodable { r : Raw // validRaw r = true } :=
    Primcodable.subtype (Primrec.eq.comp primrec_validRaw (Primrec.const true))
  Primcodable.ofEquiv _ equivValidRaw

theorem encode_eq (N : RatDMIC2) : Encodable.encode N = Encodable.encode N.toRaw := rfl

theorem primrec_toRaw : Primrec toRaw :=
  Primrec.encode_iff.mp Primrec.encode

theorem primrec_dims : Primrec dims := Primrec.fst.comp primrec_toRaw

theorem primrec_iff {α : Type*} [Primcodable α] (f : α → RatDMIC2) :
    Primrec f ↔ Primrec (fun x => (f x).toRaw) := by
  rw [← Primrec.encode_iff (f := f), ← Primrec.encode_iff (f := fun x => (f x).toRaw)]
  rfl

end RatDMIC2

/-- Canonical `{0, 1}`-valued embedding of a deterministic two-user IC as a general
rational discrete memoryless two-user IC. -/
def DetIC2.toRatDMIC2 (W : DetIC2) : RatDMIC2 where
  a1 := W.a1
  a2 := W.a2
  b1 := W.b1
  b2 := W.b2
  a1_pos := W.a1_pos
  a2_pos := W.a2_pos
  b1_pos := W.b1_pos
  b2_pos := W.b2_pos
  trans x1 x2 y1 y2 := if y1 = W.f1 x1 x2 ∧ y2 = W.f2 x1 x2 then (1, 0) else (0, 0)
  sum_one x1 x2 := by
    have h1 : ∀ y1 : Fin W.b1,
        (∑ y2 : Fin W.b2, probVal (if y1 = W.f1 x1 x2 ∧ y2 = W.f2 x1 x2 then (1, 0) else (0, 0))) =
          if y1 = W.f1 x1 x2 then 1 else 0 := by
      intro y1
      by_cases hy : y1 = W.f1 x1 x2
      · subst hy
        simp only [true_and, apply_ite probVal, probVal_one, probVal_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · simp [hy]
    simp [h1]

@[simp] theorem DetIC2.toRatDMIC2_dims (W : DetIC2) : W.toRatDMIC2.dims = W.dims := rfl

theorem DetIC2.primrec_toRatDMIC2 : Primrec DetIC2.toRatDMIC2 := by
  rw [RatDMIC2.primrec_iff]
  have ha1 := DetIC2.primrec_a1
  have ha2 := DetIC2.primrec_a2
  have hb1 := DetIC2.primrec_b1
  have hb2 := DetIC2.primrec_b2
  have hm := Primrec.nat_mul.comp hb1 hb2
  have hr := Primrec.nat_mul.comp ha1 ha2
  have hlen := Primrec.nat_mul.comp hr hm
  let entry (W : DetIC2) (idx : ℕ) : ℕ × ℕ :=
    let r := idx / (W.b1 * W.b2)
    let c := idx % (W.b1 * W.b2)
    let x1 := r / W.a2
    let x2 := r % W.a2
    let y1 := c / W.b2
    let y2 := c % W.b2
    if W.lookup (x1, x2) = some (y1, y2) then (1, 0) else (0, 0)
  have hentry : Primrec₂ entry := by
    have pW : Primrec fun q : DetIC2 × ℕ => q.1 := Primrec.fst
    have pidx : Primrec fun q : DetIC2 × ℕ => q.2 := Primrec.snd
    have pm := hm.comp pW
    have pa2 := ha2.comp pW
    have pb2 := hb2.comp pW
    have pr := Primrec.nat_div.comp pidx pm
    have pc := Primrec.nat_mod.comp pidx pm
    have px1 := Primrec.nat_div.comp pr pa2
    have px2 := Primrec.nat_mod.comp pr pa2
    have py1 := Primrec.nat_div.comp pc pb2
    have py2 := Primrec.nat_mod.comp pc pb2
    have hlook := DetIC2.primrec₂_lookup.comp pW (px1.pair px2)
    have hsome := Primrec.option_some.comp (py1.pair py2)
    exact Primrec.ite (Primrec.eq.comp hlook hsome) (Primrec.const (1, 0)) (Primrec.const (0, 0))
  have hlist := Primrec.list_map (Primrec.list_range.comp hlen) hentry
  refine (DetIC2.primrec_dims.pair hlist).of_eq fun W => ?_
  unfold RatDMIC2.toRaw
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp [DetIC2.toRatDMIC2]
  · intro i h1 h2
    let idx : Fin ((W.a1 * W.a2) * (W.b1 * W.b2)) :=
      ⟨i, by simpa [DetIC2.toRatDMIC2] using h2⟩
    let rc := finProdFinEquiv.symm idx
    let x := finProdFinEquiv.symm rc.1
    let y := finProdFinEquiv.symm rc.2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, entry]
    have hr' : i / (W.b1 * W.b2) = rc.1.val := rfl
    have hc' : i % (W.b1 * W.b2) = rc.2.val := rfl
    have hx1 : rc.1.val / W.a2 = x.1.val := rfl
    have hx2 : rc.1.val % W.a2 = x.2.val := rfl
    have hy1 : rc.2.val / W.b2 = y.1.val := rfl
    have hy2 : rc.2.val % W.b2 = y.2.val := rfl
    rw [hr', hc', hx1, hx2, hy1, hy2, DetIC2.lookup_fin]
    simp only [Option.some.injEq, Prod.mk.injEq, DetIC2.toRatDMIC2]
    change (if (W.f1 x.1 x.2).val = y.1.val ∧ (W.f2 x.1 x.2).val = y.2.val
        then (1, 0) else (0, 0)) =
      if y.1 = W.f1 x.1 x.2 ∧ y.2 = W.f2 x.1 x.2 then (1, 0) else (0, 0)
    by_cases h : y.1 = W.f1 x.1 x.2 ∧ y.2 = W.f2 x.1 x.2
    · rw [ite_eq_left ⟨congrArg Fin.val h.1.symm, congrArg Fin.val h.2.symm⟩, ite_eq_left h]
    · rw [ite_eq_right (fun ⟨e1, e2⟩ => h ⟨Fin.ext e1.symm, Fin.ext e2.symm⟩), ite_eq_right h]

/-- Blocklength-`n` deterministic-encoder/decoder code for a general rational 2-user DM-IC. -/
structure DMICCode (N : RatDMIC2) (n M1 M2 : ℕ) where
  enc1 : Fin M1 → Fin n → Fin N.a1
  enc2 : Fin M2 → Fin n → Fin N.a2
  dec1 : (Fin n → Fin N.b1) → Fin M1
  dec2 : (Fin n → Fin N.b2) → Fin M2

namespace DMICCode

/-- Memoryless block transition probability `∏ t, N.trans (x1 t) (x2 t) (y1 t) (y2 t)`. -/
noncomputable def probOut {N : RatDMIC2} {n : ℕ}
    (x1 : Fin n → Fin N.a1) (x2 : Fin n → Fin N.a2)
    (y1 : Fin n → Fin N.b1) (y2 : Fin n → Fin N.b2) : ℝ :=
  ∏ t : Fin n, probVal (N.trans (x1 t) (x2 t) (y1 t) (y2 t))

/-- Average joint decoding error probability over uniform independent messages. -/
noncomputable def avgJointError {N : RatDMIC2} {n M1 M2 : ℕ} (C : DMICCode N n M1 M2) : ℝ :=
  1 - (∑ i : Fin M1, ∑ j : Fin M2, ∑ y1 : Fin n → Fin N.b1, ∑ y2 : Fin n → Fin N.b2,
    if C.dec1 y1 = i ∧ C.dec2 y2 = j then probOut (C.enc1 i) (C.enc2 j) y1 y2 else 0) /
      ((M1 : ℝ) * M2)

/-- Zero-error decoding: every positive-probability output pair decodes to `(i, j)`. -/
def ZeroError {N : RatDMIC2} {n M1 M2 : ℕ} (C : DMICCode N n M1 M2) : Prop :=
  ∀ (i : Fin M1) (j : Fin M2) (y1 : Fin n → Fin N.b1) (y2 : Fin n → Fin N.b2),
    0 < probOut (C.enc1 i) (C.enc2 j) y1 y2 → C.dec1 y1 = i ∧ C.dec2 y2 = j

end DMICCode

def InDMICCapacityRegion (N : RatDMIC2) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n ≥ N0, 0 < n →
    ∃ (M1 M2 : ℕ) (C : DMICCode N n M1 M2),
      0 < M1 ∧ 0 < M2 ∧
      R.1 - ε ≤ Real.logb 2 M1 / n ∧ R.2 - ε ≤ Real.logb 2 M2 / n ∧
      C.avgJointError ≤ ε

noncomputable def DMICSumCapacity (N : RatDMIC2) : ℝ :=
  sSup { s : ℝ | ∃ R : ℝ × ℝ, InDMICCapacityRegion N R ∧ s = R.1 + R.2 }

def DMICZeroErrorSumRates (N : RatDMIC2) : Set ℝ :=
  { s : ℝ | ∃ (n M1 M2 : ℕ) (C : DMICCode N n M1 M2),
    0 < n ∧ 0 < M1 ∧ 0 < M2 ∧ C.ZeroError ∧
    s = Real.logb 2 M1 / n + Real.logb 2 M2 / n }

noncomputable def DMICZeroErrorSumCapacity (N : RatDMIC2) : ℝ := sSup (DMICZeroErrorSumRates N)

def ApproximatesDMICCapacityRegion (N : RatDMIC2) (L : List (ICRat × ICRat)) (ε : ℝ) : Prop :=
  (∀ R, InDMICCapacityRegion N R →
    ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L, ∃ R, InDMICCapacityRegion N R ∧
    |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

def DMICSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 → ICRat, Computable f ∧
    ∀ N : RatDMIC2, |(f N).toReal - DMICSumCapacity N| ≤ ε

def DMICZeroErrorUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 → ICRat, Computable f ∧
    ∀ N : RatDMIC2, |(f N).toReal - DMICZeroErrorSumCapacity N| ≤ ε

def DMICCapacityRegionUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 → List (ICRat × ICRat), Computable f ∧
    ∀ N : RatDMIC2, ApproximatesDMICCapacityRegion N (f N) ε

def NoComputableDMICAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ N : RatDMIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ (gen N.dims).eval (Encodable.encode N) ∧
      ApproximatesDMICCapacityRegion N L ε

/-- Identify a deterministic IC code with a code on the embedded general DM-IC. -/
def ICCode.toDMICCode {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) :
    DMICCode W.toRatDMIC2 n M1 M2 :=
  ⟨C.enc1, C.enc2, C.dec1, C.dec2⟩

/-- Identify a code on `W.toRatDMIC2` back with an `ICCode` on `W`. -/
def DMICCode.toICCode {W : DetIC2} {n M1 M2 : ℕ} (C : DMICCode W.toRatDMIC2 n M1 M2) :
    ICCode W n M1 M2 :=
  ⟨C.enc1, C.enc2, C.dec1, C.dec2⟩

theorem DMICCode.probOut_toRatDMIC2 {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2)
    (i : Fin M1) (j : Fin M2) (y1 : Fin n → Fin W.b1) (y2 : Fin n → Fin W.b2) :
    DMICCode.probOut (N := W.toRatDMIC2) (C.enc1 i) (C.enc2 j) y1 y2 =
      if y1 = C.out1 i j ∧ y2 = C.out2 i j then 1 else 0 := by
  unfold DMICCode.probOut DetIC2.toRatDMIC2
  by_cases h : y1 = C.out1 i j ∧ y2 = C.out2 i j
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun t _ => ?_
    have ht1 : y1 t = W.f1 (C.enc1 i t) (C.enc2 j t) := congrFun h.1 t
    have ht2 : y2 t = W.f2 (C.enc1 i t) (C.enc2 j t) := congrFun h.2 t
    simp [ht1, ht2]
  · rw [ite_eq_right h]
    have hex : ∃ t : Fin n, ¬ (y1 t = W.f1 (C.enc1 i t) (C.enc2 j t) ∧
        y2 t = W.f2 (C.enc1 i t) (C.enc2 j t)) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩
    rcases hex with ⟨t0, ht0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
    simp [ht0]

theorem ICCode.avgJointError_toDMICCode {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) :
    C.toDMICCode.avgJointError = C.avgJointError := by
  have hM1 : (0 : ℝ) < M1 := Nat.cast_pos.mpr C.M1_pos
  have hM2 : (0 : ℝ) < M2 := Nat.cast_pos.mpr C.M2_pos
  have hM : (0 : ℝ) < (M1 : ℝ) * M2 := mul_pos hM1 hM2
  have hinner : ∀ (i : Fin M1) (j : Fin M2),
      (∑ y1 : Fin n → Fin W.b1, ∑ y2 : Fin n → Fin W.b2,
        if C.dec1 y1 = i ∧ C.dec2 y2 = j then
          DMICCode.probOut (N := W.toRatDMIC2) (C.enc1 i) (C.enc2 j) y1 y2
        else 0) = if C.Correct i j then 1 else 0 := by
    intro i j
    have hstep : ∀ y1 : Fin n → Fin W.b1,
        (∑ y2 : Fin n → Fin W.b2,
          if C.dec1 y1 = i ∧ C.dec2 y2 = j then
            DMICCode.probOut (N := W.toRatDMIC2) (C.enc1 i) (C.enc2 j) y1 y2
          else 0) =
          if y1 = C.out1 i j ∧ C.Correct i j then 1 else 0 := by
      intro y1
      trans (∑ y2 : Fin n → Fin W.b2,
        if y2 = C.out2 i j then (if y1 = C.out1 i j ∧ C.Correct i j then (1 : ℝ) else 0) else 0)
      · refine Finset.sum_congr rfl fun y2 _ => ?_
        rw [DMICCode.probOut_toRatDMIC2]
        by_cases hy2 : y2 = C.out2 i j
        · subst hy2
          by_cases hy1 : y1 = C.out1 i j
          · subst hy1
            simp [ICCode.Correct]
          · simp [hy1]
        · simp [hy2]
      · simp
    by_cases hc : C.Correct i j <;> simp [hstep, hc]
  have hgood : (∑ i : Fin M1, ∑ j : Fin M2, if C.Correct i j then (1 : ℝ) else 0) =
      ((M1 : ℝ) * M2) - (C.errors.card : ℝ) := by
    have hcard : (Finset.univ.filter fun p : Fin M1 × Fin M2 => C.Correct p.1 p.2).card +
        C.errors.card = M1 * M2 := by
      unfold ICCode.errors
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hsum : (∑ i : Fin M1, ∑ j : Fin M2, if C.Correct i j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun p : Fin M1 × Fin M2 => C.Correct p.1 p.2).card : ℝ) := by
      rw [← Fintype.sum_prod_type', Finset.sum_boole]
    rw [hsum]
    have hcardR : ((Finset.univ.filter fun p : Fin M1 × Fin M2 => C.Correct p.1 p.2).card : ℝ) +
        (C.errors.card : ℝ) = (M1 : ℝ) * M2 := by exact_mod_cast hcard
    linarith
  change 1 - (∑ i : Fin M1, ∑ j : Fin M2, ∑ y1 : Fin n → Fin W.b1, ∑ y2 : Fin n → Fin W.b2,
    if C.dec1 y1 = i ∧ C.dec2 y2 = j then
      DMICCode.probOut (N := W.toRatDMIC2) (C.enc1 i) (C.enc2 j) y1 y2
    else 0) / ((M1 : ℝ) * M2) = (C.errors.card : ℝ) / ((M1 : ℝ) * M2)
  simp only [hinner, hgood]
  field_simp [hM.ne']
  ring

theorem ICCode.zeroError_toDMICCode {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2) :
    C.toDMICCode.ZeroError ↔ C.ZeroError := by
  unfold DMICCode.ZeroError ICCode.ZeroError ICCode.Correct ICCode.toDMICCode
  dsimp only
  constructor
  · intro h i j
    apply h i j (C.out1 i j) (C.out2 i j)
    rw [DMICCode.probOut_toRatDMIC2]
    simp
  · intro h i j y1 y2 hpos
    by_cases heq : (y1 : Fin n → Fin W.b1) = C.out1 i j ∧ (y2 : Fin n → Fin W.b2) = C.out2 i j
    · rcases heq with ⟨hy1, hy2⟩
      rw [hy1, hy2]
      exact h i j
    · have hp : DMICCode.probOut (N := W.toRatDMIC2) (C.enc1 i) (C.enc2 j) y1 y2 = 0 :=
        (DMICCode.probOut_toRatDMIC2 C i j y1 y2).trans (ite_eq_right heq)
      exact absurd (hp ▸ hpos) (lt_irrefl 0)

theorem inDMICCapacityRegion_toRatDMIC2 (W : DetIC2) (R : ℝ × ℝ) :
    InDMICCapacityRegion W.toRatDMIC2 R ↔ InICCapacityRegion W R := by
  unfold InDMICCapacityRegion InICCapacityRegion
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun ε _ => exists_congr fun N0 =>
      forall₂_congr fun n _ => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨M1, M2, C, hM1, hM2, h1, h2, herr⟩
    refine ⟨M1, M2, C.toICCode, hM1, hM2, h1, h2, ?_⟩
    rwa [← C.toICCode.avgJointError_toDMICCode]
  · rintro ⟨M1, M2, C, hM1, hM2, h1, h2, herr⟩
    refine ⟨M1, M2, C.toDMICCode, hM1, hM2, h1, h2, ?_⟩
    rwa [C.avgJointError_toDMICCode]

theorem dmicSumCapacity_toRatDMIC2 (W : DetIC2) :
    DMICSumCapacity W.toRatDMIC2 = ICSumCapacity W := by
  unfold DMICSumCapacity ICSumCapacity
  congr 1
  ext s
  simp [inDMICCapacityRegion_toRatDMIC2]

theorem dmicZeroErrorSumCapacity_toRatDMIC2 (W : DetIC2) :
    DMICZeroErrorSumCapacity W.toRatDMIC2 = ICZeroErrorSumCapacity W := by
  unfold DMICZeroErrorSumCapacity ICZeroErrorSumCapacity DMICZeroErrorSumRates ICZeroErrorSumRates
  congr 1
  ext s
  constructor
  · rintro ⟨n, M1, M2, C, hn, hM1, hM2, hz, hs⟩
    exact ⟨n, M1, M2, C.toICCode, hn, hM1, hM2, C.toICCode.zeroError_toDMICCode.mp hz, hs⟩
  · rintro ⟨n, M1, M2, C, hn, hM1, hM2, hz, hs⟩
    exact ⟨n, M1, M2, C.toDMICCode, hn, hM1, hM2, C.zeroError_toDMICCode.mpr hz, hs⟩

theorem approximatesDMICCapacityRegion_toRatDMIC2 (W : DetIC2) (L : List (ICRat × ICRat)) (ε : ℝ) :
    ApproximatesDMICCapacityRegion W.toRatDMIC2 L ε ↔ ApproximatesICCapacityRegion W L ε := by
  unfold ApproximatesDMICCapacityRegion ApproximatesICCapacityRegion
  simp [inDMICCapacityRegion_toRatDMIC2]

theorem dmicSumCapacityUncomputable_of_det (h : ICSumCapacityUncomputable) :
    DMICSumCapacityUncomputable := by
  intro ε hε ⟨f, hf, hspec⟩
  refine h ε hε ⟨fun W => f W.toRatDMIC2, hf.comp DetIC2.primrec_toRatDMIC2.to_comp, fun W => ?_⟩
  simpa [dmicSumCapacity_toRatDMIC2] using hspec W.toRatDMIC2

theorem dmicZeroErrorUncomputable_of_det (h : ICZeroErrorUncomputable) :
    DMICZeroErrorUncomputable := by
  intro ε hε ⟨f, hf, hspec⟩
  refine h ε hε ⟨fun W => f W.toRatDMIC2, hf.comp DetIC2.primrec_toRatDMIC2.to_comp, fun W => ?_⟩
  simpa [dmicZeroErrorSumCapacity_toRatDMIC2] using hspec W.toRatDMIC2

theorem dmicCapacityRegionUncomputable_of_det (h : ICCapacityRegionUncomputable) :
    DMICCapacityRegionUncomputable := by
  intro ε hε ⟨f, hf, hspec⟩
  refine h ε hε ⟨fun W => f W.toRatDMIC2, hf.comp DetIC2.primrec_toRatDMIC2.to_comp, fun W => ?_⟩
  exact (approximatesDMICCapacityRegion_toRatDMIC2 W _ ε).mp (hspec W.toRatDMIC2)

theorem noComputableDMICAlphabetFamily_of_det (h : ICCapacityRegionUncomputable) :
    NoComputableDMICAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  have hrun : Partrec (fun W : DetIC2 =>
      (gen W.toRatDMIC2.dims).eval (Encodable.encode W.toRatDMIC2)) :=
    Nat.Partrec.Code.eval_part.comp
      (hgen.comp (RatDMIC2.primrec_dims.to_comp.comp DetIC2.primrec_toRatDMIC2.to_comp))
      (Computable.encode.comp DetIC2.primrec_toRatDMIC2.to_comp)
  have hex : ∀ W : DetIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ (gen W.toRatDMIC2.dims).eval (Encodable.encode W.toRatDMIC2) ∧
      ApproximatesICCapacityRegion W L ε := by
    intro W
    obtain ⟨L, hL, hap⟩ := hspec W.toRatDMIC2
    exact ⟨L, hL, (approximatesDMICCapacityRegion_toRatDMIC2 W L ε).mp hap⟩
  choose f hf hap using hex
  exact h ε hε ⟨f, Computable.encode_iff.mp (hrun.of_eq_tot hf), hap⟩

/-! ## Section 7: Unconditional Assembly via `IC.Channel` & `IC.ChannelAndConverse` -/

/-- Every YES finite-action instance yields a finite positive-length zero-error exact
power-of-two product code at benchmark rate pair `(B1OfFA T, B2OfFA T)`. -/
theorem yes_hasFiniteZeroErrorPow2Code (T : SubgroupTestData)
    (h : ∃ σ : FiniteAction T.nGen, K2.FA.Perfect T σ) :
    HasFiniteZeroErrorPow2Code (detIC2OfFA T) (B1OfFA T) (B2OfFA T) := by
  obtain ⟨σ, hy⟩ := h
  exact ⟨σ.N, yesZeroErrorCode T σ hy, σ.N_pos, yesZeroErrorCode_zeroError T σ hy⟩

/-- Unconditional pair-level computable FA-to-IC reduction with finite zero-error attainment
`(B1OfFA T, B2OfFA T)` on YES and sum-capacity deficit `epsNum T / epsDen T` on NO. -/
theorem pairFAReduction : ICPairFAReduction := by
  refine ⟨detIC2OfFA, B1OfFA, B2OfFA, epsNum, epsDen,
    computable_detIC2OfFA, computable_B1OfFA, computable_B2OfFA,
    computable_epsNum, computable_epsDen, fun T hwf => ?_⟩
  refine ⟨epsNum_pos T, epsDen_pos T, yes_hasFiniteZeroErrorPow2Code T, fun hno => ?_⟩
  rw [← benchB_eq_add T]
  exact no_sum_capacity_le_of_wellFormed T hwf hno

/-- Unconditional sum-level computable FA-to-IC reduction (`ICFAReduction`). -/
theorem faReduction : ICFAReduction :=
  icFAReduction_of_pairFAReduction pairFAReduction

/-- Unconditional pair-level computable halting gap (`ICPairHaltingGap`). -/
theorem pairHaltingGap : ICPairHaltingGap :=
  icPairHaltingGap_of_pairFAReduction pairFAReduction

/-- Unconditional sum-level computable halting gap (`ICHaltingGap`). -/
theorem haltingGap : ICHaltingGap :=
  icHaltingGap_of_pairHaltingGap pairHaltingGap

/-- **Main Theorem 1 (Unconditional)**: Average-error sum capacity of finite deterministic
two-user interference channels is uncomputable to within any fixed additive error `ε > 0`. -/
theorem IC_sum_capacity_uncomputable : ICSumCapacityUncomputable :=
  icSumCapacityUncomputable_of_faReduction faReduction

/-- **Main Theorem 2 (Unconditional)**: Zero-error sum capacity of finite deterministic
two-user interference channels is uncomputable to within any fixed additive error `ε > 0`. -/
theorem IC_zero_error_uncomputable : ICZeroErrorUncomputable :=
  icZeroErrorUncomputable_of_faReduction faReduction

/-- **Main Theorem 3 (Unconditional)**: The full two-user capacity region of finite
deterministic interference channels is uncomputable to within any fixed Hausdorff `ℓ∞`
error `ε > 0`. -/
theorem IC_capacity_region_uncomputable : ICCapacityRegionUncomputable :=
  icCapacityRegionUncomputable_of_faReduction faReduction

/-- **Main Theorem 4 (Unconditional)**: No computable generator produces capacity-region
approximation algorithms indexed by the four alphabet sizes `(a1, a2, b1, b2)`. -/
theorem no_computable_IC_alphabet_family : NoComputableICAlphabetFamily :=
  noComputableICAlphabetFamily_of_faReduction faReduction

/-- Unconditional strict sum-capacity threshold undecidability. -/
theorem no_decidable_IC_sumCapacity_gt :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal < ICSumCapacity p.1) :=
  no_decidable_sumCapacity_gt_of_haltingGap haltingGap

/-- Unconditional weak sum-capacity threshold undecidability. -/
theorem no_decidable_IC_sumCapacity_ge :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal ≤ ICSumCapacity p.1) :=
  no_decidable_sumCapacity_ge_of_haltingGap haltingGap

/-- Unconditional strict zero-error sum-capacity threshold undecidability. -/
theorem no_decidable_IC_zeroError_gt :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal < ICZeroErrorSumCapacity p.1) :=
  no_decidable_zeroError_gt_of_haltingGap haltingGap

/-- Unconditional weak zero-error sum-capacity threshold undecidability. -/
theorem no_decidable_IC_zeroError_ge :
    ¬ ComputablePred (fun p : DetIC2 × ICRat => p.2.toReal ≤ ICZeroErrorSumCapacity p.1) :=
  no_decidable_zeroError_ge_of_haltingGap haltingGap

/-- **Unconditional Post's Theorem**: The complementary upper cut
`ICZeroErrorSumCapacity W ≤ r` is NOT computably enumerable (`¬ REPred`). -/
theorem no_re_IC_zeroError_le :
    ¬ REPred (fun p : DetIC2 × ICRat => ICZeroErrorSumCapacity p.1 ≤ p.2.toReal) :=
  no_re_zeroError_le_of_haltingGap haltingGap

/-- Unconditional undecidability of integer rate-pair membership in `ICCapacityRegion W`. -/
theorem no_decidable_IC_inCapacityRegion_nat :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      InICCapacityRegion p.1 ((p.2.1 : ℝ), (p.2.2 : ℝ))) :=
  no_decidable_inICCapacityRegion_nat_of_pairHaltingGap pairHaltingGap

/-- Unconditional undecidability of rational rate-pair membership in `ICCapacityRegion W`. -/
theorem no_decidable_IC_inCapacityRegion_rat :
    ¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      InICCapacityRegion p.1 (p.2.1.toReal, p.2.2.toReal)) :=
  no_decidable_inICCapacityRegion_rat_of_pairHaltingGap pairHaltingGap

/-- Unconditional undecidability of finite positive-length zero-error exact power-of-two
product-code achievability. -/
theorem no_decidable_IC_hasFiniteZeroErrorPow2Code :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorPow2Code p.1 p.2.1 p.2.2) :=
  no_decidable_hasFiniteZeroErrorPow2Code_of_pairHaltingGap pairHaltingGap

/-- Unconditional undecidability of integer rate-pair finite zero-error code achievability. -/
theorem no_decidable_IC_hasFiniteZeroErrorCode_nat :
    ¬ ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorCode p.1 (p.2.1 : ℝ) (p.2.2 : ℝ)) :=
  no_decidable_hasFiniteZeroErrorCode_nat_of_pairHaltingGap pairHaltingGap

/-- Unconditional undecidability of rational rate-pair finite zero-error code achievability. -/
theorem no_decidable_IC_hasFiniteZeroErrorCode_rat :
    ¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      HasFiniteZeroErrorCode p.1 p.2.1.toReal p.2.2.toReal) :=
  no_decidable_hasFiniteZeroErrorCode_rat_of_pairHaltingGap pairHaltingGap

/-- Unconditional Euclidean (`ℓ₂`) Hausdorff capacity-region uncomputability. -/
theorem IC_capacity_region_uncomputable_L2 : ICCapacityRegionUncomputableL2 :=
  icCapacityRegionUncomputableL2_of_capacityRegionUncomputable IC_capacity_region_uncomputable

/-- Unconditional non-existence of a computable max-alphabet-indexed capacity-region family. -/
theorem no_computable_IC_max_alphabet_family : NoComputableICMaxAlphabetFamily :=
  noComputableICMaxAlphabetFamily_of_noComputableICAlphabetFamily no_computable_IC_alphabet_family

/-- Unconditional non-existence of a computable alphabet-indexed sum-capacity family. -/
theorem no_computable_IC_sum_capacity_alphabet_family : NoComputableICSumCapacityAlphabetFamily :=
  noComputableICSumCapacityAlphabetFamily_of_sumCapacityUncomputable IC_sum_capacity_uncomputable

/-- Unconditional non-existence of a computable alphabet-indexed zero-error sum-capacity family. -/
theorem no_computable_IC_zero_error_alphabet_family : NoComputableICZeroErrorAlphabetFamily :=
  noComputableICZeroErrorAlphabetFamily_of_zeroErrorUncomputable IC_zero_error_uncomputable

/-- Unconditional non-existence of a uniform sum-capacity approximation scheme. -/
theorem no_IC_sum_capacity_approximation_scheme : NoICSumCapacityApproximationScheme :=
  noICSumCapacityApproximationScheme_of_sumCapacityUncomputable IC_sum_capacity_uncomputable

/-- Unconditional non-existence of a uniform zero-error sum-capacity approximation scheme. -/
theorem no_IC_zero_error_approximation_scheme : NoICZeroErrorApproximationScheme :=
  noICZeroErrorApproximationScheme_of_zeroErrorUncomputable IC_zero_error_uncomputable

/-- Unconditional non-existence of a uniform capacity-region approximation scheme. -/
theorem no_IC_capacity_region_approximation_scheme : NoICCapacityRegionApproximationScheme :=
  noICCapacityRegionApproximationScheme_of_capacityRegionUncomputable IC_capacity_region_uncomputable

/-- Unconditional failure of Receiver-2 El Gamal–Costa injective interference for every
reduced channel `detIC2OfFA T` with `0 < T.nGen`. -/
theorem not_hasInjectiveInterference2_detIC2OfFA (T : SubgroupTestData) (hg : 0 < T.nGen) :
    ¬ HasInjectiveInterference2 (detIC2OfFA T) := by
  obtain ⟨x1, x1', x2, x2', heq, hne⟩ := detIC2OfFA_noninjective_witness T hg
  intro h2
  exact hne ((hasInjectiveInterference2_iff (detIC2OfFA T)).mp h2 x1 x1' x2 x2' heq)

/-- Every reduced channel `detIC2OfFA T` with `0 < T.nGen` lies strictly outside the
El Gamal–Costa injective-interference class. -/
theorem not_isElGamalCostaInjective_detIC2OfFA (T : SubgroupTestData) (hg : 0 < T.nGen) :
    ¬ IsElGamalCostaInjective (detIC2OfFA T) :=
  fun ⟨_, h2⟩ => not_hasInjectiveInterference2_detIC2OfFA T hg h2

/-- Every well-formed FA instance reduces to a channel strictly outside the El Gamal–Costa
injective-interference class. -/
theorem not_isElGamalCostaInjective_detIC2OfFA_of_wellFormed (T : SubgroupTestData)
    (hwf : K2.FA.WellFormed T) :
    ¬ IsElGamalCostaInjective (detIC2OfFA T) :=
  not_isElGamalCostaInjective_detIC2OfFA T hwf.nGen_pos

/-- Every positive `t`-parallel grouping `(detIC2OfFA T).group t` lies strictly outside the
El Gamal–Costa injective-interference class. -/
theorem not_isElGamalCostaInjective_detIC2OfFA_group (T : SubgroupTestData) (hg : 0 < T.nGen)
    {t : ℕ} (ht : 0 < t) :
    ¬ IsElGamalCostaInjective ((detIC2OfFA T).group t) :=
  not_isElGamalCostaInjective_group ht (not_hasInjectiveInterference2_detIC2OfFA T hg)

/-- **General DM-IC Theorem 1 (Unconditional)**: Average-error sum capacity of finite
rational two-user discrete memoryless interference channels is uncomputable. -/
theorem DMIC_sum_capacity_uncomputable : DMICSumCapacityUncomputable :=
  dmicSumCapacityUncomputable_of_det IC_sum_capacity_uncomputable

/-- **General DM-IC Theorem 2 (Unconditional)**: Zero-error sum capacity of finite rational
two-user discrete memoryless interference channels is uncomputable. -/
theorem DMIC_zero_error_uncomputable : DMICZeroErrorUncomputable :=
  dmicZeroErrorUncomputable_of_det IC_zero_error_uncomputable

/-- **General DM-IC Theorem 3 (Unconditional)**: Full capacity region of finite rational
two-user discrete memoryless interference channels is uncomputable. -/
theorem DMIC_capacity_region_uncomputable : DMICCapacityRegionUncomputable :=
  dmicCapacityRegionUncomputable_of_det IC_capacity_region_uncomputable

/-- **General DM-IC Theorem 4 (Unconditional)**: No computable generator produces
capacity-region approximation algorithms indexed by alphabet sizes `(a1, a2, b1, b2)` for
finite rational two-user DM-ICs. -/
theorem no_computable_DMIC_alphabet_family : NoComputableDMICAlphabetFamily :=
  noComputableDMICAlphabetFamily_of_det IC_capacity_region_uncomputable

/-! ## Section 8: Upper-Cut Non-RE, `Σ⁰₁`-Completeness, Zero-Error Blocklength Horizon & General DM-IC Parity -/

private lemma rePred_comp_ic {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun a => p (f a)) :=
  Partrec.comp hp hf

/-- Grouped strict rational separation derived from any `ICHaltingGap`:
on YES instances `(r c).toReal < ICZeroErrorSumCapacity (W c)`, and
on NO instances `ICSumCapacity (W c) < (r c).toReal`. -/
private theorem haltingGap_grouped_separation (hgap : ICHaltingGap) :
    ∃ (W : Nat.Partrec.Code → DetIC2) (r : Nat.Partrec.Code → ICRat),
      Computable W ∧ Computable r ∧
      ∀ c : Nat.Partrec.Code,
        (K2.HaltsOnEmptyInput c → (r c).toReal < ICZeroErrorSumCapacity (W c)) ∧
        (¬ K2.HaltsOnEmptyInput c → ICSumCapacity (W c) < (r c).toReal) := by
  obtain ⟨chan, B, epsNum, epsDen, hchan, hB, _heN, heD, hspec⟩ := hgap
  let W : Nat.Partrec.Code → DetIC2 := fun c => (chan c).group (epsDen c)
  have hW : Computable W := DetIC2.computable₂_group.comp hchan heD
  let r : Nat.Partrec.Code → ICRat := fun c => natSubHalfICRat (epsDen c * B c)
  have hr : Computable r :=
    primrec_natSubHalfICRat.to_comp.comp ((Primrec.nat_mul.to_comp).comp heD hB)
  refine ⟨W, r, hW, hr, fun c => ?_⟩
  obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
  have hrc : (r c).toReal = (epsDen c : ℝ) * (B c : ℝ) - 1 / 2 := by
    dsimp only [r]
    rw [natSubHalfICRat_toReal]
    push_cast
    rfl
  constructor
  · intro hh
    have hze := icZeroErrorSumCapacity_group (chan c) heDpos
    have hmul := mul_le_mul_of_nonneg_left (hyes hh) (Nat.cast_nonneg (epsDen c))
    dsimp only [W]
    linarith
  · intro hnh
    have hsum := icSumCapacity_group (chan c) heDpos
    have hmul := mul_le_mul_of_nonneg_left (hno hnh) (Nat.cast_nonneg (epsDen c))
    have hde : (epsDen c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heDpos.ne'
    have hcancel : (epsDen c : ℝ) * ((B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ)) =
        (epsDen c : ℝ) * (B c : ℝ) - (epsNum c : ℝ) := by field_simp
    have heN1 : (1 : ℝ) ≤ (epsNum c : ℝ) := by exact_mod_cast heNpos
    dsimp only [W]
    linarith

/-- Computable many-one reduction from `K2.HaltsOnEmptyInput` to `{(W, r) : r < ICSumCapacity W}`. -/
theorem haltsOnEmptyInput_manyOne_sumCapacity_gt_of_haltingGap (hgap : ICHaltingGap) :
    ∃ f : Nat.Partrec.Code → DetIC2 × ICRat,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        K2.HaltsOnEmptyInput c ↔ (f c).2.toReal < ICSumCapacity (f c).1 := by
  obtain ⟨W, r, hW, hr, hsep⟩ := haltingGap_grouped_separation hgap
  refine ⟨fun c => (W c, r c), hW.pair hr, fun c => ?_⟩
  obtain ⟨hyes, hno⟩ := hsep c
  constructor
  · intro hh
    exact lt_of_lt_of_le (hyes hh) (icZeroErrorSumCapacity_le_icSumCapacity (W c))
  · intro hlt
    by_contra hnh
    linarith [hno hnh]

/-- Computable many-one reduction from `K2.HaltsOnEmptyInput` to
`{(W, r) : r < ICZeroErrorSumCapacity W}` (`Σ⁰₁`-hardness). -/
theorem haltsOnEmptyInput_manyOne_zeroError_gt_of_haltingGap (hgap : ICHaltingGap) :
    ∃ f : Nat.Partrec.Code → DetIC2 × ICRat,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        K2.HaltsOnEmptyInput c ↔ (f c).2.toReal < ICZeroErrorSumCapacity (f c).1 := by
  obtain ⟨W, r, hW, hr, hsep⟩ := haltingGap_grouped_separation hgap
  refine ⟨fun c => (W c, r c), hW.pair hr, fun c => ?_⟩
  obtain ⟨hyes, hno⟩ := hsep c
  constructor
  · exact hyes
  · intro hlt
    by_contra hnh
    have hle := icZeroErrorSumCapacity_le_icSumCapacity (W c)
    linarith [hno hnh]

/-- Ordinary sum capacity is not upper-semicomputable: `{(W, r) : ICSumCapacity W ≤ r}` is
not `REPred`. -/
theorem no_re_sumCapacity_le_of_haltingGap (hgap : ICHaltingGap) :
    ¬ REPred (fun p : DetIC2 × ICRat => ICSumCapacity p.1 ≤ p.2.toReal) := by
  intro hre
  obtain ⟨f, hf, hiff⟩ := haltsOnEmptyInput_manyOne_sumCapacity_gt_of_haltingGap hgap
  have hcomp : REPred (fun c => ¬ K2.HaltsOnEmptyInput c) :=
    (rePred_comp_ic hre hf).of_eq fun c => by rw [hiff c, not_lt]
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- Strict upper cut `{(W, r) : ICSumCapacity W < r}` is not `REPred` (no computable
converging sequence of outer bounds for deterministic IC sum capacity). -/
theorem no_re_sumCapacity_lt_of_haltingGap (hgap : ICHaltingGap) :
    ¬ REPred (fun p : DetIC2 × ICRat => ICSumCapacity p.1 < p.2.toReal) := by
  intro hre
  obtain ⟨W, r, hW, hr, hsep⟩ := haltingGap_grouped_separation hgap
  have hcomp : REPred (fun c => ¬ K2.HaltsOnEmptyInput c) :=
    (rePred_comp_ic hre (hW.pair hr)).of_eq fun c => by
      obtain ⟨hyes, hno⟩ := hsep c
      constructor
      · intro hlt hh
        have hle := icZeroErrorSumCapacity_le_icSumCapacity (W c)
        linarith [hyes hh]
      · exact hno
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- Strict upper cut `{(W, r) : ICZeroErrorSumCapacity W < r}` is not `REPred` (no computable
upper semidecision procedure for deterministic IC zero-error sum capacity). -/
theorem no_re_zeroError_lt_of_haltingGap (hgap : ICHaltingGap) :
    ¬ REPred (fun p : DetIC2 × ICRat => ICZeroErrorSumCapacity p.1 < p.2.toReal) := by
  intro hre
  obtain ⟨W, r, hW, hr, hsep⟩ := haltingGap_grouped_separation hgap
  have hcomp : REPred (fun c => ¬ K2.HaltsOnEmptyInput c) :=
    (rePred_comp_ic hre (hW.pair hr)).of_eq fun c => by
      obtain ⟨hyes, hno⟩ := hsep c
      constructor
      · intro hlt hh
        linarith [hyes hh]
      · intro hnh
        exact lt_of_le_of_lt (icZeroErrorSumCapacity_le_icSumCapacity (W c)) (hno hnh)
  exact ComputablePred.halting_problem_not_re 0 hcomp

/-- Unconditional computable many-one reduction from `K2.HaltsOnEmptyInput` to
`{(W, r) : r < ICSumCapacity W}`. -/
theorem haltsOnEmptyInput_manyOne_IC_sumCapacity_gt :
    ∃ f : Nat.Partrec.Code → DetIC2 × ICRat,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        K2.HaltsOnEmptyInput c ↔ (f c).2.toReal < ICSumCapacity (f c).1 :=
  haltsOnEmptyInput_manyOne_sumCapacity_gt_of_haltingGap haltingGap

/-- Unconditional computable many-one reduction from `K2.HaltsOnEmptyInput` to
`{(W, r) : r < ICZeroErrorSumCapacity W}`. -/
theorem haltsOnEmptyInput_manyOne_IC_zeroError_gt :
    ∃ f : Nat.Partrec.Code → DetIC2 × ICRat,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        K2.HaltsOnEmptyInput c ↔ (f c).2.toReal < ICZeroErrorSumCapacity (f c).1 :=
  haltsOnEmptyInput_manyOne_zeroError_gt_of_haltingGap haltingGap

/-- **Unconditional `Σ⁰₁`-Completeness**: `{(W, r) : r < ICZeroErrorSumCapacity W}` is both
recursively enumerable (`REPred`) and many-one complete for `K2.HaltsOnEmptyInput`. -/
theorem IC_zeroError_gt_sigma1_complete :
    REPred (fun p : DetIC2 × ICRat => p.2.toReal < ICZeroErrorSumCapacity p.1) ∧
    (∃ f : Nat.Partrec.Code → DetIC2 × ICRat,
      Computable f ∧ ∀ c : Nat.Partrec.Code,
        K2.HaltsOnEmptyInput c ↔ (f c).2.toReal < ICZeroErrorSumCapacity (f c).1) :=
  ⟨icZeroErrorSumCapacity_gt_re, haltsOnEmptyInput_manyOne_IC_zeroError_gt⟩

/-- Unconditional non-RE weak upper cut `{(W, r) : ICSumCapacity W ≤ r}`. -/
theorem no_re_IC_sumCapacity_le :
    ¬ REPred (fun p : DetIC2 × ICRat => ICSumCapacity p.1 ≤ p.2.toReal) :=
  no_re_sumCapacity_le_of_haltingGap haltingGap

/-- Unconditional non-RE strict upper cut `{(W, r) : ICSumCapacity W < r}`. -/
theorem no_re_IC_sumCapacity_lt :
    ¬ REPred (fun p : DetIC2 × ICRat => ICSumCapacity p.1 < p.2.toReal) :=
  no_re_sumCapacity_lt_of_haltingGap haltingGap

/-- Unconditional non-RE strict upper cut `{(W, r) : ICZeroErrorSumCapacity W < r}`. -/
theorem no_re_IC_zeroError_lt :
    ¬ REPred (fun p : DetIC2 × ICRat => ICZeroErrorSumCapacity p.1 < p.2.toReal) :=
  no_re_zeroError_lt_of_haltingGap haltingGap

/-! ### Bounded-Blocklength Decidability vs. No Computable Zero-Error Blocklength Horizon -/

private lemma primrec₂_nat_pow_ic : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Predicate: deterministic two-user IC `W` admits a zero-error product code of blocklength
`1 ≤ n ≤ H` with sum rate strictly above `r`. -/
def HasICZeroErrorCodeWithin (W : DetIC2) (H : ℕ) (r : ICRat) : Prop :=
  ∃ (n M1 M2 : ℕ) (C : ICCode W n M1 M2),
    0 < n ∧ n ≤ H ∧ C.ZeroError ∧
    r.toReal < Real.logb 2 (M1 : ℝ) / n + Real.logb 2 (M2 : ℝ) / n

private lemma hasICZeroErrorCodeWithin_iff (W : DetIC2) (H : ℕ) (r : ICRat) :
    HasICZeroErrorCodeWithin W H r ↔
      ∃ n ∈ List.range (H + 1),
      ∃ M1 ∈ List.range ((W.b1 * W.b2) ^ n + 1),
      ∃ M2 ∈ List.range ((W.b1 * W.b2) ^ n + 1),
        r.ltRate n (M1 * M2) ∧ ∃ C : ICCode W n M1 M2, C.ZeroError := by
  have hrate : ∀ {n M1 M2 : ℕ} (C : ICCode W n M1 M2),
      r.ltRate n (M1 * M2) ↔ 0 < n ∧
        r.toReal < Real.logb 2 (M1 : ℝ) / n + Real.logb 2 (M2 : ℝ) / n := by
    intro n M1 M2 C
    rw [r.ltRate_iff (Nat.mul_pos C.M1_pos C.M2_pos), Nat.cast_mul,
      Real.logb_mul (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne'),
      add_div]
  constructor
  · rintro ⟨n, M1, M2, C, hn, hnH, hz, hlt⟩
    have herr0 : C.errors.card = 0 := C.errors_card_eq_zero_iff.mpr hz
    have hprod : M1 * M2 ≤ (W.b1 * W.b2) ^ n := by
      have hmb := C.message_bound
      omega
    have hM1le : M1 ≤ (W.b1 * W.b2) ^ n := le_trans (Nat.le_mul_of_pos_right M1 C.M2_pos) hprod
    have hM2le : M2 ≤ (W.b1 * W.b2) ^ n := le_trans (Nat.le_mul_of_pos_left M2 C.M1_pos) hprod
    exact ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hnH),
      M1, List.mem_range.mpr (Nat.lt_succ_of_le hM1le),
      M2, List.mem_range.mpr (Nat.lt_succ_of_le hM2le),
      (hrate C).mpr ⟨hn, hlt⟩, C, hz⟩
  · rintro ⟨n, hnMem, M1, _, M2, _, hlt, C, hz⟩
    obtain ⟨hn, hsum⟩ := (hrate C).mp hlt
    exact ⟨n, M1, M2, C, hn, Nat.lt_succ_iff.mp (List.mem_range.mp hnMem), hz, hsum⟩

/-- **Unconditional Finite-Horizon Decidability**: deciding whether `W` admits a zero-error
code of blocklength `1 ≤ n ≤ H` with sum rate strictly above `r` is primitive recursive
(`PrimrecPred`), using `ICCode.primrec_exists_zeroError`. -/
theorem primrecPred_hasICZeroErrorCodeWithin :
    PrimrecPred (fun q : DetIC2 × ℕ × ICRat => HasICZeroErrorCodeWithin q.1 q.2.1 q.2.2) := by
  let Q := DetIC2 × ℕ × ICRat
  have hM2body : PrimrecRel (fun (M2 : ℕ) (p : (Q × ℕ) × ℕ) =>
      p.1.1.2.2.ltRate p.1.2 (p.2 * M2) ∧ ∃ C : ICCode p.1.1.1 p.1.2 p.2 M2, C.ZeroError) := by
    let U := ℕ × ((Q × ℕ) × ℕ)
    have hM2 : Primrec fun x : U => x.1 := Primrec.fst
    have hM1 : Primrec fun x : U => x.2.2 := Primrec.snd.comp Primrec.snd
    have hn : Primrec fun x : U => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hW : Primrec fun x : U => x.2.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have hr : Primrec fun x : U => x.2.1.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    exact (ICRat.primrec_ltRate hr hn (Primrec.nat_mul.comp hM1 hM2)).and
      (ICCode.primrec_exists_zeroError hW hn hM1 hM2)
  have hM1body : PrimrecRel (fun (M1 : ℕ) (p : Q × ℕ) =>
      ∃ M2 ∈ List.range ((p.1.1.b1 * p.1.1.b2) ^ p.2 + 1),
        p.1.2.2.ltRate p.2 (M1 * M2) ∧ ∃ C : ICCode p.1.1 p.2 M1 M2, C.ZeroError) := by
    let T := ℕ × (Q × ℕ)
    have hW : Primrec fun x : T => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hn : Primrec fun x : T => x.2.2 := Primrec.snd.comp Primrec.snd
    have hb : Primrec fun x : T => x.2.1.1.b1 * x.2.1.1.b2 :=
      Primrec.nat_mul.comp (DetIC2.primrec_b1.comp hW) (DetIC2.primrec_b2.comp hW)
    have hM2list : Primrec fun x : T => List.range ((x.2.1.1.b1 * x.2.1.1.b2) ^ x.2.2 + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp (primrec₂_nat_pow_ic.comp hb hn))
    exact (PrimrecRel.exists_mem_list hM2body).comp hM2list (Primrec.snd.pair Primrec.fst)
  have hNbody : PrimrecRel (fun (n : ℕ) (q : Q) =>
      ∃ M1 ∈ List.range ((q.1.b1 * q.1.b2) ^ n + 1),
      ∃ M2 ∈ List.range ((q.1.b1 * q.1.b2) ^ n + 1),
        q.2.2.ltRate n (M1 * M2) ∧ ∃ C : ICCode q.1 n M1 M2, C.ZeroError) := by
    let S := ℕ × Q
    have hn : Primrec fun x : S => x.1 := Primrec.fst
    have hW : Primrec fun x : S => x.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun x : S => x.2.1.b1 * x.2.1.b2 :=
      Primrec.nat_mul.comp (DetIC2.primrec_b1.comp hW) (DetIC2.primrec_b2.comp hW)
    have hM1list : Primrec fun x : S => List.range ((x.2.1.b1 * x.2.1.b2) ^ x.1 + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp (primrec₂_nat_pow_ic.comp hb hn))
    exact (PrimrecRel.exists_mem_list hM1body).comp hM1list (Primrec.snd.pair Primrec.fst)
  have hNlist : Primrec fun q : Q => List.range (q.2.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  exact ((PrimrecRel.exists_mem_list hNbody).comp hNlist Primrec.id).of_eq fun q =>
    (hasICZeroErrorCodeWithin_iff q.1 q.2.1 q.2.2).symm

/-- For any computable blocklength horizon `H : DetIC2 → ℕ`, deciding whether `W` achieves
zero-error sum rate strictly above `r` within blocklength `≤ H W` is computable. -/
theorem icZeroError_bounded_blocklength_decidable
    {H : DetIC2 → ℕ} (hH : Computable H) :
    ComputablePred (fun p : DetIC2 × ICRat => HasICZeroErrorCodeWithin p.1 (H p.1) p.2) := by
  obtain ⟨inst, hprim⟩ := primrecPred_hasICZeroErrorCodeWithin
  exact ⟨fun p => inst (p.1, H p.1, p.2),
    hprim.to_comp.comp (Computable.fst.pair ((hH.comp Computable.fst).pair Computable.snd))⟩

private def natSubNatHalfICRat (A m : ℕ) : ICRat :=
  if A ≤ m then (true, 2 * (m - A) + 1, 1) else (false, 2 * (A - m) - 1, 1)

private lemma primrec₂_natSubNatHalfICRat : Primrec₂ natSubNatHalfICRat := by
  have hle : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) :=
    Primrec.nat_le.comp Primrec.fst Primrec.snd
  have hneg : Primrec (fun p : ℕ × ℕ => (true, 2 * (p.2 - p.1) + 1, 1)) :=
    (Primrec.const true).pair
      ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst))).pair (Primrec.const 1))
  have hpos : Primrec (fun p : ℕ × ℕ => (false, 2 * (p.1 - p.2) - 1, 1)) :=
    (Primrec.const false).pair
      ((Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp Primrec.fst Primrec.snd)) (Primrec.const 1)).pair (Primrec.const 1))
  exact Primrec.ite hle hneg hpos

private lemma natSubNatHalfICRat_toReal (A m : ℕ) :
    (natSubNatHalfICRat A m).toReal = (A : ℝ) - (m : ℝ) - 1 / 2 := by
  unfold natSubNatHalfICRat
  split_ifs with h
  · simp only [ICRat.toReal, ICRat.toRat, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub h, Nat.cast_ofNat, Nat.cast_one]
    push_cast
    ring
  · have hlt : m < A := Nat.lt_of_not_ge h
    have h1 : 1 ≤ 2 * (A - m) := by omega
    simp only [ICRat.toReal, ICRat.toRat, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_ofNat, Nat.cast_one]
    push_cast
    ring

/-- No computable blocklength horizon `H(W)` suffices to approximate `ICZeroErrorSumCapacity W`
within any fixed additive error `ε > 0`. -/
def NoComputableICZeroErrorBlockHorizon : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ H : DetIC2 → ℕ,
      Computable H ∧ ∀ W : DetIC2,
        ∃ (n M1 M2 : ℕ) (C : ICCode W n M1 M2),
          0 < n ∧ n ≤ H W ∧ C.ZeroError ∧
          ICZeroErrorSumCapacity W - ε ≤
            Real.logb 2 (M1 : ℝ) / n + Real.logb 2 (M2 : ℝ) / n

/-- Any `ICHaltingGap` rules out any computable zero-error blocklength horizon. -/
theorem noComputableICZeroErrorBlockHorizon_of_haltingGap (hgap : ICHaltingGap) :
    NoComputableICZeroErrorBlockHorizon := by
  obtain ⟨chan, B, epsNum, epsDen, hchan, hB, _heN, heD, hspec⟩ := hgap
  intro ε hε ⟨H, hH, hHspec⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set k : ℕ := m + 2
  have hk : 0 < k := by omega
  let W : Nat.Partrec.Code → DetIC2 := fun c => (chan c).group (k * epsDen c)
  have hW : Computable W :=
    DetIC2.computable₂_group.comp hchan ((Primrec.nat_mul.to_comp).comp (Computable.const k) heD)
  let r : Nat.Partrec.Code → ICRat := fun c => natSubNatHalfICRat (k * epsDen c * B c) m
  have hr : Computable r :=
    primrec₂_natSubNatHalfICRat.to_comp.comp
      ((Primrec.nat_mul.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const k) heD) hB)
      (Computable.const m)
  obtain ⟨inst, hdec⟩ := icZeroError_bounded_blocklength_decidable hH
  have hcomp : ComputablePred (fun c => HasICZeroErrorCodeWithin (W c) (H (W c)) (r c)) :=
    ⟨fun c => inst (W c, r c), hdec.comp (hW.pair hr)⟩
  have hiff : ∀ c : Nat.Partrec.Code,
      HasICZeroErrorCodeWithin (W c) (H (W c)) (r c) ↔ K2.HaltsOnEmptyInput c := by
    intro c
    obtain ⟨heNpos, heDpos, hyes, hno⟩ := hspec c
    have hkd : 0 < k * epsDen c := Nat.mul_pos hk heDpos
    have hrc : (r c).toReal = (k : ℝ) * (epsDen c : ℝ) * (B c : ℝ) - (m : ℝ) - 1 / 2 := by
      dsimp only [r]
      rw [natSubNatHalfICRat_toReal]
      push_cast
      rfl
    constructor
    · rintro ⟨n, M1, M2, C, hn, _, hz, hlt⟩
      by_contra hnh
      have hrate_le : Real.logb 2 (M1 : ℝ) / n + Real.logb 2 (M2 : ℝ) / n ≤
          ICZeroErrorSumCapacity (W c) := le_icZeroErrorSumCapacity hn hz
      have hcap : ICZeroErrorSumCapacity (W c) ≤ ICSumCapacity (W c) :=
        icZeroErrorSumCapacity_le_icSumCapacity (W c)
      have hsum : ICSumCapacity (W c) = ((k * epsDen c : ℕ) : ℝ) * ICSumCapacity (chan c) :=
        icSumCapacity_group (chan c) hkd
      have hmul := mul_le_mul_of_nonneg_left (hno hnh) (Nat.cast_nonneg (k * epsDen c))
      have hde : (epsDen c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heDpos.ne'
      have hcancel : ((k * epsDen c : ℕ) : ℝ) * ((B c : ℝ) - (epsNum c : ℝ) / (epsDen c : ℝ)) =
          (k : ℝ) * (epsDen c : ℝ) * (B c : ℝ) - (k : ℝ) * (epsNum c : ℝ) := by
        push_cast
        field_simp
      have heN1 : (1 : ℝ) ≤ (epsNum c : ℝ) := by exact_mod_cast heNpos
      have hk1 : (k : ℝ) ≤ (k : ℝ) * (epsNum c : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hkm : (k : ℝ) = (m : ℝ) + 2 := by
        dsimp only [k]
        push_cast
        rfl
      linarith
    · intro hh
      obtain ⟨n, M1, M2, C, hn, hnH, hz, happrox⟩ := hHspec (W c)
      have hze : ICZeroErrorSumCapacity (W c) =
          ((k * epsDen c : ℕ) : ℝ) * ICZeroErrorSumCapacity (chan c) :=
        icZeroErrorSumCapacity_group (chan c) hkd
      have hmul := mul_le_mul_of_nonneg_left (hyes hh) (Nat.cast_nonneg (k * epsDen c))
      have hcast : ((k * epsDen c : ℕ) : ℝ) * (B c : ℝ) =
          (k : ℝ) * (epsDen c : ℝ) * (B c : ℝ) := by push_cast; rfl
      refine ⟨n, M1, M2, C, hn, hnH, hz, ?_⟩
      linarith
  exact ComputablePred.halting_problem 0 (hcomp.of_eq hiff)

/-- **Unconditional Blocklength Horizon Impossibility**: no computable function `H : DetIC2 → ℕ`
bounds the blocklength needed to get within `ε > 0` of `ICZeroErrorSumCapacity W`. -/
theorem no_computable_IC_zero_error_blockHorizon : NoComputableICZeroErrorBlockHorizon :=
  noComputableICZeroErrorBlockHorizon_of_haltingGap haltingGap

/-- No computable horizon `H(W, R1, R2)` bounds the shortest witnessing blocklength for
exact power-of-two finite zero-error achievability `HasFiniteZeroErrorPow2Code W R1 R2`. -/
def NoComputableICZeroErrorPow2BlockHorizon : Prop :=
  ¬ ∃ H : DetIC2 × ℕ × ℕ → ℕ,
    Computable H ∧ ∀ (W : DetIC2) (R1 R2 : ℕ),
      HasFiniteZeroErrorPow2Code W R1 R2 →
        ∃ (n : ℕ) (C : ICCode W n (2 ^ (n * R1)) (2 ^ (n * R2))),
          0 < n ∧ n ≤ H (W, R1, R2) ∧ C.ZeroError

/-- Any `ICPairHaltingGap` rules out any computable blocklength horizon for exact
power-of-two finite zero-error achievability. -/
theorem noComputableICZeroErrorPow2BlockHorizon_of_pairHaltingGap
    (hgap : ICPairHaltingGap) : NoComputableICZeroErrorPow2BlockHorizon := by
  rintro ⟨H, hH, hHspec⟩
  let P := (DetIC2 × ℕ × ℕ) × ℕ
  have hbody : PrimrecRel (fun (n : ℕ) (p : DetIC2 × ℕ × ℕ) =>
      0 < n ∧ ∃ C : ICCode p.1 n (2 ^ (n * p.2.1)) (2 ^ (n * p.2.2)), C.ZeroError) := by
    let S := ℕ × (DetIC2 × ℕ × ℕ)
    have hn : Primrec fun x : S => x.1 := Primrec.fst
    have hW : Primrec fun x : S => x.2.1 := Primrec.fst.comp Primrec.snd
    have hR1 : Primrec fun x : S => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hR2 : Primrec fun x : S => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hM1 : Primrec fun x : S => 2 ^ (x.1 * x.2.2.1) :=
      primrec₂_nat_pow_ic.comp (Primrec.const 2) (Primrec.nat_mul.comp hn hR1)
    have hM2 : Primrec fun x : S => 2 ^ (x.1 * x.2.2.2) :=
      primrec₂_nat_pow_ic.comp (Primrec.const 2) (Primrec.nat_mul.comp hn hR2)
    exact (Primrec.nat_lt.comp (Primrec.const 0) hn).and
      (ICCode.primrec_exists_zeroError hW hn hM1 hM2)
  have hlist : Primrec fun q : P => List.range (q.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)
  obtain ⟨inst, hprim⟩ := (PrimrecRel.exists_mem_list hbody).comp hlist Primrec.fst
  have hcomp : ComputablePred (fun p : DetIC2 × ℕ × ℕ =>
      HasFiniteZeroErrorPow2Code p.1 p.2.1 p.2.2) := by
    refine (Computable.computablePred (hprim.to_comp.comp (Computable.id.pair hH))).of_eq fun p => ?_
    change (∃ n ∈ List.range (H p + 1), 0 < n ∧
        ∃ C : ICCode p.1 n (2 ^ (n * p.2.1)) (2 ^ (n * p.2.2)), C.ZeroError) ↔
      HasFiniteZeroErrorPow2Code p.1 p.2.1 p.2.2
    constructor
    · rintro ⟨n, _, hn, C, hz⟩
      exact ⟨n, C, hn, hz⟩
    · intro hpow
      obtain ⟨n, C, hn, hnH, hz⟩ := hHspec p.1 p.2.1 p.2.2 hpow
      exact ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hnH), hn, C, hz⟩
  exact no_decidable_hasFiniteZeroErrorPow2Code_of_pairHaltingGap hgap hcomp

/-- Unconditional impossibility of a computable blocklength horizon for exact power-of-two
finite zero-error achievability. -/
theorem no_computable_IC_zero_error_pow2_blockHorizon :
    NoComputableICZeroErrorPow2BlockHorizon :=
  noComputableICZeroErrorPow2BlockHorizon_of_pairHaltingGap pairHaltingGap

/-! ### General Rational DM-IC Parity Corollaries -/

/-- General DM-IC strict sum-capacity threshold `r < DMICSumCapacity N` is undecidable. -/
theorem no_decidable_DMIC_sumCapacity_gt :
    ¬ ComputablePred (fun p : RatDMIC2 × ICRat => p.2.toReal < DMICSumCapacity p.1) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_sumCapacity_gt
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [dmicSumCapacity_toRatDMIC2])

/-- General DM-IC weak sum-capacity threshold `r ≤ DMICSumCapacity N` is undecidable. -/
theorem no_decidable_DMIC_sumCapacity_ge :
    ¬ ComputablePred (fun p : RatDMIC2 × ICRat => p.2.toReal ≤ DMICSumCapacity p.1) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_sumCapacity_ge
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [dmicSumCapacity_toRatDMIC2])

/-- General DM-IC strict zero-error threshold `r < DMICZeroErrorSumCapacity N` is undecidable. -/
theorem no_decidable_DMIC_zeroError_gt :
    ¬ ComputablePred (fun p : RatDMIC2 × ICRat => p.2.toReal < DMICZeroErrorSumCapacity p.1) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_zeroError_gt
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [dmicZeroErrorSumCapacity_toRatDMIC2])

/-- General DM-IC weak zero-error threshold `r ≤ DMICZeroErrorSumCapacity N` is undecidable. -/
theorem no_decidable_DMIC_zeroError_ge :
    ¬ ComputablePred (fun p : RatDMIC2 × ICRat => p.2.toReal ≤ DMICZeroErrorSumCapacity p.1) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_zeroError_ge
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [dmicZeroErrorSumCapacity_toRatDMIC2])

/-- General DM-IC weak upper cut `DMICSumCapacity N ≤ r` is not `REPred`. -/
theorem no_re_DMIC_sumCapacity_le :
    ¬ REPred (fun p : RatDMIC2 × ICRat => DMICSumCapacity p.1 ≤ p.2.toReal) := by
  intro hre
  exact no_re_IC_sumCapacity_le
    ((rePred_comp_ic hre
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd)).of_eq
      fun p => by simp [dmicSumCapacity_toRatDMIC2])

/-- General DM-IC strict upper cut `DMICSumCapacity N < r` is not `REPred`. -/
theorem no_re_DMIC_sumCapacity_lt :
    ¬ REPred (fun p : RatDMIC2 × ICRat => DMICSumCapacity p.1 < p.2.toReal) := by
  intro hre
  exact no_re_IC_sumCapacity_lt
    ((rePred_comp_ic hre
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd)).of_eq
      fun p => by simp [dmicSumCapacity_toRatDMIC2])

/-- General DM-IC weak zero-error upper cut `DMICZeroErrorSumCapacity N ≤ r` is not `REPred`. -/
theorem no_re_DMIC_zeroError_le :
    ¬ REPred (fun p : RatDMIC2 × ICRat => DMICZeroErrorSumCapacity p.1 ≤ p.2.toReal) := by
  intro hre
  exact no_re_IC_zeroError_le
    ((rePred_comp_ic hre
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd)).of_eq
      fun p => by simp [dmicZeroErrorSumCapacity_toRatDMIC2])

/-- General DM-IC strict zero-error upper cut `DMICZeroErrorSumCapacity N < r` is not `REPred`. -/
theorem no_re_DMIC_zeroError_lt :
    ¬ REPred (fun p : RatDMIC2 × ICRat => DMICZeroErrorSumCapacity p.1 < p.2.toReal) := by
  intro hre
  exact no_re_IC_zeroError_lt
    ((rePred_comp_ic hre
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd)).of_eq
      fun p => by simp [dmicZeroErrorSumCapacity_toRatDMIC2])

/-- General DM-IC integer rate-pair membership in `InDMICCapacityRegion` is undecidable. -/
theorem no_decidable_DMIC_inCapacityRegion_nat :
    ¬ ComputablePred (fun p : RatDMIC2 × ℕ × ℕ =>
      InDMICCapacityRegion p.1 ((p.2.1 : ℝ), (p.2.2 : ℝ))) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_inCapacityRegion_nat
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [inDMICCapacityRegion_toRatDMIC2])

/-- General DM-IC rational rate-pair membership in `InDMICCapacityRegion` is undecidable. -/
theorem no_decidable_DMIC_inCapacityRegion_rat :
    ¬ ComputablePred (fun p : RatDMIC2 × ICRat × ICRat =>
      InDMICCapacityRegion p.1 (p.2.1.toReal, p.2.2.toReal)) := by
  intro ⟨_, hdec⟩
  exact no_decidable_IC_inCapacityRegion_rat
    ((Computable.computablePred (hdec.comp
      ((DetIC2.primrec_toRatDMIC2.to_comp.comp Computable.fst).pair Computable.snd))).of_eq
      fun p => by simp [inDMICCapacityRegion_toRatDMIC2])

/-- Two-sided Hausdorff approximation of `InDMICCapacityRegion N` in Euclidean (`ℓ₂`) norm. -/
def ApproximatesDMICCapacityRegionL2 (N : RatDMIC2) (L : List (ICRat × ICRat)) (ε : ℝ) : Prop :=
  (∀ R, InDMICCapacityRegion N R →
    ∃ p ∈ L, (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2) ∧
  (∀ p ∈ L, ∃ R, InDMICCapacityRegion N R ∧
    (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2)

/-- No uniform computable algorithm approximates `InDMICCapacityRegion N` within any fixed
Euclidean (`ℓ₂`) Hausdorff error `ε > 0`. -/
def DMICCapacityRegionUncomputableL2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 → List (ICRat × ICRat), Computable f ∧
    ∀ N, ApproximatesDMICCapacityRegionL2 N (f N) ε

/-- Unconditional Euclidean (`ℓ₂`) Hausdorff capacity-region uncomputability for general
rational two-user DM-ICs. -/
theorem DMIC_capacity_region_uncomputable_L2 : DMICCapacityRegionUncomputableL2 := by
  intro ε hε ⟨f, hf, hspec⟩
  refine IC_capacity_region_uncomputable_L2 ε hε
    ⟨fun W => f W.toRatDMIC2, hf.comp DetIC2.primrec_toRatDMIC2.to_comp, fun W => ?_⟩
  simpa [ApproximatesICCapacityRegionL2, ApproximatesDMICCapacityRegionL2,
    inDMICCapacityRegion_toRatDMIC2] using hspec W.toRatDMIC2

/-- Maximum alphabet size `max(a1, a2, b1, b2)` of a rational two-user DM-IC. -/
def RatDMIC2.maxDim (N : RatDMIC2) : ℕ := max (max N.a1 N.a2) (max N.b1 N.b2)

/-- No computable generator produces general DM-IC capacity-region algorithms indexed by
maximum alphabet size `max(a1, a2, b1, b2)`. -/
def NoComputableDMICMaxAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ N : RatDMIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ (gen N.maxDim).eval (Encodable.encode N) ∧
      ApproximatesDMICCapacityRegion N L ε

/-- Unconditional non-existence of a computable max-alphabet-indexed DM-IC capacity-region
family. -/
theorem no_computable_DMIC_max_alphabet_family : NoComputableDMICMaxAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let maxTuple : ℕ × ℕ × ℕ × ℕ → ℕ := fun d => max (max d.1 d.2.1) (max d.2.2.1 d.2.2.2)
  have hmaxT : Primrec maxTuple :=
    primrec₂_nat_max.comp
      (primrec₂_nat_max.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec₂_nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact no_computable_DMIC_alphabet_family ε hε
    ⟨gen ∘ maxTuple, hgen.comp hmaxT.to_comp, fun N => hspec N⟩

/-- No computable generator produces general DM-IC sum-capacity approximation algorithms
indexed by `(a1, a2, b1, b2)`. -/
def NoComputableDMICSumCapacityAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ N : RatDMIC2, ∃ q : ICRat,
      Encodable.encode q ∈ (gen N.dims).eval (Encodable.encode N) ∧
      |q.toReal - DMICSumCapacity N| ≤ ε

/-- No computable generator produces general DM-IC zero-error sum-capacity approximation
algorithms indexed by `(a1, a2, b1, b2)`. -/
def NoComputableDMICZeroErrorAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ N : RatDMIC2, ∃ q : ICRat,
      Encodable.encode q ∈ (gen N.dims).eval (Encodable.encode N) ∧
      |q.toReal - DMICZeroErrorSumCapacity N| ≤ ε

/-- Unconditional non-existence of a computable alphabet-indexed DM-IC sum-capacity family. -/
theorem no_computable_DMIC_sum_capacity_alphabet_family :
    NoComputableDMICSumCapacityAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  choose f hf happrox using hspec
  have hg : Partrec (fun N : RatDMIC2 => (gen N.dims).eval (Encodable.encode N)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp RatDMIC2.primrec_dims.to_comp) Computable.encode
  exact DMIC_sum_capacity_uncomputable ε hε ⟨f, Computable.encode_iff.mp (hg.of_eq_tot hf), happrox⟩

/-- Unconditional non-existence of a computable alphabet-indexed DM-IC zero-error family. -/
theorem no_computable_DMIC_zero_error_alphabet_family :
    NoComputableDMICZeroErrorAlphabetFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  choose f hf happrox using hspec
  have hg : Partrec (fun N : RatDMIC2 => (gen N.dims).eval (Encodable.encode N)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp RatDMIC2.primrec_dims.to_comp) Computable.encode
  exact DMIC_zero_error_uncomputable ε hε ⟨f, Computable.encode_iff.mp (hg.of_eq_tot hf), happrox⟩

/-- No uniform computable approximation scheme approximates `DMICSumCapacity N` within
`1 / (k + 1)` given `(N, k)`. -/
def NoDMICSumCapacityApproximationScheme : Prop :=
  ¬ ∃ f : RatDMIC2 → ℕ → ICRat, Computable₂ f ∧
    ∀ (N : RatDMIC2) (k : ℕ), |(f N k).toReal - DMICSumCapacity N| ≤ 1 / ((k : ℝ) + 1)

/-- No uniform computable approximation scheme approximates `DMICZeroErrorSumCapacity N`
within `1 / (k + 1)` given `(N, k)`. -/
def NoDMICZeroErrorApproximationScheme : Prop :=
  ¬ ∃ f : RatDMIC2 → ℕ → ICRat, Computable₂ f ∧
    ∀ (N : RatDMIC2) (k : ℕ), |(f N k).toReal - DMICZeroErrorSumCapacity N| ≤ 1 / ((k : ℝ) + 1)

/-- No uniform computable approximation scheme approximates `InDMICCapacityRegion N` within
Hausdorff `ℓ∞`-error `1 / (k + 1)` given `(N, k)`. -/
def NoDMICCapacityRegionApproximationScheme : Prop :=
  ¬ ∃ f : RatDMIC2 → ℕ → List (ICRat × ICRat), Computable₂ f ∧
    ∀ (N : RatDMIC2) (k : ℕ), ApproximatesDMICCapacityRegion N (f N k) (1 / ((k : ℝ) + 1))

theorem no_DMIC_sum_capacity_approximation_scheme : NoDMICSumCapacityApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact DMIC_sum_capacity_uncomputable 1 one_pos
    ⟨fun N => f N 0, hf.comp Computable.id (Computable.const 0), fun N => by simpa using hspec N 0⟩

theorem no_DMIC_zero_error_approximation_scheme : NoDMICZeroErrorApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact DMIC_zero_error_uncomputable 1 one_pos
    ⟨fun N => f N 0, hf.comp Computable.id (Computable.const 0), fun N => by simpa using hspec N 0⟩

theorem no_DMIC_capacity_region_approximation_scheme : NoDMICCapacityRegionApproximationScheme := by
  rintro ⟨f, hf, hspec⟩
  exact DMIC_capacity_region_uncomputable 1 one_pos
    ⟨fun N => f N 0, hf.comp Computable.id (Computable.const 0), fun N => by simpa using hspec N 0⟩

end IC

/-! ## Axiom Checks for Section 8 Grouping, Generic Reductions & Unconditional Main Theorems -/
#print axioms IC.DetIC2.primrec₂_tensor
#print axioms IC.DetIC2.primrec₂_group
#print axioms IC.inICCapacityRegion_group
#print axioms IC.icSumCapacity_group
#print axioms IC.icZeroErrorSumCapacity_group
#print axioms IC.icSumCapacity_group_all
#print axioms IC.icZeroErrorSumCapacity_group_all
#print axioms IC.icHaltingGap_of_faReduction
#print axioms IC.icPairHaltingGap_of_pairFAReduction
#print axioms IC.icSumCapacityUncomputable_of_faReduction
#print axioms IC.icZeroErrorUncomputable_of_faReduction
#print axioms IC.icCapacityRegionUncomputable_of_faReduction
#print axioms IC.noComputableICAlphabetFamily_of_faReduction
#print axioms IC.no_decidable_sumCapacity_gt_of_haltingGap
#print axioms IC.no_decidable_sumCapacity_ge_of_haltingGap
#print axioms IC.no_decidable_zeroError_gt_of_haltingGap
#print axioms IC.no_decidable_zeroError_ge_of_haltingGap
#print axioms IC.no_re_zeroError_le_of_haltingGap
#print axioms IC.no_re_zeroError_le_of_faReduction
#print axioms IC.no_decidable_inICCapacityRegion_nat_of_pairHaltingGap
#print axioms IC.no_decidable_inICCapacityRegion_rat_of_pairHaltingGap
#print axioms IC.no_decidable_hasFiniteZeroErrorPow2Code_of_pairHaltingGap
#print axioms IC.no_decidable_hasFiniteZeroErrorCode_nat_of_pairHaltingGap
#print axioms IC.no_decidable_hasFiniteZeroErrorCode_rat_of_pairHaltingGap
#print axioms IC.icCapacityRegionUncomputableL2_of_capacityRegionUncomputable
#print axioms IC.noComputableICMaxAlphabetFamily_of_noComputableICAlphabetFamily
#print axioms IC.noComputableICSumCapacityAlphabetFamily_of_sumCapacityUncomputable
#print axioms IC.noComputableICZeroErrorAlphabetFamily_of_zeroErrorUncomputable
#print axioms IC.noICSumCapacityApproximationScheme_of_sumCapacityUncomputable
#print axioms IC.noICZeroErrorApproximationScheme_of_zeroErrorUncomputable
#print axioms IC.noICCapacityRegionApproximationScheme_of_capacityRegionUncomputable
#print axioms IC.hasInjectiveInterference2_iff
#print axioms IC.not_isElGamalCostaInjective_of_witness
#print axioms IC.not_hasInjectiveInterference2_tensor_left
#print axioms IC.not_hasInjectiveInterference2_tensor_right
#print axioms IC.not_isElGamalCostaInjective_group
#print axioms IC.RatDMIC2.primrec_validRaw
#print axioms IC.DetIC2.primrec_toRatDMIC2
#print axioms IC.dmicSumCapacity_toRatDMIC2
#print axioms IC.dmicZeroErrorSumCapacity_toRatDMIC2
#print axioms IC.dmicSumCapacityUncomputable_of_det
#print axioms IC.dmicZeroErrorUncomputable_of_det
#print axioms IC.dmicCapacityRegionUncomputable_of_det
#print axioms IC.noComputableDMICAlphabetFamily_of_det
#print axioms IC.yes_hasFiniteZeroErrorPow2Code
#print axioms IC.pairFAReduction
#print axioms IC.faReduction
#print axioms IC.pairHaltingGap
#print axioms IC.haltingGap
#print axioms IC.IC_sum_capacity_uncomputable
#print axioms IC.IC_zero_error_uncomputable
#print axioms IC.IC_capacity_region_uncomputable
#print axioms IC.no_computable_IC_alphabet_family
#print axioms IC.no_decidable_IC_sumCapacity_gt
#print axioms IC.no_decidable_IC_sumCapacity_ge
#print axioms IC.no_decidable_IC_zeroError_gt
#print axioms IC.no_decidable_IC_zeroError_ge
#print axioms IC.no_re_IC_zeroError_le
#print axioms IC.no_decidable_IC_inCapacityRegion_nat
#print axioms IC.no_decidable_IC_inCapacityRegion_rat
#print axioms IC.no_decidable_IC_hasFiniteZeroErrorPow2Code
#print axioms IC.no_decidable_IC_hasFiniteZeroErrorCode_nat
#print axioms IC.no_decidable_IC_hasFiniteZeroErrorCode_rat
#print axioms IC.IC_capacity_region_uncomputable_L2
#print axioms IC.no_computable_IC_max_alphabet_family
#print axioms IC.no_computable_IC_sum_capacity_alphabet_family
#print axioms IC.no_computable_IC_zero_error_alphabet_family
#print axioms IC.no_IC_sum_capacity_approximation_scheme
#print axioms IC.no_IC_zero_error_approximation_scheme
#print axioms IC.no_IC_capacity_region_approximation_scheme
#print axioms IC.not_hasInjectiveInterference2_detIC2OfFA
#print axioms IC.not_isElGamalCostaInjective_detIC2OfFA
#print axioms IC.not_isElGamalCostaInjective_detIC2OfFA_of_wellFormed
#print axioms IC.not_isElGamalCostaInjective_detIC2OfFA_group
#print axioms IC.DMIC_sum_capacity_uncomputable
#print axioms IC.DMIC_zero_error_uncomputable
#print axioms IC.DMIC_capacity_region_uncomputable
#print axioms IC.no_computable_DMIC_alphabet_family
#print axioms IC.haltsOnEmptyInput_manyOne_sumCapacity_gt_of_haltingGap
#print axioms IC.haltsOnEmptyInput_manyOne_zeroError_gt_of_haltingGap
#print axioms IC.no_re_sumCapacity_le_of_haltingGap
#print axioms IC.no_re_sumCapacity_lt_of_haltingGap
#print axioms IC.no_re_zeroError_lt_of_haltingGap
#print axioms IC.haltsOnEmptyInput_manyOne_IC_sumCapacity_gt
#print axioms IC.haltsOnEmptyInput_manyOne_IC_zeroError_gt
#print axioms IC.IC_zeroError_gt_sigma1_complete
#print axioms IC.no_re_IC_sumCapacity_le
#print axioms IC.no_re_IC_sumCapacity_lt
#print axioms IC.no_re_IC_zeroError_lt
#print axioms IC.primrecPred_hasICZeroErrorCodeWithin
#print axioms IC.icZeroError_bounded_blocklength_decidable
#print axioms IC.noComputableICZeroErrorBlockHorizon_of_haltingGap
#print axioms IC.no_computable_IC_zero_error_blockHorizon
#print axioms IC.noComputableICZeroErrorPow2BlockHorizon_of_pairHaltingGap
#print axioms IC.no_computable_IC_zero_error_pow2_blockHorizon
#print axioms IC.no_decidable_DMIC_sumCapacity_gt
#print axioms IC.no_decidable_DMIC_sumCapacity_ge
#print axioms IC.no_decidable_DMIC_zeroError_gt
#print axioms IC.no_decidable_DMIC_zeroError_ge
#print axioms IC.no_re_DMIC_sumCapacity_le
#print axioms IC.no_re_DMIC_sumCapacity_lt
#print axioms IC.no_re_DMIC_zeroError_le
#print axioms IC.no_re_DMIC_zeroError_lt
#print axioms IC.no_decidable_DMIC_inCapacityRegion_nat
#print axioms IC.no_decidable_DMIC_inCapacityRegion_rat
#print axioms IC.DMIC_capacity_region_uncomputable_L2
#print axioms IC.no_computable_DMIC_max_alphabet_family
#print axioms IC.no_computable_DMIC_sum_capacity_alphabet_family
#print axioms IC.no_computable_DMIC_zero_error_alphabet_family
#print axioms IC.no_DMIC_sum_capacity_approximation_scheme
#print axioms IC.no_DMIC_zero_error_approximation_scheme
#print axioms IC.no_DMIC_capacity_region_approximation_scheme
