module

public import IndexCoding.Defs

/-!
# Matroid loop/coloop reduction, index-graph invariance, copy amplification, and raw compilation

This module imports only `IndexCoding.Defs` and supplies the structural and computability
infrastructure needed by `IndexCoding.MainTheorem`:

1. **Vertex-relabelling invariance** for `AsymptoticStorageRate`, `BroadcastRate`, and
   `ZeroErrorBroadcastRate`.
2. **Trivial 1-vertex instance** `trivialIndex` (`v = 1`, `side 0 = ∅`, `γ = 0`) for the
   empty-core matroid case.
3. **Disjoint-copy amplification** `disjointCopy I r` (`storageMax = (storageMax I t)^r`,
   `AsymptoticStorageRate (disjointCopy I r) = r * AsymptoticStorageRate I`) together with
   its primitive-recursive raw-table compiler `rawDisjointCopy`.
4. **Loop and coloop removal** (`core`, `restrictCore`): removing loops and coloops from any
   `M : FiniteMatroid m` yields a reduced matroid whenever `M.core.Nonempty`, and preserves
   `entropyDistance` **exactly** (`M.entropyDistance = M.restrictCore.entropyDistance`), so
   `AlmostEntropic M ↔ AlmostEntropic M.restrictCore` (with empty core always almost entropic).
5. **Explicit primitive-recursive raw reduction** `rawMatroidToRawIndex : RawMatroid → RawIndex × ℕ`,
   coupled with `explicitCircuitGraph` so computability is completely decoupled from
   `Classical.choice` / `Finset.equivFin`.
-/

@[expose] public section

namespace IndexCoding

open scoped Classical BigOperators

/-! ## Section 1: Vertex-relabelling invariance -/

section Relabelling

variable {v t b : ℕ}

/-- Permuting coordinates of a message tuple along `e : Fin v ≃ Fin v`. -/
def permuteTuples (e : Fin v ≃ Fin v) : Tuples v t ≃ Tuples v t where
  toFun x i := x (e.symm i)
  invFun y j := y (e j)
  left_inv x := by funext j; simp
  right_inv y := by funext i; simp

theorem storageSet_map_permuteTuples {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i)
    {S : Finset (Tuples v t)} (hS : StorageSet I₁ S) :
    StorageSet I₂ (S.map (permuteTuples (t := t) e).toEmbedding) := by
  intro x' hx' y' hy' i hside
  rcases Finset.mem_map.mp hx' with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hy' with ⟨y, hy, rfl⟩
  change x (e.symm i) = y (e.symm i)
  apply hS x hx y hy (e.symm i)
  intro j hj
  have hj' : e j ∈ I₂.side i := by
    have := (he (e.symm i) j).mpr hj
    simpa using this
  have hEq := hside (e j) hj'
  simpa [permuteTuples] using hEq

theorem storageMax_eq_of_equiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) (t : ℕ) :
    storageMax I₁ t = storageMax I₂ t := by
  have hle : ∀ {J₁ J₂ : IndexInstance v} (f : Fin v ≃ Fin v),
      (∀ i j, f j ∈ J₂.side (f i) ↔ j ∈ J₁.side i) →
      storageMax J₁ t ≤ storageMax J₂ t := by
    intro J₁ J₂ f hf
    obtain ⟨S, hS, hcard⟩ := exists_storageMax J₁ t
    rw [← hcard]
    have hmap := storageSet_map_permuteTuples (t := t) f hf hS
    simpa using hmap.card_le
  refine le_antisymm (hle e he) (hle e.symm ?_)
  intro i j
  have := he (e.symm i) (e.symm j)
  simpa using this.symm

theorem asymptoticStorageRate_eq_of_equiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    AsymptoticStorageRate I₁ = AsymptoticStorageRate I₂ := by
  unfold AsymptoticStorageRate
  congr 1
  ext r
  simp [storageMax_eq_of_equiv e he]

/-- Transport an `IndexCode` along a graph isomorphism `e : Fin v ≃ Fin v`. -/
def IndexCode.mapEquiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i)
    (C : IndexCode I₁ t b) : IndexCode I₂ t b where
  enc y := C.enc ((permuteTuples (t := t) e).symm y)
  dec i msg s :=
    C.dec (e.symm i) msg fun j =>
      s ⟨e j.val, by
        have := (he (e.symm i) j.val).mpr j.property
        simpa using this⟩

theorem IndexCode.mapEquiv_success_iff {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i)
    (C : IndexCode I₁ t b) (y : Tuples v t) :
    (C.mapEquiv e he).Success y ↔ C.Success ((permuteTuples (t := t) e).symm y) := by
  constructor
  · intro h i
    have hi := h (e i)
    simp only [IndexCode.mapEquiv, permuteTuples, Equiv.coe_fn_symm_mk] at hi ⊢
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  · intro h i
    have hi := h (e.symm i)
    simp only [IndexCode.mapEquiv, permuteTuples, Equiv.coe_fn_symm_mk,
      Equiv.apply_symm_apply] at hi ⊢
    exact hi

theorem IndexCode.mapEquiv_avgError {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i)
    (C : IndexCode I₁ t b) :
    (C.mapEquiv e he).avgError = C.avgError := by
  unfold IndexCode.avgError
  congr 2
  have hcard : (C.mapEquiv e he).successSet.card = C.successSet.card := by
    refine Finset.card_bij (fun y _ => (permuteTuples (t := t) e).symm y) ?_ ?_ ?_
    · intro y hy
      rw [IndexCode.mem_successSet] at hy ⊢
      exact (C.mapEquiv_success_iff e he y).mp hy
    · intro y₁ _ y₂ _ h
      exact (permuteTuples (t := t) e).symm.injective h
    · intro x hx
      refine ⟨permuteTuples (t := t) e x, ?_, by simp⟩
      rw [IndexCode.mem_successSet] at hx ⊢
      exact (C.mapEquiv_success_iff e he _).mpr (by simpa using hx)
  exact_mod_cast hcard

theorem broadcastAchievable_iff_of_equiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) (z : Bool) (R : ℝ) :
    BroadcastAchievable I₁ z R ↔ BroadcastAchievable I₂ z R := by
  have himp : ∀ {J₁ J₂ : IndexInstance v} (f : Fin v ≃ Fin v),
      (∀ i j, f j ∈ J₂.side (f i) ↔ j ∈ J₁.side i) →
      BroadcastAchievable J₁ z R → BroadcastAchievable J₂ z R := by
    intro J₁ J₂ f hf h ε hε T
    obtain ⟨t, b, ht, hT, hrate, C, herr⟩ := h ε hε T
    refine ⟨t, b, ht, hT, hrate, C.mapEquiv f hf, ?_⟩
    cases z
    · simpa [C.mapEquiv_avgError f hf] using herr
    · intro y
      exact (C.mapEquiv_success_iff f hf y).mpr (herr _)
  refine ⟨himp e he, himp e.symm ?_⟩
  intro i j
  have := he (e.symm i) (e.symm j)
  simpa using this.symm

theorem broadcastRate_eq_of_equiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    BroadcastRate I₁ = BroadcastRate I₂ := by
  unfold BroadcastRate
  congr 1
  ext R
  exact broadcastAchievable_iff_of_equiv e he false R

theorem zeroErrorBroadcastRate_eq_of_equiv {I₁ I₂ : IndexInstance v} (e : Fin v ≃ Fin v)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    ZeroErrorBroadcastRate I₁ = ZeroErrorBroadcastRate I₂ := by
  unfold ZeroErrorBroadcastRate
  congr 1
  ext R
  exact broadcastAchievable_iff_of_equiv e he true R

end Relabelling

/-! ## Section 2: Trivial 1-vertex instance for empty-core matroids -/

/-- Single receiver with no side information (`v = 1`, `γ = 0`, `β = 1`). -/
def trivialIndex : IndexInstance 1 where
  side _ := ∅
  no_self _ := Finset.notMem_empty _

theorem storageMax_trivialIndex (t : ℕ) : storageMax trivialIndex t = 1 := by
  refine le_antisymm ?_ (storageMax_pos trivialIndex t)
  obtain ⟨S, hS, hcard⟩ := exists_storageMax trivialIndex t
  rw [← hcard]
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  funext i
  exact hS x hx y hy i (by simp [trivialIndex])

theorem asymptoticStorageRate_trivialIndex : AsymptoticStorageRate trivialIndex = 0 := by
  refine le_antisymm ?_ ?_
  · refine asymptoticStorageRate_le trivialIndex fun t ht => ?_
    simp [storageMax_trivialIndex]
  · have h := storageRate_le trivialIndex Nat.one_pos
    simpa [storageMax_trivialIndex] using h

theorem trivialIndex_toRaw : trivialIndex.toRaw = (1, [false]) := by
  decide

/-! ## Section 3: Disjoint-copy amplification (`I^{⊕ r}`) -/

section DisjointCopy

/-- `r` vertex-disjoint copies of `I`, indexed by `Fin r × Fin v ≃ Fin (r * v)`. -/
def disjointCopy {v : ℕ} (I : IndexInstance v) (r : ℕ) : IndexInstance (r * v) where
  side idx :=
    let p := (finProdFinEquiv (m := r) (n := v)).symm idx
    (I.side p.2).map
      ⟨fun j => finProdFinEquiv (p.1, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  no_self idx := by
    intro h
    rcases Finset.mem_map.mp h with ⟨j, hj, hEq⟩
    change finProdFinEquiv (((finProdFinEquiv (m := r) (n := v)).symm idx).1, j) = idx at hEq
    have hp : ((finProdFinEquiv (m := r) (n := v)).symm idx).2 = j := by
      have hsym := congrArg (finProdFinEquiv (m := r) (n := v)).symm hEq
      rw [Equiv.symm_apply_apply] at hsym
      exact (Prod.mk.inj hsym).2.symm
    exact I.no_self _ (hp ▸ hj)

theorem mem_side_disjointCopy {v : ℕ} (I : IndexInstance v) (r : ℕ)
    (c : Fin r) (i : Fin v) (k : Fin (r * v)) :
    k ∈ (disjointCopy I r).side (finProdFinEquiv (c, i)) ↔
      ∃ j ∈ I.side i, k = finProdFinEquiv (c, j) := by
  simp only [disjointCopy, Equiv.symm_apply_apply, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem storageMax_disjointCopy {v : ℕ} (I : IndexInstance v) (r t : ℕ) :
    storageMax (disjointCopy I r) t = (storageMax I t) ^ r := by
  let slice : Fin r → Tuples (r * v) t → Tuples v t :=
    fun c x j => x (finProdFinEquiv (c, j))
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_storageMax (disjointCopy I r) t
    rw [← hcard]
    have hslice : ∀ c : Fin r, StorageSet I (S.image (slice c)) := by
      intro c u hu w hw i hside
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      refine hS x hx y hy (finProdFinEquiv (c, i)) ?_
      intro k hk
      rcases (mem_side_disjointCopy I r c i k).mp hk with ⟨j, hj, rfl⟩
      exact hside j hj
    let P : Finset (Fin r → Tuples v t) := Fintype.piFinset (fun c => S.image (slice c))
    have hcard_le : S.card ≤ P.card := by
      refine Finset.card_le_card_of_injOn (fun x c => slice c x) ?_ ?_
      · intro x hx
        simp only [P, Finset.mem_coe, Fintype.mem_piFinset]
        intro c
        exact Finset.mem_image_of_mem _ hx
      · intro x _ y _ hxy
        funext idx
        obtain ⟨⟨c, j⟩, rfl⟩ := (finProdFinEquiv (m := r) (n := v)).surjective idx
        exact congrFun (congrFun hxy c) j
    calc S.card
        ≤ P.card := hcard_le
      _ = ∏ c : Fin r, (S.image (slice c)).card := Fintype.card_piFinset _
      _ ≤ ∏ _c : Fin r, storageMax I t :=
        Finset.prod_le_prod fun c _ => (hslice c).card_le
      _ = (storageMax I t) ^ r := by simp
  · obtain ⟨S₀, hS₀, hcard₀⟩ := exists_storageMax I t
    let emb : (Fin r → Tuples v t) ≃ Tuples (r * v) t :=
      { toFun f idx :=
          let p := (finProdFinEquiv (m := r) (n := v)).symm idx
          f p.1 p.2
        invFun x c := slice c x
        left_inv f := by
          funext c j
          simp only [slice, Equiv.symm_apply_apply]
        right_inv x := by
          funext idx
          simp only [slice, Prod.mk.eta, Equiv.apply_symm_apply] }
    let S : Finset (Tuples (r * v) t) := (Fintype.piFinset fun _ : Fin r => S₀).map emb.toEmbedding
    have hS : StorageSet (disjointCopy I r) S := by
      intro x hx y hy idx hside
      rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨g, hg, rfl⟩
      obtain ⟨⟨c, i⟩, rfl⟩ := (finProdFinEquiv (m := r) (n := v)).surjective idx
      simp only [Fintype.mem_piFinset] at hf hg
      have heq : f c i = g c i := by
        refine hS₀ (f c) (hf c) (g c) (hg c) i fun j hj => ?_
        have h := hside (finProdFinEquiv (c, j)) ((mem_side_disjointCopy I r c i _).mpr ⟨j, hj, rfl⟩)
        simp only [Equiv.toEmbedding_apply, emb, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at h
        exact h
      simp only [Equiv.toEmbedding_apply, emb, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      exact heq
    have hcard : S.card = (storageMax I t) ^ r := by
      simp [S, Fintype.card_piFinset, hcard₀]
    rw [← hcard]
    exact hS.card_le

theorem asymptoticStorageRate_disjointCopy {v : ℕ} (I : IndexInstance v) (r : ℕ) :
    AsymptoticStorageRate (disjointCopy I r) = (r : ℝ) * AsymptoticStorageRate I := by
  by_cases hr : r = 0
  · subst hr
    simp only [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ ?_
    · refine asymptoticStorageRate_le (disjointCopy I 0) fun t _ => ?_
      simp [storageMax_disjointCopy]
    · have h := storageRate_le (disjointCopy I 0) Nat.one_pos
      simpa [storageMax_disjointCopy] using h
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hrate : ∀ t : ℕ, 0 < t →
        Real.logb 2 (storageMax (disjointCopy I r) t) / t =
          (r : ℝ) * (Real.logb 2 (storageMax I t) / t) := by
      intro t _
      rw [storageMax_disjointCopy, Nat.cast_pow, Real.logb_pow, mul_div_assoc]
    refine le_antisymm ?_ ?_
    · refine asymptoticStorageRate_le (disjointCopy I r) fun t ht => ?_
      rw [hrate t ht]
      exact mul_le_mul_of_nonneg_left (storageRate_le I ht) (le_of_lt hr_pos)
    · rw [← le_div_iff₀' hr_pos]
      refine asymptoticStorageRate_le I fun t ht => ?_
      rw [le_div_iff₀' hr_pos, ← hrate t ht]
      exact storageRate_le (disjointCopy I r) ht

/-- Primitive-recursive raw-table compiler for `disjointCopy`. -/
def rawDisjointCopy (raw : RawIndex) (r : ℕ) : RawIndex :=
  let v := raw.1
  let V := r * v
  (V, (List.range (V * V)).map fun idx =>
    let row := idx / V
    let col := idx % V
    decide (row / v = col / v) && raw.2.getD ((row % v) * v + col % v) false)

theorem rawDisjointCopy_toRaw {v : ℕ} (I : IndexInstance v) (r : ℕ) :
    rawDisjointCopy I.toRaw r = (disjointCopy I r).toRaw := by
  simp only [rawDisjointCopy, IndexInstance.toRaw]
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have h1' : idx < (r * v) * (r * v) := by simpa using h1
    have hV_pos : 0 < r * v := Nat.pos_of_ne_zero fun h => by rw [h] at h1'; simp at h1'
    have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h] at hV_pos; simp at hV_pos
    have hrow_lt : idx / (r * v) < r * v := (Nat.div_lt_iff_lt_mul hV_pos).mpr h1'
    have hcol_lt : idx % (r * v) < r * v := Nat.mod_lt _ hV_pos
    have hsym_eq :
        ((finProdFinEquiv (m := r * v) (n := r * v)).symm ⟨idx, h1'⟩) =
          (⟨idx / (r * v), hrow_lt⟩, ⟨idx % (r * v), hcol_lt⟩) := by
      simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    rw [hsym_eq]
    have hrow_q : idx / (r * v) / v < r := by
      rw [Nat.div_lt_iff_lt_mul hv_pos]
      exact hrow_lt
    have hcol_q : idx % (r * v) / v < r := by
      rw [Nat.div_lt_iff_lt_mul hv_pos]
      exact hcol_lt
    have hrow_sym :
        (finProdFinEquiv (m := r) (n := v)).symm ⟨idx / (r * v), hrow_lt⟩ =
          (⟨idx / (r * v) / v, hrow_q⟩, ⟨idx / (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
      simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    have hcol_sym :
        (finProdFinEquiv (m := r) (n := v)).symm ⟨idx % (r * v), hcol_lt⟩ =
          (⟨idx % (r * v) / v, hcol_q⟩, ⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
      simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    have hcol_eq :
        (⟨idx % (r * v), hcol_lt⟩ : Fin (r * v)) =
          finProdFinEquiv (⟨idx % (r * v) / v, hcol_q⟩, ⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
      have := congrArg (finProdFinEquiv (m := r) (n := v)) hcol_sym
      rwa [Equiv.apply_symm_apply] at this
    have hcell_lt : idx / (r * v) % v * v + idx % (r * v) % v < v * v := by
      have ha : idx / (r * v) % v < v := Nat.mod_lt _ hv_pos
      have hb : idx % (r * v) % v < v := Nat.mod_lt _ hv_pos
      calc idx / (r * v) % v * v + idx % (r * v) % v
          < idx / (r * v) % v * v + v := Nat.add_lt_add_left hb _
        _ = (idx / (r * v) % v + 1) * v := by ring
        _ ≤ v * v := Nat.mul_le_mul_right v ha
    have hget :
        (List.ofFn fun a : Fin (v * v) =>
          let ij := (finProdFinEquiv (m := v) (n := v)).symm a
          decide (ij.2 ∈ I.side ij.1)).getD (idx / (r * v) % v * v + idx % (r * v) % v) false =
          decide ((⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈
            I.side ⟨idx / (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hcell_lt),
        Option.getD_some, List.getElem_ofFn]
      have hpair :
          (finProdFinEquiv (m := v) (n := v)).symm
              ⟨idx / (r * v) % v * v + idx % (r * v) % v, hcell_lt⟩ =
            (⟨idx / (r * v) % v, Nat.mod_lt _ hv_pos⟩, ⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
        have hb : idx % (r * v) % v < v := Nat.mod_lt _ hv_pos
        simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
        apply Prod.ext
        · apply Fin.ext
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt hb, Nat.add_zero]
        · apply Fin.ext
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hpair]
    rw [hget]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hcol_eq]
    have hrow_eq :
        (⟨idx / (r * v), hrow_lt⟩ : Fin (r * v)) =
          finProdFinEquiv (⟨idx / (r * v) / v, hrow_q⟩, ⟨idx / (r * v) % v, Nat.mod_lt _ hv_pos⟩) := by
      have := congrArg (finProdFinEquiv (m := r) (n := v)) hrow_sym
      rwa [Equiv.apply_symm_apply] at this
    rw [hrow_eq, mem_side_disjointCopy]
    constructor
    · rintro ⟨hq, hmem⟩
      refine ⟨⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩, hmem, ?_⟩
      congr 1
      exact Prod.ext (Fin.ext hq.symm) rfl
    · rintro ⟨j, hj, hEq⟩
      have hp := Prod.mk.inj (finProdFinEquiv.injective hEq)
      have hq : idx / (r * v) / v = idx % (r * v) / v := congrArg Fin.val hp.1.symm
      have hj' : j = ⟨idx % (r * v) % v, Nat.mod_lt _ hv_pos⟩ := hp.2.symm
      exact ⟨hq, hj' ▸ hj⟩

end DisjointCopy

/-! ## Section 4: Loop and coloop reduction of finite matroids -/

namespace FiniteMatroid

variable {m : ℕ} (M : FiniteMatroid m)

/-- Element `e` is a loop when its singleton has rank `0`. -/
def IsLoop (e : Fin m) : Prop := M.rank {e} = 0

/-- Element `e` is a coloop when deleting it drops the global rank. -/
def IsColoop (e : Fin m) : Prop := M.rank (Finset.univ.erase e) < M.rank Finset.univ

noncomputable def loops : Finset (Fin m) := Finset.univ.filter M.IsLoop
noncomputable def coloops : Finset (Fin m) := Finset.univ.filter M.IsColoop
noncomputable def core : Finset (Fin m) :=
  Finset.univ.filter fun e => ¬ M.IsLoop e ∧ ¬ M.IsColoop e

@[simp] theorem mem_loops {e : Fin m} : e ∈ M.loops ↔ M.IsLoop e := by simp [loops]
@[simp] theorem mem_coloops {e : Fin m} : e ∈ M.coloops ↔ M.IsColoop e := by simp [coloops]
@[simp] theorem mem_core {e : Fin m} : e ∈ M.core ↔ ¬ M.IsLoop e ∧ ¬ M.IsColoop e := by simp [core]

theorem rank_insert_le_add_one (S : Finset (Fin m)) (e : Fin m) :
    M.rank (insert e S) ≤ M.rank S + 1 := by
  have hsub := M.rank_submod S {e}
  have hunion : S ∪ {e} = insert e S := by ext x; simp
  rw [hunion] at hsub
  have h1 : M.rank {e} ≤ 1 := by simpa using M.rank_le_card ({e} : Finset (Fin m))
  omega

theorem rank_insert_of_isLoop {e : Fin m} (he : M.IsLoop e) (S : Finset (Fin m)) :
    M.rank (insert e S) = M.rank S := by
  have hsub := M.rank_submod S {e}
  have hunion : S ∪ {e} = insert e S := by ext x; simp
  rw [hunion, show M.rank {e} = 0 from he] at hsub
  have hmono := M.rank_mono (Finset.subset_insert e S)
  omega

theorem rank_insert_of_isColoop {e : Fin m} (he : M.IsColoop e)
    {S : Finset (Fin m)} (hS : e ∉ S) :
    M.rank (insert e S) = M.rank S + 1 := by
  have hsub := M.rank_submod (insert e S) (Finset.univ.erase e)
  have hunion : insert e S ∪ Finset.univ.erase e = Finset.univ := by
    ext x
    by_cases hx : x = e <;> simp [hx]
  have hinter : insert e S ∩ Finset.univ.erase e = S := by
    ext x
    by_cases hx : x = e
    · subst hx; simp [hS]
    · simp [hx]
  rw [hunion, hinter] at hsub
  have hle := M.rank_insert_le_add_one S e
  unfold IsColoop at he
  omega

theorem not_isColoop_of_isLoop {e : Fin m} (he : M.IsLoop e) : ¬ M.IsColoop e := by
  intro hc
  have h1 := M.rank_insert_of_isLoop he (Finset.univ.erase e)
  rw [Finset.insert_erase (Finset.mem_univ e)] at h1
  unfold IsColoop at hc
  omega

theorem not_mem_circuit_of_isColoop {e : Fin m} (he : M.IsColoop e)
    {C : Finset (Fin m)} (hC : M.IsCircuit C) : e ∉ C := by
  intro hmem
  have hind : M.Indep (C.erase e) := hC.erase_indep hmem
  have hrank := M.rank_insert_of_isColoop he (Finset.notMem_erase e C)
  rw [Finset.insert_erase hmem] at hrank
  have hcard := Finset.card_erase_add_one hmem
  apply hC.1
  unfold Indep at hind ⊢
  omega

theorem not_mem_circuit_of_isLoop_of_two_le {e : Fin m} (he : M.IsLoop e)
    {C : Finset (Fin m)} (hC : M.IsCircuit C) (h2 : 2 ≤ C.card) : e ∉ C := by
  intro hmem
  have hss : ({e} : Finset (Fin m)) ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hmem, ?_⟩
    intro hEq
    rw [← hEq] at h2
    simp at h2
  have hind : M.Indep {e} := hC.2 {e} hss
  unfold Indep at hind
  unfold IsLoop at he
  simp [he] at hind

theorem rank_eq_rank_inter_core_add_coloops (S : Finset (Fin m)) :
    M.rank S = M.rank (S ∩ M.core) + (S ∩ M.coloops).card := by
  have hdropLoops : ∀ L : Finset (Fin m), (∀ e ∈ L, M.IsLoop e) →
      ∀ T : Finset (Fin m), M.rank (T ∪ L) = M.rank T := by
    intro L hL
    induction L using Finset.induction_on with
    | empty => intro T; simp
    | @insert a L ha ih =>
      intro T
      rw [Finset.union_insert, M.rank_insert_of_isLoop (hL a (Finset.mem_insert_self a L))]
      exact ih (fun e he => hL e (Finset.mem_insert_of_mem he)) T
  have haddColoops : ∀ K : Finset (Fin m), (∀ e ∈ K, M.IsColoop e) →
      ∀ T : Finset (Fin m), Disjoint T K → M.rank (T ∪ K) = M.rank T + K.card := by
    intro K hK
    induction K using Finset.induction_on with
    | empty => intro T _; simp
    | @insert a K ha ih =>
      intro T hdisj
      have haT : a ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a K)
      have haTK : a ∉ T ∪ K := by simp [haT, ha]
      have hdisj' : Disjoint T K :=
        Finset.disjoint_of_subset_right (Finset.subset_insert a K) hdisj
      rw [Finset.union_insert, M.rank_insert_of_isColoop (hK a (Finset.mem_insert_self a K)) haTK,
        ih (fun e he => hK e (Finset.mem_insert_of_mem he)) T hdisj',
        Finset.card_insert_of_notMem ha]
      omega
  have hpart : S = ((S ∩ M.core) ∪ (S ∩ M.coloops)) ∪ (S ∩ M.loops) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, mem_core, mem_coloops, mem_loops]
    by_cases h1 : M.IsLoop e
    · tauto
    · by_cases h2 : M.IsColoop e <;> tauto
  have hdisj : Disjoint (S ∩ M.core) (S ∩ M.coloops) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_inter, mem_core, mem_coloops] at he1 he2
    exact he1.2.2 he2.2
  conv_lhs => rw [hpart]
  rw [hdropLoops (S ∩ M.loops) (fun e he => (M.mem_loops).mp (Finset.mem_inter.mp he).2),
    haddColoops (S ∩ M.coloops) (fun e he => (M.mem_coloops).mp (Finset.mem_inter.mp he).2)
      (S ∩ M.core) hdisj]

/-- Monotone isomorphism between `Fin M.core.card` and `↥M.core`. -/
noncomputable def coreIso : Fin M.core.card ≃o ↥M.core :=
  M.core.orderIsoOfFin rfl

/-- Strictly monotone embedding of `Fin M.core.card` into `Fin m` with range `M.core`. -/
noncomputable def coreEmb : Fin M.core.card ↪o Fin m :=
  M.core.orderEmbOfFin rfl

theorem coreEmb_eq_val (i : Fin M.core.card) : M.coreEmb i = (M.coreIso i).val := rfl

theorem coreEmb_mem (i : Fin M.core.card) : M.coreEmb i ∈ M.core :=
  Finset.orderEmbOfFin_mem M.core rfl i

/-- Restriction of `M` to its loop-free, coloop-free core. -/
noncomputable def restrictCore : FiniteMatroid M.core.card where
  rank S := M.rank (S.map M.coreEmb.toEmbedding)
  rank_le_card S := by
    simpa [Finset.card_map] using M.rank_le_card (S.map M.coreEmb.toEmbedding)
  rank_mono h := M.rank_mono (Finset.map_subset_map.mpr h)
  rank_submod S T := by
    simpa [Finset.map_union, Finset.map_inter] using
      M.rank_submod (S.map M.coreEmb.toEmbedding) (T.map M.coreEmb.toEmbedding)

theorem restrictCore_indep_iff (S : Finset (Fin M.core.card)) :
    M.restrictCore.Indep S ↔ M.Indep (S.map M.coreEmb.toEmbedding) := by
  simp [Indep, restrictCore]

theorem restrictCore_isCircuit_iff (C : Finset (Fin M.core.card)) :
    M.restrictCore.IsCircuit C ↔ M.IsCircuit (C.map M.coreEmb.toEmbedding) := by
  constructor
  · rintro ⟨hdep, hmin⟩
    refine ⟨by rwa [← M.restrictCore_indep_iff], fun S hS => ?_⟩
    let S' : Finset (Fin M.core.card) := Finset.univ.filter fun i => M.coreEmb i ∈ S
    have hmap : S'.map M.coreEmb.toEmbedding = S := by
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, S']
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro he
        have heC := hS.1 he
        rcases Finset.mem_map.mp heC with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
    have hss : S' ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro i hi
        have h1 : M.coreEmb i ∈ C.map M.coreEmb.toEmbedding := hS.1 (by simpa [S'] using hi)
        rcases Finset.mem_map.mp h1 with ⟨j, hj, hEq⟩
        exact (M.coreEmb.injective hEq) ▸ hj
      · intro hEq
        have := congrArg (fun X => X.map M.coreEmb.toEmbedding) hEq
        rw [hmap] at this
        exact hS.2 (by rw [this])
    rw [← hmap, ← M.restrictCore_indep_iff]
    exact hmin S' hss
  · rintro ⟨hdep, hmin⟩
    refine ⟨by rwa [M.restrictCore_indep_iff], fun S hS => ?_⟩
    rw [M.restrictCore_indep_iff]
    refine hmin (S.map M.coreEmb.toEmbedding) ?_
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_map.mpr hS.1, ?_⟩
    intro hEq
    apply hS.2
    intro i hi
    have hmem : M.coreEmb i ∈ S.map M.coreEmb.toEmbedding := by
      rw [hEq]; exact Finset.mem_map_of_mem _ hi
    simpa [Finset.mem_map] using hmem

theorem reduced_restrictCore (hne : M.core.Nonempty) : M.restrictCore.Reduced where
  pos := Finset.card_pos.mpr hne
  incident i := by
    let e := M.coreEmb i
    have heCore : e ∈ M.core := M.coreEmb_mem i
    obtain ⟨hNotLoop, hNotColoop⟩ := (M.mem_core).mp heCore
    have hrankEq : M.rank (Finset.univ.erase e) = M.rank Finset.univ := by
      have hle := M.rank_mono (Finset.erase_subset e Finset.univ)
      unfold IsColoop at hNotColoop
      omega
    obtain ⟨I, hIsub, hIind, hIcard⟩ := M.exists_basis_subset (Finset.univ.erase e)
    have heNotI : e ∉ I := fun h => (Finset.notMem_erase e Finset.univ) (hIsub h)
    have hdep : ¬ M.Indep (insert e I) := by
      intro hind
      have h1 := M.rank_mono (Finset.subset_univ (insert e I))
      unfold Indep at hind
      rw [Finset.card_insert_of_notMem heNotI, hIcard, hrankEq] at hind
      omega
    obtain ⟨C, hCmem, heC, _⟩ := M.exists_circuit_insert hIind hdep
    have hC := (M.mem_circuits).mp hCmem
    have h2 : 2 ≤ C.card := by
      have hpos : 0 < C.card := Finset.card_pos.mpr ⟨e, heC⟩
      by_contra hlt
      have h1 : C.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hx : x = e := by simpa [eq_comm] using heC
      subst hx
      apply hNotLoop
      unfold IsLoop
      have hle := M.rank_le_card ({e} : Finset (Fin m))
      have hne1 : M.rank {e} ≠ 1 := by simpa [Indep] using hC.1
      simp at hle
      omega
    have hCsub : C ⊆ M.core := by
      intro x hx
      rw [mem_core]
      refine ⟨?_, ?_⟩
      · intro hl; exact M.not_mem_circuit_of_isLoop_of_two_le hl hC h2 hx
      · intro hc; exact M.not_mem_circuit_of_isColoop hc hC hx
    let C' : Finset (Fin M.core.card) := Finset.univ.filter fun j => M.coreEmb j ∈ C
    have hmap : C'.map M.coreEmb.toEmbedding = C := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, C']
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        refine ⟨M.coreIso.symm ⟨x, hCsub hx⟩, ?_, ?_⟩
        · simpa [coreEmb_eq_val] using hx
        · simp [coreEmb_eq_val]
    refine ⟨C', (M.restrictCore.mem_circuits).mpr ?_, ?_⟩
    · rw [M.restrictCore_isCircuit_iff, hmap]
      exact hC
    · simp [C', e, heC]
  size C' hC' := by
    have hC := (M.restrictCore_isCircuit_iff C').mp ((M.restrictCore.mem_circuits).mp hC')
    have hne : C'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      apply hC.1
      simp [Indep]
    by_contra hlt
    have h1 : C'.card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hNotLoop := ((M.mem_core).mp (M.coreEmb_mem i)).1
    have hle := M.rank_le_card ({M.coreEmb i} : Finset (Fin m))
    have hne1 : M.rank {M.coreEmb i} ≠ 1 := by
      simpa [Indep] using hC.1
    simp at hle
    exact hNotLoop (by unfold IsLoop; omega)

/-! ### Exact preservation of `entropyDistance` under loop/coloop removal -/

private theorem entropyProfile_restrict {Ω A : Type} [Fintype Ω] (p : Ω → ℝ)
    (X : Ω → Fin m → A) (S : Finset (Fin M.core.card)) :
    entropyProfile p (fun ω i => X ω (M.coreEmb i)) S =
      entropyProfile p X (S.map M.coreEmb.toEmbedding) := by
  unfold entropyProfile
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext η
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    RelEmbedding.coe_toEmbedding]
  constructor
  · intro h e he
    rcases he with ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h (M.coreEmb i) ⟨i, hi, rfl⟩

private theorem card_filter_agree_bits {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (b : α → Fin 2) :
    (Finset.univ.filter fun c : α → Fin 2 => ∀ j ∈ T, c j = b j).card =
      2 ^ (Fintype.card α - T.card) := by
  let F := Finset.univ.filter fun c : α → Fin 2 => ∀ j ∈ T, c j = b j
  have hbij : F.card = (Finset.univ : Finset (↥Tᶜ → Fin 2)).card := by
    refine Finset.card_bij (fun c _ j => c j.val) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ h
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext j
      by_cases hj : j ∈ T
      · rw [h1 j hj, h2 j hj]
      · exact congrFun h ⟨j, Finset.mem_compl.mpr hj⟩
    · intro g _
      refine ⟨fun j => if hj : j ∈ T then b j else g ⟨j, Finset.mem_compl.mpr hj⟩, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj; simp [hj]
      · funext ⟨j, hj⟩
        have hnot : j ∉ T := Finset.mem_compl.mp hj
        simp [hnot]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_compl]

private theorem entropyProfile_extend {Ω A : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) (Y : Ω → Fin M.core.card → A) :
    ∃ (Ω' A' : Type) (_ : Fintype Ω') (p' : Ω' → ℝ) (X' : Ω' → Fin m → A'),
      (∀ x, 0 ≤ p' x) ∧ ∑ x, p' x = 1 ∧
      ∀ S : Finset (Fin m),
        entropyProfile p' X' S =
          entropyProfile p Y (Finset.univ.filter fun i => M.coreEmb i ∈ S) +
            ((S ∩ M.coloops).card : ℝ) := by
  let K := M.coloops
  let Ω' := Ω × (↥K → Fin 2)
  let A' := Option (A ⊕ Fin 2)
  let p' : Ω' → ℝ := fun x => p x.1 / (2 : ℝ) ^ K.card
  let X' : Ω' → Fin m → A' := fun x e =>
    if hR : e ∈ M.core then some (.inl (Y x.1 (M.coreIso.symm ⟨e, hR⟩)))
    else if hK : e ∈ K then some (.inr (x.2 ⟨e, hK⟩))
    else none
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K.card := by positivity
  refine ⟨Ω', A', inferInstance, p', X', ?_, ?_, ?_⟩
  · intro x; exact div_nonneg (hp x.1) (le_of_lt h2pos)
  · simp only [Ω', p', Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul]
    have hmul : ∀ ω : Ω, (2 : ℝ) ^ K.card * (p ω / (2 : ℝ) ^ K.card) = p ω := fun ω => by
      field_simp [ne_of_gt h2pos]
    simp_rw [Nat.cast_pow, Nat.cast_ofNat, hmul]
    exact hsum
  · intro S
    let S_R : Finset (Fin M.core.card) := Finset.univ.filter fun i => M.coreEmb i ∈ S
    let S_K : Finset ↥K := Finset.univ.filter fun j => j.val ∈ S
    have hSK_card : S_K.card = (S ∩ K).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2, j.property⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_inter.mp he with ⟨heS, heK⟩
        exact ⟨⟨e, heK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩, rfl⟩
    have hSK_le : S_K.card ≤ K.card := by
      rw [hSK_card]
      exact Finset.card_le_card Finset.inter_subset_right
    have hagree : ∀ (x y : Ω'),
        (∀ e ∈ S, X' y e = X' x e) ↔
          (∀ i ∈ S_R, Y y.1 i = Y x.1 i) ∧ (∀ j ∈ S_K, y.2 j = x.2 j) := by
      intro x y
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · have heS : M.coreEmb i ∈ S := (Finset.mem_filter.mp hi).2
          have heR : M.coreEmb i ∈ M.core := M.coreEmb_mem i
          have hEq := h (M.coreEmb i) heS
          have hiso : M.coreIso.symm ⟨M.coreEmb i, heR⟩ = i := by
            apply M.coreIso.injective
            apply Subtype.ext
            simp [coreEmb_eq_val]
          dsimp only [X'] at hEq
          simp only [heR, ↓reduceDIte, hiso] at hEq
          exact Sum.inl.inj (Option.some.inj hEq)
        · have hjS : j.val ∈ S := (Finset.mem_filter.mp hj).2
          have hjNotR : j.val ∉ M.core := fun hR => ((M.mem_core).mp hR).2 ((M.mem_coloops).mp j.property)
          have hEq := h j.val hjS
          dsimp only [X'] at hEq
          simp only [hjNotR, j.property, ↓reduceDIte] at hEq
          exact Sum.inr.inj (Option.some.inj hEq)
      · rintro ⟨hR, hK⟩ e heS
        by_cases heR : e ∈ M.core
        · have hi : M.coreIso.symm ⟨e, heR⟩ ∈ S_R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [coreEmb_eq_val]; simpa using heS⟩
          dsimp only [X']
          simp only [heR, ↓reduceDIte, hR _ hi]
        · by_cases heK : e ∈ K
          · have hj : (⟨e, heK⟩ : ↥K) ∈ S_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
            dsimp only [X']
            simp only [heR, heK, ↓reduceDIte, hK _ hj]
          · dsimp only [X']
            simp only [heR, heK, ↓reduceDIte]
    let F_R : Ω → Finset Ω := fun ω => Finset.univ.filter fun η => ∀ i ∈ S_R, Y η i = Y ω i
    let F_K : (↥K → Fin 2) → Finset (↥K → Fin 2) :=
      fun b => Finset.univ.filter fun c => ∀ j ∈ S_K, c j = b j
    have hinner : ∀ (ω : Ω) (b : ↥K → Fin 2),
        (∑ y ∈ Finset.univ.filter (fun y : Ω' => ∀ e ∈ S, X' y e = X' (ω, b) e), p' y) =
          (∑ η ∈ F_R ω, p η) * ((2 : ℝ) ^ S_K.card)⁻¹ := by
      intro ω b
      have hflt :
          Finset.univ.filter (fun y : Ω' => ∀ e ∈ S, X' y e = X' (ω, b) e) = F_R ω ×ˢ F_K b := by
        ext ⟨η, c⟩
        rw [Finset.mem_product]
        simp only [F_R, F_K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hagree (ω, b) (η, c)
      rw [hflt, Finset.sum_product]
      simp only [p', Finset.sum_const, nsmul_eq_mul, F_K, card_filter_agree_bits, Fintype.card_coe]
      have hpow :
          ((2 ^ (K.card - S_K.card) : ℕ) : ℝ) / (2 : ℝ) ^ K.card = ((2 : ℝ) ^ S_K.card)⁻¹ := by
        have hadd : K.card - S_K.card + S_K.card = K.card := Nat.sub_add_cancel hSK_le
        have hmul : (2 : ℝ) ^ (K.card - S_K.card) * (2 : ℝ) ^ S_K.card = (2 : ℝ) ^ K.card := by
          rw [← pow_add, hadd]
        push_cast
        rw [div_eq_iff (ne_of_gt h2pos), ← hmul]
        have h2s : (2 : ℝ) ^ S_K.card ≠ 0 := by positivity
        field_simp [h2s]
      calc ∑ η ∈ F_R ω, (2 ^ (K.card - S_K.card) : ℕ) * (p η / (2 : ℝ) ^ K.card)
          = ∑ η ∈ F_R ω, p η * (((2 ^ (K.card - S_K.card) : ℕ) : ℝ) / (2 : ℝ) ^ K.card) := by
            refine Finset.sum_congr rfl fun η _ => by ring
        _ = (∑ η ∈ F_R ω, p η) * ((2 : ℝ) ^ S_K.card)⁻¹ := by
            rw [← Finset.sum_mul, hpow]
    unfold entropyProfile
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (ω : Ω) (b : ↥K → Fin 2),
        p' (ω, b) * Real.logb 2
            (∑ y ∈ Finset.univ.filter (fun y : Ω' => ∀ e ∈ S, X' y e = X' (ω, b) e), p' y) =
          (p ω * Real.logb 2 (∑ η ∈ F_R ω, p η) - p ω * (S_K.card : ℝ)) / (2 : ℝ) ^ K.card := by
      intro ω b
      rw [hinner ω b]
      by_cases hp0 : p ω = 0
      · simp [p', hp0]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hp0)
        have hω_mem : ω ∈ F_R ω := by simp [F_R]
        have hq_pos : 0 < ∑ η ∈ F_R ω, p η :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun η _ => hp η) hω_mem)
        have h2s_pos : (0 : ℝ) < ((2 : ℝ) ^ S_K.card)⁻¹ := by positivity
        rw [Real.logb_mul (ne_of_gt hq_pos) (ne_of_gt h2s_pos),
          Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        simp only [p']
        ring
    trans -(∑ ω : Ω, ∑ _b : ↥K → Fin 2,
        (p ω * Real.logb 2 (∑ η ∈ F_R ω, p η) - p ω * (S_K.card : ℝ)) / (2 : ℝ) ^ K.card)
    · congr 1
      refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hterm ω b]
      congr 2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext η
      simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hcancel : ∀ ω : Ω,
          (2 : ℝ) ^ K.card *
              ((p ω * Real.logb 2 (∑ η ∈ F_R ω, p η) - p ω * (S_K.card : ℝ)) / (2 : ℝ) ^ K.card) =
            p ω * Real.logb 2 (∑ η ∈ F_R ω, p η) - p ω * (S_K.card : ℝ) := fun ω => by
        field_simp [ne_of_gt h2pos]
      rw [Finset.sum_congr rfl fun ω _ => hcancel ω, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsum, one_mul, hSK_card]
      have hFR_eq :
          (∑ ω : Ω, p ω * Real.logb 2 (∑ η ∈ F_R ω, p η)) =
            ∑ ω : Ω, p ω * Real.logb 2
              (∑ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S_R, Y η i = Y ω i), p η) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 2
      rw [hFR_eq]
      ring

theorem entropyDistance_eq_restrictCore :
    M.entropyDistance = M.restrictCore.entropyDistance := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun ξ hξ => ?_
    obtain ⟨f, ⟨Ω, A, inst, p, Y, hp, hsum, rfl⟩, hdist⟩ := M.restrictCore.exists_entropicProfile hξ
    obtain ⟨Ω', A', inst', p', X', hp', hsum', hprof⟩ := M.entropyProfile_extend p hp hsum Y
    have hmem : entropyProfile p' X' ∈ entropyCone m :=
      subset_closure ⟨Ω', A', inst', p', X', hp', hsum', rfl⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_pi_le_iff (le_of_lt (lt_of_le_of_lt M.restrictCore.entropyDistance_nonneg hξ))]
    intro S
    rw [Real.dist_eq, hprof S]
    let S_R : Finset (Fin M.core.card) := Finset.univ.filter fun i => M.coreEmb i ∈ S
    have hmap : S_R.map M.coreEmb.toEmbedding = S ∩ M.core := by
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, Finset.mem_inter, S_R]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, M.coreEmb_mem i⟩
      · rintro ⟨heS, heR⟩
        refine ⟨M.coreIso.symm ⟨e, heR⟩, ?_, ?_⟩
        · simpa [coreEmb_eq_val] using heS
        · simp [coreEmb_eq_val]
    have hrank : M.rankProfile S = M.restrictCore.rankProfile S_R + ((S ∩ M.coloops).card : ℝ) := by
      simp only [rankProfile, restrictCore, hmap]
      exact_mod_cast M.rank_eq_rank_inter_core_add_coloops S
    have hsub : M.rankProfile S - (entropyProfile p Y S_R + ((S ∩ M.coloops).card : ℝ)) =
        M.restrictCore.rankProfile S_R - entropyProfile p Y S_R := by
      rw [hrank]; ring
    rw [hsub]
    exact le_of_lt (hdist S_R)
  · refine le_of_forall_gt_imp_ge_of_dense fun ξ hξ => ?_
    obtain ⟨f, ⟨Ω, A, inst, p, X, hp, hsum, rfl⟩, hdist⟩ := M.exists_entropicProfile hξ
    let X' : Ω → Fin M.core.card → A := fun ω i => X ω (M.coreEmb i)
    have hmem : entropyProfile p X' ∈ entropyCone M.core.card :=
      subset_closure ⟨Ω, A, inst, p, X', hp, hsum, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_pi_le_iff (le_of_lt (lt_of_le_of_lt M.entropyDistance_nonneg hξ))]
    intro S
    rw [Real.dist_eq, M.entropyProfile_restrict p X S]
    exact le_of_lt (hdist (S.map M.coreEmb.toEmbedding))

theorem entropyDistance_zero (M₀ : FiniteMatroid 0) : M₀.entropyDistance = 0 := by
  have hmem : M₀.rankProfile ∈ entropicProfiles 0 := by
    refine ⟨Unit, Unit, inferInstance, fun _ => 1, fun _ i => Fin.elim0 i,
      fun _ => zero_le_one, by simp, ?_⟩
    funext S
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [rankProfile, entropyProfile]
  exact (almostEntropic_iff M₀).mpr (subset_closure hmem)

theorem almostEntropic_iff_restrictCore :
    AlmostEntropic M ↔ AlmostEntropic M.restrictCore := by
  simp only [AlmostEntropic, M.entropyDistance_eq_restrictCore]

theorem almostEntropic_of_core_empty (h : M.core = ∅) : AlmostEntropic M := by
  rw [M.almostEntropic_iff_restrictCore]
  have hc : M.core.card = 0 := by simp [h]
  unfold AlmostEntropic
  have hmem : M.restrictCore.rankProfile ∈ entropicProfiles M.core.card := by
    refine ⟨Unit, Unit, inferInstance, fun _ => 1,
      fun _ i => absurd (hc ▸ i.isLt : i.val < 0) (Nat.not_lt_zero _),
      fun _ => zero_le_one, by simp, ?_⟩
    funext S
    have hS : S = ∅ := by
      ext i
      have hi : i.val < 0 := hc ▸ i.isLt
      exact absurd hi (Nat.not_lt_zero _)
    subst hS
    simp [rankProfile, entropyProfile]
  exact (almostEntropic_iff M.restrictCore).mpr (subset_closure hmem)

end FiniteMatroid

/-! ## Section 5: Explicit primitive-recursive compilation `RawMatroid → RawIndex × ℕ` -/

section RawCompilation

/-- Primitive-recursive `2 ^ n`. -/
def pow2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow2, ih, pow_succ, mul_comm]

theorem primrec_pow2 : Primrec pow2 := by
  have hstep : Primrec₂ (fun (_ : ℕ) (ih : ℕ × ℕ) => 2 * ih.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    exact congrArg (2 * ·) ih

/-- Bit test `(a / 2^i) % 2 = 1`, matching `Nat.testBit`. -/
def testBitBool (a i : ℕ) : Bool :=
  decide ((a / pow2 i) % 2 = 1)

theorem testBitBool_eq (a i : ℕ) : testBitBool a i = a.testBit i := by
  unfold testBitBool
  rw [pow2_eq, Nat.testBit_eq_decide_div_mod_eq]

private theorem primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : p a <;> simp [h]

theorem primrec₂_testBitBool : Primrec₂ testBitBool :=
  primrec_decide (Primrec.eq.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd))
      (Primrec.const 2))
    (Primrec.const 1))

/-- Filter a list using `List.foldl` (primitive recursive). -/
def listFilter {α : Type*} (p : α → Bool) (l : List α) : List α :=
  l.foldl (fun acc x => if p x then acc ++ [x] else acc) []

private theorem listFilter_aux {α : Type*} (p : α → Bool) (l init : List α) :
    l.foldl (fun acc x => if p x then acc ++ [x] else acc) init = init ++ l.filter p := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases h : p a
    · simp [ih]
    · simp [ih, List.append_assoc]

theorem listFilter_eq {α : Type*} (p : α → Bool) (l : List α) :
    listFilter p l = l.filter p := by
  unfold listFilter
  simpa using listFilter_aux p l []

private theorem primrec_listFilter {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec (fun a => listFilter (fp a) (fl a)) := by
  have hstep : Primrec₂ (fun (a : α) (accx : List β × β) =>
      if fp a accx.2 then accx.1 ++ [accx.2] else accx.1) := by
    have hpred : PrimrecPred (fun t : α × List β × β => fp t.1 t.2.2 = true) :=
      Primrec.eq.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
    have hsingle : Primrec (fun t : α × List β × β => [t.2.2]) :=
      Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])
    have happ : Primrec (fun t : α × List β × β => t.2.1 ++ [t.2.2]) :=
      Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) hsingle
    exact (Primrec.ite hpred happ (Primrec.fst.comp Primrec.snd)).of_eq fun t => by
      cases h : fp t.1 t.2.2 <;> simp [h]
  exact Primrec.list_foldl hl (Primrec.const []) hstep

/-- Flat-map via `List.foldl` (primitive recursive). -/
def listFlatMap {α β : Type*} (f : α → List β) (l : List α) : List β :=
  l.foldl (fun acc x => acc ++ f x) []

private theorem listFlatMap_aux {α β : Type*} (f : α → List β) (l : List α) (init : List β) :
    l.foldl (fun acc x => acc ++ f x) init = init ++ l.flatMap f := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem listFlatMap_eq {α β : Type*} (f : α → List β) (l : List α) :
    listFlatMap f l = l.flatMap f := by
  unfold listFlatMap
  simpa using listFlatMap_aux f l []

private theorem primrec_listFlatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {ff : α → β → List γ}
    (hl : Primrec fl) (hf : Primrec₂ ff) :
    Primrec (fun a => listFlatMap (ff a) (fl a)) := by
  have hstep : Primrec₂ (fun (a : α) (accx : List γ × β) => accx.1 ++ ff a accx.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl hl (Primrec.const []) hstep

/-- Subset of `Fin m` encoded by binary mask `a`. -/
def maskToFinset (m a : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a.testBit i.val

/-- Binary mask encoding a subset `S : Finset (Fin m)`. -/
def finsetToMask {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

theorem finsetToMask_lt {m : ℕ} (S : Finset (Fin m)) : finsetToMask S < 2 ^ m := by
  calc finsetToMask S
      ≤ ∑ i : Fin m, 2 ^ i.val :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ i ∈ Finset.range m, 2 ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
    _ < 2 ^ m := by
        have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, pow_succ, mul_two]
            exact Nat.add_lt_add_right ih _
        exact hsum m

private theorem testBit_two_pow_add_of_false {n x : ℕ} (hx : x.testBit n = false) (k : ℕ) :
    (2 ^ n + x).testBit k = ((2 ^ n).testBit k || x.testBit k) := by
  rw [Nat.testBit_two_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [decide_eq_false (ne_of_gt hlt), Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (2 ^ n + x) / 2 ^ k = 2 ^ (n - k) + x / 2 ^ k := by
      rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos k)]
    have heven : 2 ^ (n - k) % 2 = 0 := by
      have h1 : n - k = (n - k - 1) + 1 := by omega
      rw [h1, pow_succ]
      omega
    rw [hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · simp only [decide_true, Bool.true_or, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ k + x) / 2 ^ k = 1 + x / 2 ^ k := by
      simpa using Nat.mul_add_div (Nat.two_pow_pos k) 1 x
    have hx0 : (x / 2 ^ k) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx
      omega
    rw [hdiv, Nat.add_mod, hx0]
    decide
  · rw [decide_eq_false (ne_of_lt hgt), Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ (k - n) * 2 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
    have heven : 2 ^ (k - n) % 2 = 0 := by
      have h1 : k - n = (k - n - 1) + 1 := by omega
      rw [h1, pow_succ]
      omega
    let q := x / 2 ^ k
    let r := x % 2 ^ k
    have hxr : x = q * 2 ^ k + r := by
      dsimp only [q, r]; exact (Nat.div_add_mod' x (2 ^ k)).symm
    have hr_lt : r < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
    have hq_div : x / 2 ^ n = q * 2 ^ (k - n) + r / 2 ^ n := by
      have hrewrite : x = 2 ^ n * (q * 2 ^ (k - n)) + r := by
        rw [hxr, hsplit]; ring
      rw [hrewrite, Nat.mul_add_div (Nat.two_pow_pos n)]
    have hx0 : (x / 2 ^ n) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx
      omega
    have hr_even : (r / 2 ^ n) % 2 = 0 := by
      rw [hq_div, Nat.add_mod, Nat.mul_mod, heven, mul_zero, Nat.zero_mod, Nat.zero_add,
        Nat.mod_mod] at hx0
      exact hx0
    have hr_div_lt : r / 2 ^ n < 2 ^ (k - n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← hsplit]
      exact hr_lt
    have hr_div_le : r / 2 ^ n + 2 ≤ 2 ^ (k - n) := by omega
    have h2nr_lt : 2 ^ n + r < 2 ^ k := by
      have hr_mod : r % 2 ^ n < 2 ^ n := Nat.mod_lt r (Nat.two_pow_pos n)
      have hr_eq : r = r / 2 ^ n * 2 ^ n + r % 2 ^ n := (Nat.div_add_mod' r (2 ^ n)).symm
      calc 2 ^ n + r
          = (r / 2 ^ n + 1) * 2 ^ n + r % 2 ^ n := by
            conv_lhs => rw [hr_eq]
            ring
        _ < (r / 2 ^ n + 1) * 2 ^ n + 2 ^ n := Nat.add_lt_add_left hr_mod _
        _ = (r / 2 ^ n + 2) * 2 ^ n := by ring
        _ ≤ 2 ^ (k - n) * 2 ^ n := Nat.mul_le_mul_right _ hr_div_le
        _ = 2 ^ k := hsplit.symm
    have hdiv : (2 ^ n + x) / 2 ^ k = q := by
      have hsum : 2 ^ n + x = 2 ^ k * q + (2 ^ n + r) := by
        rw [hxr]; ring
      rw [hsum, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt h2nr_lt, Nat.add_zero]
    rw [hdiv]

theorem testBit_finsetToMask {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    (finsetToMask S).testBit i.val = decide (i ∈ S) := by
  have haux : ∀ (T : Finset (Fin m)) (k : ℕ),
      (∑ j ∈ T, 2 ^ j.val).testBit k = decide (∃ j ∈ T, j.val = k) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro k; simp
    | @insert a T ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      have hfalse : (∑ j ∈ T, 2 ^ j.val).testBit a.val = false := by
        rw [ih a.val, decide_eq_false_iff_not]
        rintro ⟨j, hj, hEq⟩
        exact ha (Fin.ext hEq ▸ hj)
      rw [testBit_two_pow_add_of_false hfalse k, Nat.testBit_two_pow, ih k]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨j, Or.inr hj, rfl⟩
      · rintro ⟨j, rfl | hj, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hj, rfl⟩
  unfold finsetToMask
  rw [haux S i.val]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hEq⟩; exact (Fin.ext hEq) ▸ hj
  · intro hi; exact ⟨i, hi, rfl⟩

theorem maskToFinset_finsetToMask {m : ℕ} (S : Finset (Fin m)) :
    maskToFinset m (finsetToMask S) = S := by
  ext i
  simp [maskToFinset, testBit_finsetToMask]

theorem finsetToMask_maskToFinset {m a : ℕ} (ha : a < 2 ^ m) :
    finsetToMask (maskToFinset m a) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · let i : Fin m := ⟨k, hk⟩
    have := testBit_finsetToMask (maskToFinset m a) i
    simpa [i, maskToFinset] using this
  · have h1 : (finsetToMask (maskToFinset m a)).testBit k = false :=
      Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

theorem toRaw_getD {m : ℕ} (M : FiniteMatroid m) {a : ℕ} (ha : a < 2 ^ m) :
    M.toRaw.2.getD a 0 = M.rank (maskToFinset m a) := by
  have hlen : a < M.toRaw.2.length := by simpa [FiniteMatroid.toRaw] using ha
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp [FiniteMatroid.toRaw, maskToFinset]

theorem maskToFinset_two_pow {m : ℕ} (e : Fin m) :
    maskToFinset m (2 ^ e.val) = {e} := by
  ext i
  simp [maskToFinset, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

theorem maskToFinset_full (m : ℕ) : maskToFinset m (2 ^ m - 1) = Finset.univ := by
  ext i
  simp [maskToFinset, Nat.testBit_two_pow_sub_one]

theorem maskToFinset_sub_two_pow {m a : ℕ} (ha : a < 2 ^ m) {e : Fin m}
    (he : a.testBit e.val = true) :
    maskToFinset m (a - 2 ^ e.val) = (maskToFinset m a).erase e := by
  have he_mem : e ∈ maskToFinset m a := by simp [maskToFinset, he]
  have hsum : finsetToMask ((maskToFinset m a).erase e) + 2 ^ e.val = a := by
    have h1 : finsetToMask (maskToFinset m a) =
        finsetToMask ((maskToFinset m a).erase e) + 2 ^ e.val := by
      unfold finsetToMask
      rw [← Finset.sum_erase_add _ _ he_mem]
    rw [finsetToMask_maskToFinset ha] at h1
    exact h1.symm
  have hsub : a - 2 ^ e.val = finsetToMask ((maskToFinset m a).erase e) := by omega
  rw [hsub, maskToFinset_finsetToMask]

/-- List of core indices `e < m` in increasing order, computed directly from `RawMatroid`. -/
def rawCoreList (m : ℕ) (ranks : List ℕ) : List ℕ :=
  listFilter
    (fun e =>
      decide (ranks.getD (pow2 e) 0 ≠ 0) &&
      decide (ranks.getD (pow2 m - 1 - pow2 e) 0 = ranks.getD (pow2 m - 1) 0))
    (List.range m)

private theorem list_eq_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b bs =>
      have ha_lt : ∀ x ∈ as, a < x := (List.pairwise_cons.mp h₁).1
      have hb_lt : ∀ x ∈ bs, b < x := (List.pairwise_cons.mp h₂).1
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb1 : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha2 with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb_as
          · rfl
          · exact absurd (lt_trans (hb_lt a ha_bs) (ha_lt b hb_as)) (lt_irrefl _)
      have hba : b = a := hab.symm
      subst b
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x => ?_
      constructor
      · intro hx
        have hx2 : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx2 with rfl | hx_bs
        · exact absurd (ha_lt x hx) (lt_irrefl _)
        · exact hx_bs
      · intro hx
        have hx1 : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx1 with rfl | hx_as
        · exact absurd (hb_lt x hx) (lt_irrefl _)
        · exact hx_as

theorem rawCoreList_eq {m : ℕ} (M : FiniteMatroid m) :
    rawCoreList m M.toRaw.2 = List.ofFn (fun i : Fin M.core.card => (M.coreEmb i).val) := by
  rw [rawCoreList, listFilter_eq]
  have hsorted1 : ((List.range m).filter fun e =>
      decide (M.toRaw.2.getD (pow2 e) 0 ≠ 0) &&
      decide (M.toRaw.2.getD (pow2 m - 1 - pow2 e) 0 = M.toRaw.2.getD (pow2 m - 1) 0)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hsorted2 : (List.ofFn (fun i : Fin M.core.card => (M.coreEmb i).val)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact M.coreEmb.strictMono (Fin.mk_lt_mk.mpr hij)
  refine list_eq_of_pairwise_lt hsorted1 hsorted2 fun x => ?_
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_ofFn, pow2_eq]
  constructor
  · rintro ⟨hx, hne0, hrankEq⟩
    let e : Fin m := ⟨x, hx⟩
    have h2e_lt : 2 ^ x < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hx
    have hfull_lt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) (by norm_num)
    have hsub_lt : 2 ^ m - 1 - 2 ^ x < 2 ^ m := lt_of_le_of_lt (Nat.sub_le _ _) hfull_lt
    rw [toRaw_getD M h2e_lt, maskToFinset_two_pow e] at hne0
    rw [toRaw_getD M hfull_lt, maskToFinset_full m] at hrankEq
    have hbit : (2 ^ m - 1).testBit e.val = true := by
      simp [e, Nat.testBit_two_pow_sub_one, hx]
    rw [toRaw_getD M hsub_lt, show (2 ^ x : ℕ) = 2 ^ e.val from rfl,
      maskToFinset_sub_two_pow hfull_lt hbit, maskToFinset_full m] at hrankEq
    have heCore : e ∈ M.core := by
      rw [FiniteMatroid.mem_core]
      refine ⟨hne0, ?_⟩
      intro hcol
      unfold FiniteMatroid.IsColoop at hcol
      omega
    refine ⟨M.coreIso.symm ⟨e, heCore⟩, ?_⟩
    simp [FiniteMatroid.coreEmb_eq_val, e]
  · rintro ⟨i, rfl⟩
    let e := M.coreEmb i
    have hx : e.val < m := e.isLt
    have heCore : e ∈ M.core := M.coreEmb_mem i
    obtain ⟨hNotLoop, hNotColoop⟩ := (M.mem_core).mp heCore
    have h2e_lt : 2 ^ e.val < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hx
    have hfull_lt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) (by norm_num)
    have hsub_lt : 2 ^ m - 1 - 2 ^ e.val < 2 ^ m := lt_of_le_of_lt (Nat.sub_le _ _) hfull_lt
    have hbit : (2 ^ m - 1).testBit e.val = true := by
      simp [Nat.testBit_two_pow_sub_one, hx]
    refine ⟨hx, ?_, ?_⟩
    · rw [toRaw_getD M h2e_lt, maskToFinset_two_pow e]
      exact hNotLoop
    · rw [toRaw_getD M hsub_lt, maskToFinset_sub_two_pow hfull_lt hbit, maskToFinset_full m,
        toRaw_getD M hfull_lt, maskToFinset_full m]
      have hle := M.rank_mono (Finset.erase_subset e Finset.univ)
      unfold FiniteMatroid.IsColoop at hNotColoop
      omega

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_filter_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => p i.val = true), f i.val := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if p k = true then f k else 0)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    cases hp : p n <;> simp [hp]

/-- Lift a bitmask on `Fin coreL.length` to a bitmask on `Fin m` using `coreL`. -/
def liftMask (coreL : List ℕ) (subMask : ℕ) : ℕ :=
  (listFilter (fun i => testBitBool subMask i) (List.range coreL.length)).foldl
    (fun acc i => acc + pow2 (coreL.getD i 0)) 0

theorem liftMask_eq {m : ℕ} (M : FiniteMatroid m) (subMask : ℕ) :
    liftMask (rawCoreList m M.toRaw.2) subMask =
      finsetToMask ((maskToFinset M.core.card subMask).map M.coreEmb.toEmbedding) := by
  unfold liftMask
  rw [rawCoreList_eq M, listFilter_eq, List.length_ofFn, foldl_add_eq_sum, Nat.zero_add]
  have hfun : (fun i => testBitBool subMask i) = (fun i => subMask.testBit i) := by
    funext i; exact testBitBool_eq subMask i
  rw [hfun, sum_map_filter_range]
  unfold finsetToMask maskToFinset
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pow2_eq, List.getD_eq_getElem?_getD, i.isLt]

/-- Restricted rank table on `coreL`. -/
def rawRestrictRanks (ranks : List ℕ) (coreL : List ℕ) : List ℕ :=
  (List.range (pow2 coreL.length)).map fun subMask => ranks.getD (liftMask coreL subMask) 0

theorem rawRestrictRanks_eq {m : ℕ} (M : FiniteMatroid m) :
    rawRestrictRanks M.toRaw.2 (rawCoreList m M.toRaw.2) = M.restrictCore.toRaw.2 := by
  unfold rawRestrictRanks
  have hlen : (rawCoreList m M.toRaw.2).length = M.core.card := by
    rw [rawCoreList_eq M, List.length_ofFn]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hlen, pow2_eq]
    simp [FiniteMatroid.toRaw]
  · intro a h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [liftMask_eq M a, toRaw_getD M (finsetToMask_lt _), maskToFinset_finsetToMask]
    simp [FiniteMatroid.toRaw, FiniteMatroid.restrictCore, maskToFinset]

/-- Popcount of the low `m'` bits of `c`. -/
def popcount (m' c : ℕ) : ℕ :=
  (listFilter (fun i => testBitBool c i) (List.range m')).length

theorem popcount_eq (m' c : ℕ) : popcount m' c = (maskToFinset m' c).card := by
  unfold popcount
  rw [listFilter_eq]
  have hfun : (fun i => testBitBool c i) = (fun i => c.testBit i) := by
    funext i; exact testBitBool_eq c i
  rw [hfun]
  have hlen : ∀ l : List ℕ, l.length = (l.map (fun _ => 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hlen, sum_map_filter_range]
  simp [maskToFinset]

private theorem foldl_and_eq_true {α : Type*} (p : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Boolean circuit test on a bitmask `c < 2 ^ m'` from rank table `ranks'`. -/
def isCircuitMask (m' : ℕ) (ranks' : List ℕ) (c : ℕ) : Bool :=
  let sz := popcount m' c
  decide (ranks'.getD c 0 < sz) &&
    (List.range m').foldl
      (fun acc e => acc && (!testBitBool c e || decide (ranks'.getD (c - pow2 e) 0 = sz - 1)))
      true

theorem isCircuitMask_iff {m' : ℕ} (N : FiniteMatroid m') {c : ℕ} (hc : c < 2 ^ m') :
    isCircuitMask m' N.toRaw.2 c = true ↔ N.IsCircuit (maskToFinset m' c) := by
  unfold isCircuitMask
  simp only [Bool.and_eq_true, decide_eq_true_eq, foldl_and_eq_true, true_and, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', testBitBool_eq, popcount_eq, toRaw_getD N hc]
  let C := maskToFinset m' c
  constructor
  · rintro ⟨hrlt, herase⟩
    refine ⟨?_, ?_⟩
    · intro hind
      unfold FiniteMatroid.Indep at hind
      omega
    · intro S hS
      obtain ⟨e, heC, heS⟩ := Finset.exists_of_ssubset hS
      have hbit : c.testBit e.val = true := (Finset.mem_filter.mp heC).2
      have hsub_lt : c - 2 ^ e.val < 2 ^ m' := lt_of_le_of_lt (Nat.sub_le _ _) hc
      have h1 := herase e.val e.isLt
      simp only [hbit, pow2_eq, reduceCtorEq, false_or] at h1
      rw [toRaw_getD N hsub_lt, maskToFinset_sub_two_pow hc hbit] at h1
      have hind_erase : N.Indep (C.erase e) := by
        unfold FiniteMatroid.Indep
        rw [h1, Finset.card_erase_of_mem heC]
      have hsub : S ⊆ C.erase e := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hEq => heS (hEq ▸ hx), hS.1 hx⟩
      exact hind_erase.subset hsub
  · rintro ⟨hdep, hmin⟩
    refine ⟨?_, ?_⟩
    · have hle := N.rank_le_card C
      unfold FiniteMatroid.Indep at hdep
      exact lt_of_le_of_ne hle hdep
    · intro e he
      cases hbit : c.testBit e
      · exact Or.inl rfl
      · right
        let ef : Fin m' := ⟨e, he⟩
        have hef : ef ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩
        have hsub_lt : c - 2 ^ e < 2 ^ m' := lt_of_le_of_lt (Nat.sub_le _ _) hc
        have hbit' : c.testBit ef.val = true := hbit
        rw [pow2_eq, toRaw_getD N hsub_lt, show (2 ^ e : ℕ) = 2 ^ ef.val from rfl,
          maskToFinset_sub_two_pow hc hbit']
        have hind : N.Indep (C.erase ef) := hmin _ (Finset.erase_ssubset hef)
        unfold FiniteMatroid.Indep at hind
        change N.rank (C.erase ef) = C.card - 1
        rw [hind, Finset.card_erase_of_mem hef]

/-- Canonical deduplicated list of incidences `(e, c)` for `m'` and `ranks'`. -/
def rawIncList (m' : ℕ) (ranks' : List ℕ) : List (ℕ × ℕ) :=
  listFlatMap
    (fun c =>
      if isCircuitMask m' ranks' c then
        (listFilter (fun e => testBitBool c e) (List.range m')).map (fun e => (e, c))
      else [])
    (List.range (pow2 m'))

theorem mem_rawIncList_iff {m' : ℕ} (N : FiniteMatroid m') {p : ℕ × ℕ} :
    p ∈ rawIncList m' N.toRaw.2 ↔
      ∃ (he : p.1 < m'), p.2 < 2 ^ m' ∧ N.IsCircuit (maskToFinset m' p.2) ∧
        (⟨p.1, he⟩ : Fin m') ∈ maskToFinset m' p.2 := by
  unfold rawIncList
  rw [listFlatMap_eq, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hp⟩
    rw [List.mem_range, pow2_eq] at hc
    split_ifs at hp with hcirc
    · rw [listFilter_eq, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩
      rw [List.mem_filter, List.mem_range, testBitBool_eq] at he
      exact ⟨he.1, hc, (isCircuitMask_iff N hc).mp hcirc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩⟩
    · simp at hp
  · rintro ⟨he, hc, hcirc, hmem⟩
    refine ⟨p.2, by rw [List.mem_range, pow2_eq]; exact hc, ?_⟩
    rw [show isCircuitMask m' N.toRaw.2 p.2 = true from (isCircuitMask_iff N hc).mpr hcirc]
    simp only [↓reduceIte, listFilter_eq, List.mem_map]
    refine ⟨p.1, ?_, by cases p; rfl⟩
    rw [List.mem_filter, List.mem_range, testBitBool_eq]
    exact ⟨he, (Finset.mem_filter.mp hmem).2⟩

theorem rawIncList_nodup {m' : ℕ} (N : FiniteMatroid m') :
    (rawIncList m' N.toRaw.2).Nodup := by
  unfold rawIncList
  rw [listFlatMap_eq, List.nodup_flatMap]
  refine ⟨fun c _ => ?_, ?_⟩
  · split_ifs
    · rw [listFilter_eq]
      exact ((List.nodup_range).filter _).map fun _ _ h => (Prod.mk.inj h).1
    · exact List.nodup_nil
  · refine (List.nodup_range).imp_of_mem fun {c₁ c₂} _ _ hne x hx₁ hx₂ => ?_
    dsimp only at hx₁ hx₂
    split_ifs at hx₁ with h₁
    · rw [listFilter_eq, List.mem_map] at hx₁
      rcases hx₁ with ⟨e₁, _, rfl⟩
      split_ifs at hx₂ with h₂
      · rw [listFilter_eq, List.mem_map] at hx₂
        rcases hx₂ with ⟨e₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
      · simp at hx₂
    · simp at hx₁

/-- Canonical bijection between indices of `rawIncList` and matroid incidences. -/
noncomputable def rawIncEquiv {m' : ℕ} (N : FiniteMatroid m') :
    Fin (rawIncList m' N.toRaw.2).length ≃
      { p : Fin m' × Finset (Fin m') // p.2 ∈ N.circuits ∧ p.1 ∈ p.2 } :=
  Equiv.ofBijective
    (fun idx =>
      let p := (rawIncList m' N.toRaw.2)[idx.val]
      have hp := (mem_rawIncList_iff N).mp (List.getElem_mem idx.isLt)
      ⟨(⟨p.1, hp.1⟩, maskToFinset m' p.2), ⟨(N.mem_circuits).mpr hp.2.2.1, hp.2.2.2⟩⟩)
    ⟨by
      intro i j h
      have hval := congrArg Subtype.val h
      have h1 : ((rawIncList m' N.toRaw.2)[i.val]).1 = ((rawIncList m' N.toRaw.2)[j.val]).1 := by
        simpa [Fin.ext_iff] using congrArg Prod.fst hval
      have h2mask :
          maskToFinset m' ((rawIncList m' N.toRaw.2)[i.val]).2 =
            maskToFinset m' ((rawIncList m' N.toRaw.2)[j.val]).2 :=
        congrArg Prod.snd hval
      have hi := ((mem_rawIncList_iff N).mp (List.getElem_mem i.isLt)).2.1
      have hj := ((mem_rawIncList_iff N).mp (List.getElem_mem j.isLt)).2.1
      have h2 : ((rawIncList m' N.toRaw.2)[i.val]).2 = ((rawIncList m' N.toRaw.2)[j.val]).2 := by
        rw [← finsetToMask_maskToFinset hi, ← finsetToMask_maskToFinset hj, h2mask]
      have hpair : (rawIncList m' N.toRaw.2)[i.val] = (rawIncList m' N.toRaw.2)[j.val] :=
        Prod.ext h1 h2
      exact Fin.ext (((List.nodup_iff_injective_getElem.mp (rawIncList_nodup N)) hpair) |> congrArg Fin.val),
     by
      rintro ⟨⟨e, C⟩, hC, heC⟩
      have hCcirc : N.IsCircuit C := (N.mem_circuits).mp hC
      have hmem : (e.val, finsetToMask C) ∈ rawIncList m' N.toRaw.2 :=
        (mem_rawIncList_iff N).mpr
          ⟨e.isLt, finsetToMask_lt C, by rwa [maskToFinset_finsetToMask],
            by rwa [maskToFinset_finsetToMask]⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨k, hk⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply Fin.ext
        simpa using congrArg Prod.fst hget
      · simp [congrArg Prod.snd hget, maskToFinset_finsetToMask]⟩

theorem rawIncEquiv_fst {m' : ℕ} (N : FiniteMatroid m')
    (k : Fin (rawIncList m' N.toRaw.2).length) :
    ((rawIncEquiv N k).val.1).val = ((rawIncList m' N.toRaw.2).getD k.val (0, 0)).1 := by
  change ((rawIncList m' N.toRaw.2)[k.val]'(k.isLt)).1 = _
  simp [List.getD_eq_getElem?_getD]

theorem rawIncEquiv_mem_snd {m' : ℕ} (N : FiniteMatroid m')
    (k : Fin (rawIncList m' N.toRaw.2).length) (e : Fin m') :
    e ∈ (rawIncEquiv N k).val.2 ↔
      ((rawIncList m' N.toRaw.2).getD k.val (0, 0)).2.testBit e.val = true := by
  change e ∈ maskToFinset m' ((rawIncList m' N.toRaw.2)[k.val]'(k.isLt)).2 ↔ _
  simp [maskToFinset, List.getD_eq_getElem?_getD]

/-- Explicit index-coding instance whose `toRaw` equals `rawCircuitIndex m' N.toRaw.2` verbatim. -/
def explicitCircuitGraph {m' : ℕ} (N : FiniteMatroid m') :
    IndexInstance (m' + (rawIncList m' N.toRaw.2).length) where
  side row :=
    let incs := rawIncList m' N.toRaw.2
    Finset.univ.filter fun col =>
      if row.val < m' then
        m' ≤ col.val ∧ (incs.getD (col.val - m') (0, 0)).1 = row.val
      else
        let p := incs.getD (row.val - m') (0, 0)
        if col.val < m' then
          col.val ≠ p.1 ∧ p.2.testBit col.val = true
        else
          col.val ≠ row.val ∧ (incs.getD (col.val - m') (0, 0)).1 = p.1
  no_self row := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega

/-- Raw index-coding instance built directly from `(m', ranks')`. -/
def rawCircuitIndex (m' : ℕ) (ranks' : List ℕ) : RawIndex :=
  let incs := rawIncList m' ranks'
  let a := incs.length
  let v := m' + a
  (v, (List.range (v * v)).map fun idx =>
    let row := idx / v
    let col := idx % v
    if row < m' then
      decide (m' ≤ col) && decide ((incs.getD (col - m') (0, 0)).1 = row)
    else
      let p := incs.getD (row - m') (0, 0)
      if col < m' then
        decide (col ≠ p.1) && testBitBool p.2 col
      else
        decide (col ≠ row) && decide ((incs.getD (col - m') (0, 0)).1 = p.1))

theorem rawCircuitIndex_eq_toRaw {m' : ℕ} (N : FiniteMatroid m') :
    rawCircuitIndex m' N.toRaw.2 = (explicitCircuitGraph N).toRaw := by
  simp only [rawCircuitIndex, IndexInstance.toRaw]
  refine Prod.ext rfl ?_
  let incs := rawIncList m' N.toRaw.2
  let v := m' + incs.length
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have h1' : idx < v * v := by simpa [v, incs] using h1
    have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h] at h1'; simp at h1'
    have hrow_lt : idx / v < v := (Nat.div_lt_iff_lt_mul hv_pos).mpr h1'
    have hcol_lt : idx % v < v := Nat.mod_lt _ hv_pos
    have hsym_eq :
        ((finProdFinEquiv (m := v) (n := v)).symm ⟨idx, h1'⟩) =
          (⟨idx / v, hrow_lt⟩, ⟨idx % v, hcol_lt⟩) := by
      simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    change _ = decide (((finProdFinEquiv (m := v) (n := v)).symm ⟨idx, h1'⟩).2 ∈
      (explicitCircuitGraph N).side ((finProdFinEquiv (m := v) (n := v)).symm ⟨idx, h1'⟩).1)
    rw [hsym_eq]
    simp only [explicitCircuitGraph, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp [v, incs, testBitBool_eq]

/-- Complete computable reduction `RawMatroid → RawIndex × ℕ`:
removes loops and coloops; maps empty core to `(trivialIndex.toRaw, 1)` and nonempty core
to `(rawCircuitIndex m' ranks', 2 * m' - r')`. -/
def rawMatroidToRawIndex (r : RawMatroid) : RawIndex × ℕ :=
  let coreL := rawCoreList r.1 r.2
  let m' := coreL.length
  if m' = 0 then
    ((1, [false]), 1)
  else
    let ranks' := rawRestrictRanks r.2 coreL
    (rawCircuitIndex m' ranks', 2 * m' - ranks'.getD (pow2 m' - 1) 0)

theorem rawMatroidToRawIndex_empty_core {m : ℕ} (M : FiniteMatroid m) (h : M.core = ∅) :
    rawMatroidToRawIndex M.toRaw = (trivialIndex.toRaw, 1) := by
  have hlen : (rawCoreList m M.toRaw.2).length = 0 := by
    rw [rawCoreList_eq M, List.length_ofFn, h, Finset.card_empty]
  dsimp only [rawMatroidToRawIndex]
  have hm1 : M.toRaw.1 = m := rfl
  rw [hm1, hlen]
  simp [trivialIndex_toRaw]

theorem rawMatroidToRawIndex_nonempty_core {m : ℕ} (M : FiniteMatroid m) (h : M.core.Nonempty) :
    rawMatroidToRawIndex M.toRaw =
      ((explicitCircuitGraph M.restrictCore).toRaw,
        2 * M.core.card - M.restrictCore.rank Finset.univ) := by
  have hlen : (rawCoreList m M.toRaw.2).length = M.core.card := by
    rw [rawCoreList_eq M, List.length_ofFn]
  have hpos : M.core.card ≠ 0 := Finset.card_ne_zero.mpr h
  have hfull_lt : 2 ^ M.core.card - 1 < 2 ^ M.core.card := Nat.sub_lt (by positivity) (by norm_num)
  dsimp only [rawMatroidToRawIndex]
  have hm1 : M.toRaw.1 = m := rfl
  rw [hm1, hlen, rawRestrictRanks_eq M, rawCircuitIndex_eq_toRaw M.restrictCore,
    pow2_eq, toRaw_getD M.restrictCore hfull_lt, maskToFinset_full]
  simp only [hpos, ↓reduceIte]

/-! ### Primitive recursiveness of `rawDisjointCopy` and `rawMatroidToRawIndex` -/

theorem primrec₂_rawDisjointCopy : Primrec₂ rawDisjointCopy := by
  have hV : Primrec (fun p : RawIndex × ℕ => p.2 * p.1.1) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hrange : Primrec (fun p : RawIndex × ℕ => List.range (p.2 * p.1.1 * (p.2 * p.1.1))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp hV hV)
  have hcell : Primrec₂ (fun (p : RawIndex × ℕ) (idx : ℕ) =>
      let v := p.1.1
      let V := p.2 * v
      let row := idx / V
      let col := idx % V
      decide (row / v = col / v) && p.1.2.getD ((row % v) * v + col % v) false) := by
    have hv : Primrec (fun t : (RawIndex × ℕ) × ℕ => t.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hV' : Primrec (fun t : (RawIndex × ℕ) × ℕ => t.1.2 * t.1.1.1) :=
      hV.comp Primrec.fst
    have hrow : Primrec (fun t : (RawIndex × ℕ) × ℕ => t.2 / (t.1.2 * t.1.1.1)) :=
      Primrec.nat_div.comp Primrec.snd hV'
    have hcol : Primrec (fun t : (RawIndex × ℕ) × ℕ => t.2 % (t.1.2 * t.1.1.1)) :=
      Primrec.nat_mod.comp Primrec.snd hV'
    have hsame : Primrec (fun t : (RawIndex × ℕ) × ℕ =>
        decide (t.2 / (t.1.2 * t.1.1.1) / t.1.1.1 = t.2 % (t.1.2 * t.1.1.1) / t.1.1.1)) :=
      primrec_decide (Primrec.eq.comp
        (Primrec.nat_div.comp hrow hv) (Primrec.nat_div.comp hcol hv))
    have hidx : Primrec (fun t : (RawIndex × ℕ) × ℕ =>
        (t.2 / (t.1.2 * t.1.1.1) % t.1.1.1) * t.1.1.1 + t.2 % (t.1.2 * t.1.1.1) % t.1.1.1) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mod.comp hrow hv) hv)
        (Primrec.nat_mod.comp hcol hv)
    have hget : Primrec (fun t : (RawIndex × ℕ) × ℕ =>
        t.1.1.2.getD ((t.2 / (t.1.2 * t.1.1.1) % t.1.1.1) * t.1.1.1 +
          t.2 % (t.1.2 * t.1.1.1) % t.1.1.1) false) :=
      (Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hidx
    exact Primrec.and.comp hsame hget
  exact Primrec.pair hV (Primrec.list_map hrange hcell)

theorem computable₂_rawDisjointCopy : Computable₂ rawDisjointCopy :=
  primrec₂_rawDisjointCopy.to_comp

theorem primrec₂_rawCoreList : Primrec₂ rawCoreList := by
  have hrange : Primrec (fun p : ℕ × List ℕ => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  have hpred : Primrec₂ (fun (p : ℕ × List ℕ) (e : ℕ) =>
      decide (p.2.getD (pow2 e) 0 ≠ 0) &&
      decide (p.2.getD (pow2 p.1 - 1 - pow2 e) 0 = p.2.getD (pow2 p.1 - 1) 0)) := by
    have hm : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.1) := Primrec.fst.comp Primrec.fst
    have hr : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.2) := Primrec.snd.comp Primrec.fst
    have he : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.2) := Primrec.snd
    have h1 : Primrec (fun t : (ℕ × List ℕ) × ℕ => decide (t.1.2.getD (pow2 t.2) 0 ≠ 0)) :=
      primrec_decide (PrimrecPred.not (Primrec.eq.comp
        ((Primrec.list_getD 0).comp hr (primrec_pow2.comp he))
        (Primrec.const 0)))
    have hfull : Primrec (fun t : (ℕ × List ℕ) × ℕ => pow2 t.1.1 - 1) :=
      Primrec.nat_sub.comp (primrec_pow2.comp hm) (Primrec.const 1)
    have hsub : Primrec (fun t : (ℕ × List ℕ) × ℕ => pow2 t.1.1 - 1 - pow2 t.2) :=
      Primrec.nat_sub.comp hfull (primrec_pow2.comp he)
    have h2 : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        decide (t.1.2.getD (pow2 t.1.1 - 1 - pow2 t.2) 0 = t.1.2.getD (pow2 t.1.1 - 1) 0)) :=
      primrec_decide (Primrec.eq.comp
        ((Primrec.list_getD 0).comp hr hsub)
        ((Primrec.list_getD 0).comp hr hfull))
    exact Primrec.and.comp h1 h2
  exact primrec_listFilter hrange hpred

theorem primrec₂_liftMask : Primrec₂ liftMask := by
  have hflt : Primrec (fun p : List ℕ × ℕ =>
      listFilter (fun i => testBitBool p.2 i) (List.range p.1.length)) :=
    primrec_listFilter
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (primrec₂_testBitBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hstep : Primrec₂ (fun (p : List ℕ × ℕ) (acci : ℕ × ℕ) =>
      acci.1 + pow2 (p.1.getD acci.2 0)) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (primrec_pow2.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl hflt (Primrec.const 0) hstep

theorem primrec₂_rawRestrictRanks : Primrec₂ rawRestrictRanks := by
  have hrange : Primrec (fun p : List ℕ × List ℕ => List.range (pow2 p.2.length)) :=
    Primrec.list_range.comp (primrec_pow2.comp (Primrec.list_length.comp Primrec.snd))
  have hval : Primrec₂ (fun (p : List ℕ × List ℕ) (subMask : ℕ) =>
      p.1.getD (liftMask p.2 subMask) 0) :=
    (Primrec.list_getD 0).comp
      (Primrec.fst.comp Primrec.fst)
      (primrec₂_liftMask.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_map hrange hval

theorem primrec₂_popcount : Primrec₂ popcount :=
  Primrec.list_length.comp
    (primrec_listFilter
      (Primrec.list_range.comp Primrec.fst)
      (primrec₂_testBitBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem primrec_isCircuitMask :
    Primrec (fun t : (ℕ × List ℕ) × ℕ => isCircuitMask t.1.1 t.1.2 t.2) := by
  have hm : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.2) := Primrec.snd
  have hsz : Primrec (fun t : (ℕ × List ℕ) × ℕ => popcount t.1.1 t.2) :=
    primrec₂_popcount.comp hm hc
  have hdep : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
      decide (t.1.2.getD t.2 0 < popcount t.1.1 t.2)) :=
    primrec_decide (Primrec.nat_lt.comp ((Primrec.list_getD 0).comp hr hc) hsz)
  have hstep : Primrec₂ (fun (t : (ℕ × List ℕ) × ℕ) (acce : Bool × ℕ) =>
      acce.1 && (!testBitBool t.2 acce.2 ||
        decide (t.1.2.getD (t.2 - pow2 acce.2) 0 = popcount t.1.1 t.2 - 1))) := by
    have ht : Primrec (fun u : ((ℕ × List ℕ) × ℕ) × (Bool × ℕ) => u.1) := Primrec.fst
    have hacc : Primrec (fun u : ((ℕ × List ℕ) × ℕ) × (Bool × ℕ) => u.2.1) :=
      Primrec.fst.comp Primrec.snd
    have he : Primrec (fun u : ((ℕ × List ℕ) × ℕ) × (Bool × ℕ) => u.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hnot : Primrec (fun u : ((ℕ × List ℕ) × ℕ) × (Bool × ℕ) => !testBitBool u.1.2 u.2.2) :=
      Primrec.not.comp (primrec₂_testBitBool.comp (hc.comp ht) he)
    have heq : Primrec (fun u : ((ℕ × List ℕ) × ℕ) × (Bool × ℕ) =>
        decide (u.1.1.2.getD (u.1.2 - pow2 u.2.2) 0 = popcount u.1.1.1 u.1.2 - 1)) :=
      primrec_decide (Primrec.eq.comp
        ((Primrec.list_getD 0).comp (hr.comp ht)
          (Primrec.nat_sub.comp (hc.comp ht) (primrec_pow2.comp he)))
        (Primrec.nat_sub.comp (hsz.comp ht) (Primrec.const 1)))
    exact Primrec.and.comp hacc (Primrec.or.comp hnot heq)
  have hfold : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
      (List.range t.1.1).foldl
        (fun acc e => acc && (!testBitBool t.2 e ||
          decide (t.1.2.getD (t.2 - pow2 e) 0 = popcount t.1.1 t.2 - 1)))
        true) :=
    Primrec.list_foldl (Primrec.list_range.comp hm) (Primrec.const true) hstep
  exact Primrec.and.comp hdep hfold

theorem primrec₂_rawIncList : Primrec₂ rawIncList := by
  have hrange : Primrec (fun p : ℕ × List ℕ => List.range (pow2 p.1)) :=
    Primrec.list_range.comp (primrec_pow2.comp Primrec.fst)
  have hbranch : Primrec₂ (fun (p : ℕ × List ℕ) (c : ℕ) =>
      if isCircuitMask p.1 p.2 c then
        (listFilter (fun e => testBitBool c e) (List.range p.1)).map (fun e => (e, c))
      else []) := by
    have hcond : PrimrecPred (fun t : (ℕ × List ℕ) × ℕ => isCircuitMask t.1.1 t.1.2 t.2 = true) :=
      Primrec.eq.comp primrec_isCircuitMask (Primrec.const true)
    have hflt : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        listFilter (fun e => testBitBool t.2 e) (List.range t.1.1)) :=
      primrec_listFilter
        (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (primrec₂_testBitBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hmap : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        (listFilter (fun e => testBitBool t.2 e) (List.range t.1.1)).map (fun e => (e, t.2))) :=
      Primrec.list_map hflt (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
    exact (Primrec.ite hcond hmap (Primrec.const [])).of_eq fun t => by
      cases h : isCircuitMask t.1.1 t.1.2 t.2 <;> simp [h]
  exact primrec_listFlatMap hrange hbranch

theorem primrec₂_rawCircuitIndex : Primrec₂ rawCircuitIndex := by
  have hincs : Primrec (fun p : ℕ × List ℕ => rawIncList p.1 p.2) := primrec₂_rawIncList
  have hv : Primrec (fun p : ℕ × List ℕ => p.1 + (rawIncList p.1 p.2).length) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp hincs)
  have hrange : Primrec (fun p : ℕ × List ℕ =>
      List.range ((p.1 + (rawIncList p.1 p.2).length) * (p.1 + (rawIncList p.1 p.2).length))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp hv hv)
  have hcell : Primrec₂ (fun (p : ℕ × List ℕ) (idx : ℕ) =>
      let incs := rawIncList p.1 p.2
      let v := p.1 + incs.length
      let row := idx / v
      let col := idx % v
      if row < p.1 then
        decide (p.1 ≤ col) && decide ((incs.getD (col - p.1) (0, 0)).1 = row)
      else
        let q := incs.getD (row - p.1) (0, 0)
        if col < p.1 then
          decide (col ≠ q.1) && testBitBool q.2 col
        else
          decide (col ≠ row) && decide ((incs.getD (col - p.1) (0, 0)).1 = q.1)) := by
    have hm : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.1) := Primrec.fst.comp Primrec.fst
    have hincs' : Primrec (fun t : (ℕ × List ℕ) × ℕ => rawIncList t.1.1 t.1.2) :=
      hincs.comp Primrec.fst
    have hv' : Primrec (fun t : (ℕ × List ℕ) × ℕ => t.1.1 + (rawIncList t.1.1 t.1.2).length) :=
      hv.comp Primrec.fst
    have hrow : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length)) :=
      Primrec.nat_div.comp Primrec.snd hv'
    have hcol : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length)) :=
      Primrec.nat_mod.comp Primrec.snd hv'
    have hcolInc : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        (rawIncList t.1.1 t.1.2).getD
          (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)) :=
      (Primrec.list_getD (0, 0)).comp hincs' (Primrec.nat_sub.comp hcol hm)
    have hrowInc : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        (rawIncList t.1.1 t.1.2).getD
          (t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)) :=
      (Primrec.list_getD (0, 0)).comp hincs' (Primrec.nat_sub.comp hrow hm)
    have hbranch1 : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        decide (t.1.1 ≤ t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length)) &&
        decide (((rawIncList t.1.1 t.1.2).getD
          (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)).1 =
          t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length))) :=
      Primrec.and.comp
        (primrec_decide (Primrec.nat_le.comp hm hcol))
        (primrec_decide (Primrec.eq.comp (Primrec.fst.comp hcolInc) hrow))
    have hbranch2a : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        decide (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length) ≠
          ((rawIncList t.1.1 t.1.2).getD
            (t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)).1) &&
        testBitBool ((rawIncList t.1.1 t.1.2).getD
            (t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)).2
          (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length))) :=
      Primrec.and.comp
        (primrec_decide (PrimrecPred.not (Primrec.eq.comp hcol (Primrec.fst.comp hrowInc))))
        (primrec₂_testBitBool.comp (Primrec.snd.comp hrowInc) hcol)
    have hbranch2b : Primrec (fun t : (ℕ × List ℕ) × ℕ =>
        decide (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length) ≠
          t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length)) &&
        decide (((rawIncList t.1.1 t.1.2).getD
          (t.2 % (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)).1 =
          ((rawIncList t.1.1 t.1.2).getD
            (t.2 / (t.1.1 + (rawIncList t.1.1 t.1.2).length) - t.1.1) (0, 0)).1)) :=
      Primrec.and.comp
        (primrec_decide (PrimrecPred.not (Primrec.eq.comp hcol hrow)))
        (primrec_decide (Primrec.eq.comp (Primrec.fst.comp hcolInc) (Primrec.fst.comp hrowInc)))
    have hbranch2 := Primrec.ite (Primrec.nat_lt.comp hcol hm) hbranch2a hbranch2b
    exact Primrec.ite (Primrec.nat_lt.comp hrow hm) hbranch1 hbranch2
  exact Primrec.pair hv (Primrec.list_map hrange hcell)

theorem primrec_rawMatroidToRawIndex : Primrec rawMatroidToRawIndex := by
  have hcore : Primrec (fun r : RawMatroid => rawCoreList r.1 r.2) := primrec₂_rawCoreList
  have hm' : Primrec (fun r : RawMatroid => (rawCoreList r.1 r.2).length) :=
    Primrec.list_length.comp hcore
  have hranks' : Primrec (fun r : RawMatroid => rawRestrictRanks r.2 (rawCoreList r.1 r.2)) :=
    primrec₂_rawRestrictRanks.comp Primrec.snd hcore
  have hidx : Primrec (fun r : RawMatroid =>
      rawCircuitIndex (rawCoreList r.1 r.2).length (rawRestrictRanks r.2 (rawCoreList r.1 r.2))) :=
    primrec₂_rawCircuitIndex.comp hm' hranks'
  have hk : Primrec (fun r : RawMatroid =>
      2 * (rawCoreList r.1 r.2).length -
        (rawRestrictRanks r.2 (rawCoreList r.1 r.2)).getD
          (pow2 (rawCoreList r.1 r.2).length - 1) 0) :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hm')
      ((Primrec.list_getD 0).comp hranks'
        (Primrec.nat_sub.comp (primrec_pow2.comp hm') (Primrec.const 1)))
  exact Primrec.ite
    (Primrec.eq.comp hm' (Primrec.const 0))
    (Primrec.const ((1, [false]), 1))
    (Primrec.pair hidx hk)

theorem computable_rawMatroidToRawIndex : Computable rawMatroidToRawIndex :=
  primrec_rawMatroidToRawIndex.to_comp

end RawCompilation

end IndexCoding

