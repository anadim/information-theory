module

public import K2.Defs
public import K2.MainTheorem

/-!
# Private-message broadcast channels with any fixed number of receivers ≥ 2

We split off the first two coordinates of each K-tuple. As in `K2`, the
basic input specifies rational marginals. `inCapacityRegion_iff_joint`
shows that their product and every rational joint coupling have exactly the
same operational region. `JointLaw.primrec_product_raw` also gives the
reduction for programs reading the full joint table instead of marginals.
Only the padding map imposes constant outputs.
-/

@[expose] public section

namespace ExtraChannels

open scoped BigOperators

/-- A table for each extra receiver uses the Y matrix of a `K2.RationalDMBC`.
Its unused Z alphabet is a singleton, so that matrix is uniquely determined.
All K matrices have the same input alphabet. -/
structure RationalDMBC_K (K : ℕ) where
  pair : K2.RationalDMBC
  extra : Fin (K - 2) → K2.RationalDMBC
  two_le : 2 ≤ K
  dims : (fun i => ((extra i).a, (extra i).c)) = fun _ => (pair.a, 1)

namespace RationalDMBC_K

variable {K : ℕ}

abbrev Tables (K : ℕ) := K2.RationalDMBC × (Fin (K - 2) → K2.RationalDMBC)

def Valid (t : Tables K) : Prop :=
  2 ≤ K ∧ (fun i => ((t.2 i).a, (t.2 i).c)) = fun _ => (t.1.a, 1)

instance : DecidablePred (@Valid K) := fun _ => by unfold Valid; infer_instance

lemma primrec_a : Primrec K2.RationalDMBC.a :=
  Primrec.fst.comp K2.RationalDMBC.primrec_toRaw

lemma primrec_b : Primrec K2.RationalDMBC.b :=
  Primrec.fst.comp (Primrec.snd.comp K2.RationalDMBC.primrec_toRaw)

lemma primrec_c : Primrec K2.RationalDMBC.c :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp K2.RationalDMBC.primrec_toRaw))

lemma primrec_extraTable : Primrec (fun t : Tables K × Fin (K - 2) => t.1.2 t.2) :=
  Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

lemma primrec_valid : PrimrecPred (@Valid K) := by
  have he : Primrec (fun t : Tables K => fun i => ((t.2 i).a, (t.2 i).c)) := by
    apply Primrec.fin_curry.mpr
    exact (primrec_a.comp primrec_extraTable).pair (primrec_c.comp primrec_extraTable)
  have hp : Primrec (fun t : Tables K => fun _ : Fin (K - 2) => (t.1.a, (1 : ℕ))) := by
    apply Primrec.fin_curry.mpr
    exact (primrec_a.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 1)
  exact (Primrec.nat_le.comp (Primrec.const 2) (Primrec.const K)).and (Primrec.eq.comp he hp)

instance : Primcodable {t : Tables K // Valid t} :=
  Primcodable.subtype primrec_valid

def equivTables (K : ℕ) : RationalDMBC_K K ≃ {t : Tables K // Valid t} where
  toFun W := ⟨(W.pair, W.extra), W.two_le, W.dims⟩
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (RationalDMBC_K K) := Primcodable.ofEquiv _ (equivTables K)

/-- The program input contains only dimensions and finite lists of rational entries. -/
def toRaw (W : RationalDMBC_K K) := (W.pair.toRaw, fun i => (W.extra i).toRaw)

abbrev Alphabets (K : ℕ) := (ℕ × ℕ × ℕ) × (Fin (K - 2) → ℕ)

def alphabets (W : RationalDMBC_K K) : Alphabets K :=
  ((W.pair.a, W.pair.b, W.pair.c), fun i => (W.extra i).b)

lemma primrec_tables : Primrec (fun W : RationalDMBC_K K => (W.pair, W.extra)) :=
  (Primrec.subtype_val (hp := @primrec_valid K)).comp
    (Primrec.of_equiv (e := equivTables K))

/-- The validity proofs contribute no data, even inside the vector of extra tables. -/
theorem encode_eq (W : RationalDMBC_K K) :
    Encodable.encode W = @Encodable.encode _ Primcodable.toEncodable W.toRaw := by
  have arr {n : ℕ} (f : Fin n → K2.RationalDMBC) :
      Encodable.encode (List.ofFn f) = Encodable.encode (List.ofFn fun i => (f i).toRaw) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.ofFn_succ, Encodable.encode_list_cons]
      rw [ih (fun i => f i.succ)]
      rfl
  apply congrArg₂ Nat.pair rfl
  change Encodable.encode (List.Vector.ofFn W.extra).toList =
    Encodable.encode (List.Vector.ofFn fun i => (W.extra i).toRaw).toList
  rw [List.Vector.toList_ofFn, List.Vector.toList_ofFn]
  exact arr _

theorem primrec_toRaw : Primrec (@toRaw K) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq encode_eq)

/-- No termination requirement is imposed on strings that are not valid tables. -/
theorem computable_iff_program {α : Type*} [Primcodable α] (f : RationalDMBC_K K → α) :
    Computable f ↔ ∃ c : Nat.Partrec.Code, ∀ W : RationalDMBC_K K,
      Encodable.encode (f W) ∈ c.eval (@Encodable.encode _ Primcodable.toEncodable W.toRaw) := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c, fun W => ?_⟩
    rw [← encode_eq, hc]
    simp
  · rintro ⟨c, hc⟩
    exact Computable.encode_iff.mp <|
      (Nat.Partrec.Code.eval_part.comp (.const c)
        (Computable.encode.comp primrec_toRaw.to_comp)).of_eq_tot hc

theorem computable_of_program {α : Type} [Primcodable α] (P : RationalDMBC_K K → α → Prop)
    (h : ∃ c : Nat.Partrec.Code, ∀ W : RationalDMBC_K K, ∃ y : α,
      Encodable.encode y ∈ c.eval (@Encodable.encode _ Primcodable.toEncodable W.toRaw) ∧ P W y) :
    ∃ f : RationalDMBC_K K → α, Computable f ∧ ∀ W, P W (f W) := by
  obtain ⟨c, hc⟩ := h
  choose f hf hp using hc
  exact ⟨f, (computable_iff_program f).mpr ⟨c, hf⟩, hp⟩

lemma primrec_alphabets : Primrec (@alphabets K) := by
  have hp : Primrec (fun t : Tables K => (t.1.a, t.1.b, t.1.c)) :=
    (primrec_a.pair (primrec_b.pair primrec_c)).comp Primrec.fst
  have he : Primrec (fun t : Tables K => fun i => (t.2 i).b) :=
    Primrec.fin_curry.mpr (primrec_b.comp primrec_extraTable)
  exact (hp.pair he).comp primrec_tables

def silent (W : K2.RationalDMBC) : K2.RationalDMBC where
  a := W.a
  b := 1
  c := 1
  a_pos := W.a_pos
  b_pos := Nat.one_pos
  c_pos := Nat.one_pos
  W_Y := fun _ _ => 1
  W_Z := fun _ _ => 1
  W_Y_nonneg := by simp
  W_Z_nonneg := by simp
  W_Y_sum_one := by simp
  W_Z_sum_one := by simp

lemma primrec_silent : Primrec silent := by
  have ha := primrec_a
  have hrow : Primrec (fun W : K2.RationalDMBC =>
      List.replicate W.a (K2.ratToPair 1)) := by
    refine (Primrec.list_map (Primrec.list_range.comp ha)
      (g := fun _ _ => K2.ratToPair 1) (Primrec.const _).to₂).of_eq fun W => ?_
    simp
  have hr : Primrec (fun W => (silent W).toRaw) := by
    simpa only [K2.RationalDMBC.toRaw, silent, List.ofFn_const, Nat.mul_one] using
      ha.pair ((Primrec.const 1).pair ((Primrec.const 1).pair (hrow.pair hrow)))
  exact Primrec.encode_iff.mp ((Primrec.encode.comp hr).of_eq fun _ => rfl)

/-- Attach K−2 receivers whose only output letter has probability one. -/
def pad (hK : 2 ≤ K) (W : K2.RationalDMBC) : RationalDMBC_K K :=
  ⟨W, fun _ => silent W, hK, rfl⟩

theorem primrec_pad (hK : 2 ≤ K) : Primrec (pad hK) := by
  have h : Primrec (fun W : K2.RationalDMBC => (W, fun _ : Fin (K - 2) => silent W)) :=
    Primrec.id.pair (Primrec.fin_curry.mpr (primrec_silent.comp Primrec.fst))
  have ht : Primrec (fun W => equivTables K (pad hK W)) :=
    Primrec.subtype_val_iff.mp h
  exact Primrec.of_equiv_symm.comp ht

abbrev Rates (K : ℕ) := (ℝ × ℝ) × (Fin (K - 2) → ℝ)
abbrev Messages (M : Fin (K - 2) → ℕ) := (i : Fin (K - 2)) → Fin (M i)

/-- One joint encoder and K local decoders. The independent uniform
private message sizes are `A`, `B` and `M i`, respectively. -/
structure Code (W : RationalDMBC_K K) (n A B : ℕ) (M : Fin (K - 2) → ℕ) where
  enc : Fin A → Fin B → Messages M → Fin n → Fin W.pair.a
  decY : (Fin n → Fin W.pair.b) → Fin A
  decZ : (Fin n → Fin W.pair.c) → Fin B
  dec : ∀ i, (Fin n → Fin (W.extra i).b) → Fin (M i)

abbrev ExtraOutputs (W : RationalDMBC_K K) (n : ℕ) :=
  (i : Fin (K - 2)) → Fin n → Fin (W.extra i).b

abbrev Output (W : RationalDMBC_K K) :=
  Fin W.pair.b × Fin W.pair.c × ((i : Fin (K - 2)) → Fin (W.extra i).b)

/-- Canonical rational transition tensor at one use of the common input. -/
def transition (W : RationalDMBC_K K) (x : Fin W.pair.a) (o : W.Output) : ℚ :=
  W.pair.W_Y x o.1 * W.pair.W_Z x o.2.1 *
    ∏ i, (W.extra i).W_Y (Fin.cast (congrArg Prod.fst (congrFun W.dims i)).symm x) (o.2.2 i)

def SameMarginal {X Y Z : Type} [Fintype Y] [DecidableEq Z]
    (P Q : X → Y → ℚ) (f : Y → Z) : Prop :=
  ∀ x z, (∑ y, if f y = z then P x y else 0) = ∑ y, if f y = z then Q x y else 0

/-- Any statistic of one receiver's entire word has the same expectation. -/
private theorem SameMarginal.word {X Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z]
    {P Q : X → Y → ℚ} {f : Y → Z} (h : SameMarginal P Q f)
    {n : ℕ} (x : Fin n → X) (g : (Fin n → Z) → ℚ) :
    (∑ o : Fin n → Y, (∏ t, P (x t) (o t)) * g (f ∘ o)) =
      ∑ o : Fin n → Y, (∏ t, Q (x t) (o t)) * g (f ∘ o) := by
  have push (p : X → Y → ℚ) :
      (∑ o : Fin n → Y, (∏ t, p (x t) (o t)) * g (f ∘ o)) =
        ∑ v : Fin n → Z, (∏ t, ∑ y, if f y = v t then p (x t) y else 0) * g v := by
    have hs (v : Fin n → Z) := Fintype.prod_sum (fun t y => if f y = v t then p (x t) y else 0)
    simp only [hs, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_eq_single (f ∘ o)]
    · simp
    · intro v _ hv
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right (Ne.symm ht)), zero_mul]
    · simp
  rw [push P, push Q]
  simp only [h _ _]

/-- A full joint transition table with only the individual letter marginals fixed. -/
structure JointLaw (W : RationalDMBC_K K) where
  prob : Fin W.pair.a → W.Output → ℚ
  nonneg : ∀ x o, 0 ≤ prob x o
  sum_one : ∀ x, ∑ o, prob x o = 1
  left : SameMarginal prob W.transition Prod.fst
  right : SameMarginal prob W.transition (fun o => o.2.1)
  extra : ∀ i, SameMarginal prob W.transition (fun o => o.2.2 i)

theorem transition_pair (W : RationalDMBC_K K) (x y z) :
    (∑ v, W.transition x (y, z, v)) = W.pair.W_Y x y * W.pair.W_Z x z := by
  simp only [transition, ← Finset.mul_sum]
  rw [← Fintype.prod_sum]
  simp [K2.RationalDMBC.W_Y_sum_one]

theorem transition_left (W : RationalDMBC_K K) (x y) :
    (∑ o : W.Output, if o.1 = y then W.transition x o else 0) = W.pair.W_Y x y := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp [Fintype.sum_prod_type, transition_pair, ← Finset.mul_sum, K2.RationalDMBC.W_Z_sum_one]
  · intro y' _ h; simp [h]
  · simp

theorem transition_right (W : RationalDMBC_K K) (x z) :
    (∑ o : W.Output, if o.2.1 = z then W.transition x o else 0) = W.pair.W_Z x z := by
  have h (y) : (∑ v, if v.1 = z then W.transition x (y, v) else 0) =
      W.pair.W_Y x y * W.pair.W_Z x z := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp [transition_pair]
    · intro z' _ h; simp [h]
    · simp
  rw [Fintype.sum_prod_type]
  simp only [h, ← Finset.sum_mul, K2.RationalDMBC.W_Y_sum_one, one_mul]

private theorem marginal_pi {l : ℕ} {d : Fin l → ℕ} (p : (j : Fin l) → Fin (d j) → ℚ)
    (hp : ∀ j, ∑ u, p j u = 1) (i : Fin l) (w : Fin (d i)) :
    (∑ v : (j : Fin l) → Fin (d j), if v i = w then ∏ j, p j (v j) else 0) = p i w := by
  let g := Function.update p i (fun u => if u = w then p i u else 0)
  have hg (j) : (∑ u, g j u) = if i = j then p i w else 1 := by
    by_cases hj : j = i
    · subst j; simp [g]
    · simp [g, Function.update_of_ne hj, hp, Ne.symm hj]
  have hv (v : (j : Fin l) → Fin (d j)) :
      (if v i = w then ∏ j, p j (v j) else 0) = ∏ j, g j (v j) := by
    by_cases h : v i = w
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j; simp [g, h]
      · simp [g, Function.update_of_ne hj]
    · rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, h])]
  simp only [hv, ← Fintype.prod_sum, hg, Fintype.prod_ite_eq]

theorem transition_extra (W : RationalDMBC_K K) (x i w) :
    (∑ o, if o.2.2 i = w then W.transition x o else 0) =
      (W.extra i).W_Y (Fin.cast (congrArg Prod.fst (congrFun W.dims i)).symm x) w := by
  have h := marginal_pi (fun j => (W.extra j).W_Y
    (Fin.cast (congrArg Prod.fst (congrFun W.dims j)).symm x))
    (fun j => (W.extra j).W_Y_sum_one _) i w
  simp only [Fintype.sum_prod_type, transition, ← mul_ite_zero, ← Finset.mul_sum, h,
    ← Finset.sum_mul, K2.RationalDMBC.W_Z_sum_one, K2.RationalDMBC.W_Y_sum_one, one_mul, mul_one]

def marginalPair {Ω : Type} [Fintype Ω] {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (P : Fin a → Ω → ℚ) (h₀ : ∀ x o, 0 ≤ P x o) (h₁ : ∀ x, ∑ o, P x o = 1)
    (Y : Ω → Fin b) (Z : Ω → Fin c) : K2.RationalDMBC where
  a := a
  b := b
  c := c
  a_pos := ha
  b_pos := hb
  c_pos := hc
  W_Y x y := ∑ o, if Y o = y then P x o else 0
  W_Z x z := ∑ o, if Z o = z then P x o else 0
  W_Y_nonneg x y := Finset.sum_nonneg fun o _ => ite_nonneg (h₀ x o) le_rfl
  W_Z_nonneg x z := Finset.sum_nonneg fun o _ => ite_nonneg (h₀ x o) le_rfl
  W_Y_sum_one x := by rw [Finset.sum_comm]; simp [h₁]
  W_Z_sum_one x := by rw [Finset.sum_comm]; simp [h₁]

section

variable {a b c : ℕ} {d : Fin (K - 2) → ℕ} (hK : 2 ≤ K)
  (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : ∀ i, 0 < d i)
  (P : Fin a → Fin b × Fin c × ((i : Fin (K - 2)) → Fin (d i)) → ℚ)
  (h₀ : ∀ x o, 0 ≤ P x o) (h₁ : ∀ x, ∑ o, P x o = 1)

/-- Any stochastic rational tensor gives a channel; no conditional independence is required. -/
def ofJointTable : RationalDMBC_K K :=
  ⟨marginalPair ha hb hc P h₀ h₁ Prod.fst (fun o => o.2.1),
    fun i => marginalPair ha (hd i) Nat.one_pos P h₀ h₁ (fun o => o.2.2 i) (fun _ => 0), hK, rfl⟩

/-- The original, possibly correlated, table is a coupling of the extracted marginals. -/
def JointLaw.ofTable : JointLaw (ofJointTable hK ha hb hc hd P h₀ h₁) where
  prob := P
  nonneg := h₀
  sum_one := h₁
  left x y := (transition_left (ofJointTable hK ha hb hc hd P h₀ h₁) x y).symm
  right x z := (transition_right (ofJointTable hK ha hb hc hd P h₀ h₁) x z).symm
  extra i x w := (transition_extra (ofJointTable hK ha hb hc hd P h₀ h₁) x i w).symm

end

namespace JointLaw

variable {W : RationalDMBC_K K} {n A B : ℕ} {M : Fin (K - 2) → ℕ}

def product (W : RationalDMBC_K K) : JointLaw W where
  prob := W.transition
  nonneg x o := mul_nonneg (mul_nonneg (W.pair.W_Y_nonneg ..) (W.pair.W_Z_nonneg ..))
    (Finset.prod_nonneg fun i _ => (W.extra i).W_Y_nonneg ..)
  sum_one x := by
    simp [Fintype.sum_prod_type, transition_pair, ← Finset.mul_sum,
      K2.RationalDMBC.W_Y_sum_one, K2.RationalDMBC.W_Z_sum_one]
  left _ _ := rfl
  right _ _ := rfl
  extra _ _ _ := rfl

/-- A row-major index with one column per output tuple. The last K-2
coordinates are packed by the mixed-radix equivalence, including the empty tuple. -/
def index (W : RationalDMBC_K K) :
    (Fin W.pair.a × W.Output) ≃ Fin (W.pair.a * (W.pair.b * (W.pair.c * ∏ i, (W.extra i).b))) :=
  let zw := ((Equiv.refl (Fin W.pair.c)).prodCongr
    (finPiFinEquiv (n := fun i => (W.extra i).b))).trans finProdFinEquiv
  let yzw := ((Equiv.refl (Fin W.pair.b)).prodCongr zw).trans finProdFinEquiv
  ((Equiv.refl (Fin W.pair.a)).prodCongr yzw).trans finProdFinEquiv

/-- Only alphabet sizes and reduced joint probabilities, with no marginal tables. -/
def toRaw (J : JointLaw W) : Alphabets K × List (ℕ × ℕ) :=
  (W.alphabets, List.ofFn fun k =>
    let u := (index W).symm k
    K2.ratToPair (J.prob u.1 u.2))

theorem toRaw_entry (J : JointLaw W) (x o) :
    J.toRaw.2[(index W (x, o)).val]? = some (K2.ratToPair (J.prob x o)) := by
  simp only [toRaw, List.getElem?_ofFn, dite_eq_left (index W (x, o)).isLt,
    Fin.eta, Equiv.symm_apply_apply]

private theorem primrec_prod {α β ι : Type} [Primcodable α] [Primcodable β]
    [CommMonoid β] [Fintype ι] (hm : Primrec₂ (fun a b : β => a * b))
    {f : ι → α → β} (hf : ∀ i, Primrec (f i)) : Primrec (fun a => ∏ i, f i a) := by
  have h : Primrec (∏ i, f i) := Finset.prod_induction f Primrec
    (fun _ _ hg hh => hm.comp hg hh) (Primrec.const 1) (fun i _ => hf i)
  exact h.of_eq fun a => Fintype.prod_apply a f

private def lookup (l : List (ℕ × ℕ)) (d x y : ℕ) := l.getD (y + d * x) (0, 1)

private theorem lookup_spec {a b : ℕ} (T : Fin a → Fin b → ℚ) (x : Fin a) (y : Fin b) :
    lookup (List.ofFn fun k : Fin (a * b) =>
      let u := finProdFinEquiv.symm k
      K2.ratToPair (T u.1 u.2)) b x y = K2.ratToPair (T x y) := by
  have h : y.val + b * x.val < a * b := (finProdFinEquiv (x, y)).isLt
  unfold lookup
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h), List.getElem_ofFn]
  change K2.ratToPair (T (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1
    (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem primrec_lookup {α : Type} [Primcodable α] {l : α → List (ℕ × ℕ)}
    {d x y : α → ℕ} (hl : Primrec l) (hd : Primrec d) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => lookup (l a) (d a) (x a) (y a) :=
  (Primrec.list_getD (0, 1)).comp hl (Primrec.nat_add.comp hy (Primrec.nat_mul.comp hd hx))

private theorem reduce_product {ι : Type} [Fintype ι] {p q : ℚ} {r : ι → ℚ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : ∀ i, 0 ≤ r i) :
    K2.reduceFrac (K2.ratToPair p * K2.ratToPair q * ∏ i, K2.ratToPair (r i)) =
      K2.ratToPair (p * q * ∏ i, r i) := by
  have norm (s : ℕ × ℕ) (hd : 0 < s.2) :
      K2.reduceFrac s = K2.ratToPair ((s.1 : ℚ) / s.2) := K2.reduceFrac_eq_ratToPair _ _ hd
  have div_eq (s : ℚ) (hs : 0 ≤ s) : ((K2.ratToPair s).1 : ℚ) / (K2.ratToPair s).2 = s := by
    obtain ⟨hd, hc⟩ := K2.ratToPair_valid s hs
    rw [← K2.pairToRat_eq_div _ hd hc, K2.pairToRat_ratToPair _ hs]
  rw [norm]
  · simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Nat.cast_mul,
      Nat.cast_prod, ← div_mul_div_comm, ← Finset.prod_div_distrib, div_eq p hp, div_eq q hq]
    exact congrArg (fun t => K2.ratToPair (p * q * t))
      (Finset.prod_congr rfl fun i _ => div_eq _ (hr i))
  · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_prod]
    exact mul_pos (mul_pos p.den_pos q.den_pos) (Finset.prod_pos fun i _ => (r i).den_pos)

set_option maxHeartbeats 600000 in
open Primrec in
/-- Print the entire product tensor uniformly in the alphabet sizes. Division
and remainder recover the coordinates of `index.symm`; the single reduction
at the end normalizes the product of all K numerator/denominator pairs. -/
theorem primrec_product_raw : Primrec (fun W : RationalDMBC_K K => (product W).toRaw) := by
  have hp : Primrec (fun W : RationalDMBC_K K => W.pair) := fst.comp primrec_tables
  have he (i : Fin (K - 2)) : Primrec (fun W : RationalDMBC_K K => W.extra i) :=
    fin_app.comp (snd.comp primrec_tables) (const i)
  have hd i := primrec_b.comp (he i)
  have hw := primrec_prod nat_mul hd
  have hzw := nat_mul.comp (primrec_c.comp hp) hw
  have hyzw := nat_mul.comp (primrec_b.comp hp) hzw
  have hlen := nat_mul.comp (primrec_a.comp hp) hyzw
  have hx := nat_div.comp snd (hyzw.comp fst)
  have hyzw' := nat_mod.comp snd (hyzw.comp fst)
  have hy := nat_div.comp hyzw' (hzw.comp fst)
  have hzw' := nat_mod.comp hyzw' (hzw.comp fst)
  have hz := nat_div.comp hzw' (hw.comp fst)
  have hw' := nat_mod.comp hzw' (hw.comp fst)
  have digit (i : Fin (K - 2)) :=
    nat_mod.comp (nat_div.comp hw' ((primrec_prod nat_mul
      (fun j : Fin i.val => hd (Fin.castLE i.isLt.le j))).comp fst)) ((hd i).comp fst)
  have rows := snd.comp (snd.comp (snd.comp K2.RationalDMBC.primrec_toRaw))
  have hY {g : RationalDMBC_K K → K2.RationalDMBC} (hg : Primrec g)
      {j : RationalDMBC_K K × ℕ → ℕ} (hj : Primrec j) :=
    primrec_lookup (fst.comp (rows.comp (hg.comp fst))) ((primrec_b.comp hg).comp fst) hx hj
  have hZ := primrec_lookup (snd.comp (rows.comp (hp.comp fst)))
    ((primrec_c.comp hp).comp fst) hx hz
  have mul : Primrec₂ (fun a b : ℕ × ℕ => a * b) :=
    (nat_mul.comp (fst.comp fst) (fst.comp snd)).pair
      (nat_mul.comp (snd.comp fst) (snd.comp snd))
  have hentry := K2.primrec_reduceFrac.comp (mul.comp (mul.comp (hY hp hy) hZ)
    (primrec_prod mul fun i => hY (he i) (digit i)))
  refine (primrec_alphabets.pair (list_map (list_range.comp hlen) hentry.to₂)).of_eq fun W => ?_
  refine Prod.ext rfl (List.ext_getElem (by simp [toRaw]) ?_)
  intro i _ hi
  simp only [toRaw, List.length_ofFn] at hi
  let u := (index W).symm ⟨i, hi⟩
  simp only [toRaw, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  change K2.reduceFrac (lookup W.pair.toRaw.2.2.2.1 W.pair.b u.1 u.2.1 *
    lookup W.pair.toRaw.2.2.2.2 W.pair.c u.1 u.2.2.1 *
    ∏ j, lookup (W.extra j).toRaw.2.2.2.1 (W.extra j).b
      (Fin.cast (congrArg Prod.fst (congrFun W.dims j)).symm u.1) (u.2.2.2 j)) =
    K2.ratToPair (W.transition u.1 u.2)
  simp only [K2.RationalDMBC.toRaw, lookup_spec, transition]
  exact reduce_product (W.pair.W_Y_nonneg ..) (W.pair.W_Z_nonneg ..)
    (fun j => (W.extra j).W_Y_nonneg ..)

def failure (J : JointLaw W) (C : Code W n A B M) (a : Fin A) (b : Fin B)
    (m : Messages M) : ℚ :=
  ∑ o : Fin n → W.Output, (∏ t, J.prob (C.enc a b m t) (o t)) *
    if (C.decY (fun t => (o t).1) = a ∧ C.decZ (fun t => (o t).2.1) = b) ∧
      (fun i => C.dec i (fun t => (o t).2.2 i)) = m then 0 else 1

def error (J : JointLaw W) (C : Code W n A B M) : ℚ :=
  (Fintype.card (Messages M) : ℚ)⁻¹ * ∑ m, ((A * B : ℕ) : ℚ)⁻¹ * ∑ a, ∑ b, J.failure C a b m

private lemma union_le {ι Ω : Type} [Fintype ι] [Fintype Ω] (p q : Ω → ℚ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ o, 0 ≤ q o) (s : Ω → Prop) [DecidablePred s]
    (g : ι → Ω → Bool) (hs : ∀ o, s o ↔ ∀ i, g i o = true)
    (hm : ∀ i, (∑ o, p o * (if g i o then 0 else 1)) =
      ∑ o, q o * (if g i o then 0 else 1)) :
    (∑ o, p o * (if s o then 0 else 1)) ≤
      Fintype.card ι * ∑ o, q o * (if s o then 0 else 1) := by
  calc
    _ ≤ ∑ o, ∑ i, p o * (if g i o then 0 else 1) := by
      refine Finset.sum_le_sum fun o _ => ?_
      have h₀ (i) (_ : i ∈ (Finset.univ : Finset ι)) :
          0 ≤ p o * (if g i o then 0 else 1) := mul_nonneg (hp o) (ite_nonneg le_rfl zero_le_one)
      by_cases h : s o
      · rw [ite_eq_left h, mul_zero]; exact Finset.sum_nonneg h₀
      · obtain ⟨i, hi⟩ := not_forall.mp (mt (hs o).mpr h)
        simpa only [ite_eq_right h, ite_eq_right hi] using Finset.single_le_sum h₀ (Finset.mem_univ i)
    _ = ∑ i, ∑ o, q o * (if g i o then 0 else 1) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => hm i
    _ ≤ ∑ _ : ι, ∑ o, q o * (if s o then 0 else 1) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left ?_ (hq o)
      by_cases h : s o
      · rw [ite_eq_left h, ite_eq_left ((hs o).mp h i)]
      · rw [ite_eq_right h]; split <;> simp
    _ = _ := by simp

/-- For a fixed message tuple, the K individual error probabilities agree.
The union bound therefore costs a factor of at most K in either direction. -/
theorem failure_le (J L : JointLaw W) (C : Code W n A B M) (a : Fin A) (b : Fin B)
    (m : Messages M) : J.failure C a b m ≤ K * L.failure C a b m := by
  let good : Unit ⊕ Unit ⊕ Fin (K - 2) → (Fin n → W.Output) → Bool
    | .inl _, o => decide (C.decY (fun t => (o t).1) = a)
    | .inr (.inl _), o => decide (C.decZ (fun t => (o t).2.1) = b)
    | .inr (.inr i), o => decide (C.dec i (fun t => (o t).2.2 i) = m i)
  have hcard : Fintype.card (Unit ⊕ Unit ⊕ Fin (K - 2)) = K := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have := W.two_le
    omega
  have localEq {Z : Type} [Fintype Z] [DecidableEq Z] (f : W.Output → Z)
      (hj : SameMarginal J.prob W.transition f) (hl : SameMarginal L.prob W.transition f)
      (g : (Fin n → Z) → ℚ) := (hj.word (C.enc a b m) g).trans (hl.word (C.enc a b m) g).symm
  unfold failure
  conv_rhs => lhs; rw [← hcard]
  refine union_le _ _ (fun _ => Finset.prod_nonneg fun _ _ => J.nonneg ..)
    (fun _ => Finset.prod_nonneg fun _ _ => L.nonneg ..) _ good ?_ ?_
  · intro o
    simp [good, funext_iff, and_assoc]
  · rintro (_ | _ | i)
    · exact localEq _ J.left L.left (fun y => if decide (C.decY y = a) then 0 else 1)
    · exact localEq _ J.right L.right (fun z => if decide (C.decZ z = b) then 0 else 1)
    · exact localEq _ (J.extra i) (L.extra i) (fun w => if decide (C.dec i w = m i) then 0 else 1)

theorem error_le (J L : JointLaw W) (C : Code W n A B M) :
    J.error C ≤ K * L.error C := by
  rw [error, error, mul_left_comm (K : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_left_comm (K : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => J.failure_le L C a b m

end JointLaw

/-- Exact error from finite rational entries, without a real-number oracle. -/
def Code.avgJointErrorRat {W : RationalDMBC_K K} {n A B : ℕ} {M : Fin (K - 2) → ℕ}
    (C : Code W n A B M) : ℚ := (JointLaw.product W).error C

noncomputable section

def extraBlockProb (W : RationalDMBC_K K) {n : ℕ} (x : Fin n → Fin W.pair.a)
    (i : Fin (K - 2)) (w : Fin n → Fin (W.extra i).b) : ℝ :=
  (W.extra i).blockProbY (fun j => Fin.cast (congrArg Prod.fst (congrFun W.dims i)).symm (x j)) w

/-- Joint word law given the single transmitted word, before any decoding. -/
def blockProb (W : RationalDMBC_K K) {n : ℕ} (x : Fin n → Fin W.pair.a)
    (y : Fin n → Fin W.pair.b) (z : Fin n → Fin W.pair.c) (w : W.ExtraOutputs n) : ℝ :=
  W.pair.blockProbJoint x y z * ∏ i, W.extraBlockProb x i (w i)

theorem blockProb_eq_prod (W : RationalDMBC_K K) {n : ℕ} (x : Fin n → Fin W.pair.a) (y z w) :
    W.blockProb x y z w =
      ((∏ t, W.transition (x t) (y t, z t, fun i => w i t) : ℚ) : ℝ) := by
  simp only [blockProb, transition, extraBlockProb, K2.RationalDMBC.blockProbJoint_eq_mul,
    K2.RationalDMBC.blockProbY, K2.RationalDMBC.blockProbZ, K2.RationalDMBC.probY,
    K2.RationalDMBC.probZ, Rat.cast_prod, Rat.cast_mul, Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

theorem blockProb_nonneg (W : RationalDMBC_K K) {n : ℕ} (x : Fin n → Fin W.pair.a) (y z w) :
    0 ≤ W.blockProb x y z w := by
  rw [blockProb, K2.RationalDMBC.blockProbJoint_eq_mul]
  exact mul_nonneg (mul_nonneg (W.pair.blockProbY_nonneg ..) (W.pair.blockProbZ_nonneg ..))
    (Finset.prod_nonneg fun i _ => (W.extra i).blockProbY_nonneg ..)

theorem sum_blockProb (W : RationalDMBC_K K) {n : ℕ} (x : Fin n → Fin W.pair.a) :
    ∑ y, ∑ z, ∑ w, W.blockProb x y z w = 1 := by
  have ht : (∑ w : W.ExtraOutputs n, ∏ i, W.extraBlockProb x i (w i)) = 1 := by
    rw [← Fintype.prod_sum (W.extraBlockProb x)]
    simp [extraBlockProb, K2.RationalDMBC.sum_blockProbY]
  simp only [blockProb, K2.RationalDMBC.blockProbJoint_eq_mul, ← Finset.mul_sum, ht, mul_one,
    K2.RationalDMBC.sum_blockProbZ, K2.RationalDMBC.sum_blockProbY]

namespace Code

variable {W : RationalDMBC_K K} {n A B : ℕ} {M : Fin (K - 2) → ℕ}

def slice (C : Code W n A B M) (m : Messages M) : K2.Code W.pair n A B :=
  ⟨fun a b => C.enc a b m, C.decY, C.decZ⟩

/-- Probability that all extra receivers decode correctly conditional on
the transmitted word. Each word law is the product over the n channel uses. -/
def extraSuccess (C : Code W n A B M) (a : Fin A) (b : Fin B) (m : Messages M) : ℝ :=
  ∑ y : W.ExtraOutputs n,
    if (fun i => C.dec i (y i)) = m then
      ∏ i, W.extraBlockProb (C.enc a b m) i (y i)
    else 0

/-- Uniform average of the probability of simultaneous correct decoding.
All K outputs are conditionally independent given the same codeword. -/
def avgJointSuccess (C : Code W n A B M) : ℝ :=
  (Fintype.card (Messages M) : ℝ)⁻¹ * ∑ m : Messages M,
    ((A * B : ℕ) : ℝ)⁻¹ * ∑ a : Fin A, ∑ b : Fin B,
      (C.slice m).jointSuccessProb a b * C.extraSuccess a b m

def avgJointError (C : Code W n A B M) : ℝ := 1 - C.avgJointSuccess

/-- All local decoders must be correct on every output tuple in the support. -/
def ZeroError (C : Code W n A B M) : Prop :=
  ∀ a b m y z w, 0 < W.blockProb (C.enc a b m) y z w →
    (C.decY y = a ∧ C.decZ z = b) ∧ (fun i => C.dec i (w i)) = m

/-- Mass of output tuples on which at least one local decoder is wrong. -/
def failureProb (C : Code W n A B M) (a : Fin A) (b : Fin B) (m : Messages M) : ℝ :=
  ∑ y, ∑ z, ∑ w : W.ExtraOutputs n,
    if (C.decY y = a ∧ C.decZ z = b) ∧ (fun i => C.dec i (w i)) = m then 0
    else W.blockProb (C.enc a b m) y z w

theorem failureProb_eq (C : Code W n A B M) (a : Fin A) (b : Fin B) (m : Messages M) :
    C.failureProb a b m = 1 - (C.slice m).jointSuccessProb a b * C.extraSuccess a b m := by
  rw [← W.sum_blockProb (C.enc a b m)]
  simp only [failureProb, K2.Code.jointSuccessProb, slice, extraSuccess, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun w _ => ?_
  by_cases hp : C.decY y = a ∧ C.decZ z = b <;>
    by_cases hq : (fun i => C.dec i (w i)) = m <;> simp [hp, hq, blockProb]

private lemma counts_pos (C : Code W n A B M) :
    0 < (A : ℝ) * B ∧ 0 < (Fintype.card (Messages M) : ℝ) := by
  have ha : 0 < A := Nat.zero_lt_of_lt (C.decY fun _ => ⟨0, W.pair.b_pos⟩).isLt
  have hb : 0 < B := Nat.zero_lt_of_lt (C.decZ fun _ => ⟨0, W.pair.c_pos⟩).isLt
  exact ⟨by positivity, Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
    ⟨fun i => C.dec i (fun _ => ⟨0, (W.extra i).b_pos⟩)⟩)⟩

/-- The factored success formula gives the uniform average of actual joint failures. -/
theorem avgJointError_eq (C : Code W n A B M) :
    C.avgJointError = (Fintype.card (Messages M) : ℝ)⁻¹ * ∑ m : Messages M,
      ((A * B : ℕ) : ℝ)⁻¹ * ∑ a : Fin A, ∑ b : Fin B, C.failureProb a b m := by
  obtain ⟨hab, hm⟩ := C.counts_pos
  simp only [avgJointError, avgJointSuccess, failureProb_eq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
    mul_sub, inv_mul_cancel₀ hab.ne', inv_mul_cancel₀ hm.ne']

theorem cast_avgJointErrorRat (C : Code W n A B M) :
    (C.avgJointErrorRat : ℝ) = C.avgJointError := by
  let e : ((Fin n → Fin W.pair.b) × (Fin n → Fin W.pair.c) × W.ExtraOutputs n) ≃
      (Fin n → W.Output) :=
    ⟨fun o t => (o.1 t, o.2.1 t, fun i => o.2.2 i t),
      fun o => (fun t => (o t).1, fun t => (o t).2.1, fun i t => (o t).2.2 i),
      fun _ => rfl, fun _ => rfl⟩
  simp only [avgJointErrorRat, JointLaw.error, JointLaw.failure, ← Equiv.sum_comp e,
    Fintype.sum_prod_type, e, Equiv.coe_fn_mk, JointLaw.product, mul_ite, mul_zero, mul_one,
    avgJointError_eq, failureProb, blockProb_eq_prod,
    Rat.cast_inv, Rat.cast_natCast, Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℝ)),
    Rat.cast_zero]

theorem zeroError_iff_avgJointError_zero (C : Code W n A B M) :
    C.ZeroError ↔ C.avgJointError = 0 := by
  obtain ⟨hab, hm⟩ := C.counts_pos
  rw [avgJointError_eq, ← Finset.mul_sum, mul_eq_zero, inv_eq_zero, or_iff_right hm.ne',
    mul_eq_zero, inv_eq_zero, Nat.cast_mul, or_iff_right hab.ne']
  simp only [failureProb, ← Fintype.sum_prod_type']
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, Prod.forall]
    constructor
    · intro h m a b y z w
      split
      · rfl
      · rename_i hbad
        exact (not_lt.mp (mt (h a b m y z w) hbad)).antisymm (W.blockProb_nonneg ..)
    · intro h a b m y z w hp
      by_contra hbad
      exact hp.ne' (by simpa only [ite_eq_right hbad] using h m a b y z w)
  · intro i _
    split <;> [exact le_rfl; exact W.blockProb_nonneg ..]

instance (C : Code W n A B M) : Decidable C.ZeroError :=
  decidable_of_iff (C.avgJointErrorRat = 0) (by
    rw [C.zeroError_iff_avgJointError_zero, ← C.cast_avgJointErrorRat, Rat.cast_eq_zero])

private lemma count_success {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (E : I → X) (D : Y → I) (P : X → Y → ℝ) (h₀ : ∀ x y, 0 ≤ P x y)
    (h₁ : ∀ x, ∑ y, P x y = 1) :
    (∑ m, ∑ y, if D y = m then P (E m) y else 0) ≤ (Fintype.card X : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, P (E (D y)) y := by simp
    _ ≤ ∑ y, ∑ x, P x y := Finset.sum_le_sum fun y _ =>
      Finset.single_le_sum (fun x _ => h₀ x y) (Finset.mem_univ _)
    _ = _ := by rw [Finset.sum_comm]; simp [h₁]

/-- Even the joint decoder obtained by collecting all K decisions can
successfully distinguish at most the number of transmitted words in total mass. -/
theorem success_mass_le (C : Code W n A B M) :
    C.avgJointSuccess * ((A : ℝ) * B * Fintype.card (Messages M)) ≤ (W.pair.a : ℝ) ^ n := by
  obtain ⟨hab, hm⟩ := C.counts_pos
  have h := count_success (fun p : Messages M × Fin A × Fin B => C.enc p.2.1 p.2.2 p.1)
    (fun o : (Fin n → Fin W.pair.b) × (Fin n → Fin W.pair.c) × W.ExtraOutputs n =>
      (fun i => C.dec i (o.2.2 i), C.decY o.1, C.decZ o.2.1))
    (fun x o => W.blockProb x o.1 o.2.1 o.2.2) (fun _ _ => W.blockProb_nonneg ..)
    (fun x => by simp only [Fintype.sum_prod_type]; exact W.sum_blockProb x)
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] at h
  rw [avgJointSuccess, ← Finset.mul_sum, Nat.cast_mul, ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_div, div_mul_cancel₀ _ (mul_pos hab hm).ne']
  refine le_of_eq_of_le ?_ h
  simp only [K2.Code.jointSuccessProb, slice, extraSuccess, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hp : C.decY y = a ∧ C.decZ z = b <;>
    by_cases hq : (fun i => C.dec i (w i)) = m <;> simp [hp, hq, blockProb]

variable {hK : 2 ≤ K} {V : K2.RationalDMBC}

def guess (C : Code (pad hK V) n A B M) : Messages M :=
  fun i => C.dec i (fun _ => (0 : Fin 1))

lemma extraSuccess_pad (C : Code (pad hK V) n A B M) (a : Fin A) (b : Fin B)
    (m : Messages M) :
    C.extraSuccess a b m = if C.guess = m then 1 else 0 := by
  unfold extraSuccess
  let _ : Unique ((i : Fin (K - 2)) → Fin n → Fin ((pad hK V).extra i).b) :=
    inferInstanceAs (Unique (Fin (K - 2) → Fin n → Fin 1))
  rw [Fintype.sum_unique]
  simp [pad, silent, extraBlockProb, K2.RationalDMBC.blockProbY, K2.RationalDMBC.probY]
  rfl

/-- A silent decoder can guess just one message tuple. The exact success
probability is that of the corresponding two-user slice divided by the
number of extra tuples, even when the encoder uses every message. -/
theorem avgJointSuccess_pad (C : Code (pad hK V) n A B M) :
    C.avgJointSuccess =
      (Fintype.card (Messages M) : ℝ)⁻¹ * (C.slice C.guess).avgJointSuccess := by
  classical
  unfold avgJointSuccess
  rw [Finset.sum_eq_single C.guess]
  · simp [extraSuccess_pad, K2.Code.avgJointSuccess]
  · intro m _ hm
    simp [extraSuccess_pad, Ne.symm hm]
  · simp

theorem small_error (C : Code (pad hK V) n A B M) (he : C.avgJointError ≤ 1 / 4) :
    (∀ i, M i = 1) ∧ (C.slice C.guess).avgJointError = C.avgJointError := by
  have hp : 0 < Fintype.card (Messages M) := Fintype.card_pos_iff.mpr ⟨C.guess⟩
  have hc : Fintype.card (Messages M) = 1 := by
    rw [avgJointError, avgJointSuccess_pad, ← div_eq_inv_mul] at he
    have h : (3 / 4 : ℝ) * Fintype.card (Messages M) ≤ (C.slice C.guess).avgJointSuccess :=
      (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (by linarith)
    by_contra hne
    have h₂ : 2 ≤ Fintype.card (Messages M) := by omega
    have h₂' : (2 : ℝ) ≤ Fintype.card (Messages M) := by exact_mod_cast h₂
    linarith [(C.slice C.guess).avgJointSuccess_le_one]
  constructor
  · intro i
    have hs : Function.Surjective (fun m : Messages M => m i) :=
      fun x => ⟨Function.update C.guess i x, by simp⟩
    have hl := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin, hc] at hl
    have := (C.guess i).isLt
    omega
  · simp [avgJointError, K2.Code.avgJointError, avgJointSuccess_pad, hc]

def extend (hK : 2 ≤ K) (C : K2.Code V n A B) : Code (pad hK V) n A B (fun _ => 1) where
  enc a b _ := C.enc a b
  decY := C.decY
  decZ := C.decZ
  dec _ _ := 0

lemma avgJointError_extend (hK : 2 ≤ K) (C : K2.Code V n A B) :
    (extend hK C).avgJointError = C.avgJointError := by
  rw [avgJointError, avgJointSuccess_pad, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
  rfl

end Code

/-- All sufficiently large blocklengths, with vanishing joint average
error and vanishing slack in each of the K rates (in bits per use). -/
def InCapacityRegion (W : RationalDMBC_K K) (R : Rates K) : Prop :=
  0 ≤ R.1.1 ∧ 0 ≤ R.1.2 ∧ (∀ i, 0 ≤ R.2 i) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ (A B : ℕ) (M : Fin (K - 2) → ℕ) (C : Code W n A B M),
      0 < A ∧ 0 < B ∧ (∀ i, 0 < M i) ∧
      R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
      (∀ i, R.2 i - ε ≤ Real.logb 2 (M i) / n) ∧ C.avgJointError ≤ ε

def CapacityRegion (W : RationalDMBC_K K) : Set (Rates K) := {R | W.InCapacityRegion R}

def SumCapacity (W : RationalDMBC_K K) : ℝ :=
  sSup {s : ℝ | ∃ R : Rates K, W.InCapacityRegion R ∧ s = R.1.1 + R.1.2 + ∑ i, R.2 i}

/-- The marginal input convention loses no generality for vanishing joint error. -/
theorem inCapacityRegion_iff_joint {W : RationalDMBC_K K} (J : JointLaw W) (R : Rates K) :
    W.InCapacityRegion R ↔
      0 ≤ R.1.1 ∧ 0 ≤ R.1.2 ∧ (∀ i, 0 ≤ R.2 i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∃ (A B : ℕ) (M : Fin (K - 2) → ℕ) (C : Code W n A B M),
          0 < A ∧ 0 < B ∧ (∀ i, 0 < M i) ∧
          R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
          (∀ i, R.2 i - ε ≤ Real.logb 2 (M i) / n) ∧ (J.error C : ℝ) ≤ ε := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := W.two_le; omega)
  have hpos : (0 : ℝ) < K := zero_lt_one.trans_le hK
  constructor
  all_goals
    rintro ⟨ha, hb, hm, h⟩
    refine ⟨ha, hb, hm, fun ε hε => ?_⟩
    have hδ := div_le_self hε.le hK
    obtain ⟨N, hN⟩ := h (ε / K) (div_pos hε hpos)
    refine ⟨N, fun n hn hp => ?_⟩
    obtain ⟨A, B, M, C, hA, hB, hM, ra, rb, rm, he⟩ := hN n hn hp
    refine ⟨A, B, M, C, hA, hB, hM, (sub_le_sub_left hδ _).trans ra,
      (sub_le_sub_left hδ _).trans rb, fun i => (sub_le_sub_left hδ _).trans (rm i), ?_⟩
    have bound (P Q : JointLaw W) : (P.error C : ℝ) ≤ K * (Q.error C : ℝ) := by
      exact_mod_cast P.error_le Q C
  · rw [← C.cast_avgJointErrorRat, Code.avgJointErrorRat] at he
    exact (bound J _).trans (by rw [mul_comm]; exact (le_div_iff₀ hpos).mp he)
  · rw [← C.cast_avgJointErrorRat, Code.avgJointErrorRat]
    exact (bound _ J).trans (by rw [mul_comm]; exact (le_div_iff₀ hpos).mp he)

theorem zero_mem_capacityRegion (W : RationalDMBC_K K) : W.InCapacityRegion 0 := by
  refine ⟨le_rfl, le_rfl, fun _ => le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : Code W n 1 1 (fun _ => 1) :=
    ⟨fun _ _ _ _ => ⟨0, W.pair.a_pos⟩, fun _ => 0, fun _ => 0, fun _ _ => 0⟩
  have hc : C.ZeroError := fun _ _ _ _ _ _ _ =>
    ⟨⟨Subsingleton.elim .., Subsingleton.elim ..⟩, Subsingleton.elim ..⟩
  exact ⟨1, 1, fun _ => 1, C, Nat.one_pos, Nat.one_pos, fun _ => Nat.one_pos,
    by simp [hε.le], by simp [hε.le], by simp [hε.le],
    (C.zeroError_iff_avgJointError_zero.mp hc).le.trans hε.le⟩

/-- The input alphabet bounds the sum rate even with all K messages active. -/
theorem sumRate_le {W : RationalDMBC_K K} {R : Rates K} (hR : W.InCapacityRegion R) :
    R.1.1 + R.1.2 + ∑ i, R.2 i ≤ Real.logb 2 W.pair.a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min (ε / (((K - 2 : ℕ) : ℝ) + 3)) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := hR.2.2.2 δ hd
  obtain ⟨l, hl⟩ := exists_nat_gt (1 / δ)
  let n := N + l + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨A, B, M, C, hA, hB, hM, rA, rB, rM, he⟩ := hN n (by omega) hn
  obtain ⟨hab, hm⟩ := C.counts_pos
  let D := (A : ℝ) * B * Fintype.card (Messages M)
  have hD : 0 < D := mul_pos hab hm
  have hvol : D ≤ 2 * (W.pair.a : ℝ) ^ n := by
    have hs : 1 / 2 ≤ C.avgJointSuccess := by
      have : 1 - C.avgJointSuccess ≤ 1 / 2 := he.trans (min_le_right _ _)
      linarith
    have hv : C.avgJointSuccess * D ≤ (W.pair.a : ℝ) ^ n := C.success_mass_le
    linarith only [hv, mul_le_mul_of_nonneg_right hs hD.le]
  have hu : Real.logb 2 D / n ≤ Real.logb 2 W.pair.a + δ := by
    have h₂ : (1 : ℝ) < 2 := by norm_num
    have hlog := Real.logb_le_logb_of_le h₂ hD hvol
    rw [Real.logb_mul (by norm_num) (pow_ne_zero n (Nat.cast_ne_zero.mpr W.pair.a_pos.ne')),
      Real.logb_self_eq_one h₂, Real.logb_pow] at hlog
    have ht : 1 / δ < (n : ℝ) := hl.trans_le (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ hn']
    linarith only [hlog, (div_lt_iff₀ hd).mp ht]
  have hlog : Real.logb 2 D =
      Real.logb 2 A + Real.logb 2 B + ∑ i, Real.logb 2 (M i) := by
    unfold D
    rw [Real.logb_mul hab.ne' hm.ne',
      Real.logb_mul (Nat.cast_ne_zero.mpr hA.ne') (Nat.cast_ne_zero.mpr hB.ne')]
    simp only [Messages, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    rw [Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.mpr (hM i).ne']
  have hr := add_le_add (add_le_add rA rB) (Finset.sum_le_sum (s := Finset.univ) fun i _ => rM i)
  rw [← Finset.sum_div, ← add_div, ← add_div, ← hlog, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hδ : δ * (((K - 2 : ℕ) : ℝ) + 3) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  linarith only [hr.trans hu, hδ]

theorem isLUB_sumCapacity (W : RationalDMBC_K K) :
    IsLUB {s : ℝ | ∃ R ∈ W.CapacityRegion, s = R.1.1 + R.1.2 + ∑ i, R.2 i} W.SumCapacity := by
  refine isLUB_csSup ⟨0, 0, W.zero_mem_capacityRegion, by simp⟩ ⟨Real.logb 2 W.pair.a, ?_⟩
  rintro s ⟨R, hR, rfl⟩
  exact sumRate_le hR

/-- The silent-receiver converse applies to every sufficiently good code,
not just codes in which the joint encoder ignores the extra messages. -/
theorem inCapacityRegion_pad_iff (hK : 2 ≤ K) (V : K2.RationalDMBC) (R : Rates K) :
    (pad hK V).InCapacityRegion R ↔ K2.InCapacityRegion V R.1 ∧ R.2 = 0 := by
  constructor
  · rintro ⟨hy, hz, ht, h⟩
    have small (ε : ℝ) (hε : 0 < ε) :
        ∃ N : ℕ, ∀ n ≥ N, 0 < n →
          (∃ (A B : ℕ) (C : K2.Code V n A B), 0 < A ∧ 0 < B ∧
            R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
            C.avgJointError ≤ ε) ∧ (∀ i, R.2 i ≤ ε) := by
      obtain ⟨N, hN⟩ := h (min ε (1 / 4)) (lt_min hε (by norm_num))
      refine ⟨N, fun n hn hn' => ?_⟩
      obtain ⟨A, B, M, C, hA, hB, _, hr, hs, hu, he⟩ := hN n hn hn'
      obtain ⟨hM, herr⟩ := C.small_error (he.trans (min_le_right _ _))
      have hle : min ε (1 / 4) ≤ ε := min_le_left _ _
      refine ⟨⟨A, B, C.slice C.guess, hA, hB,
        (sub_le_sub_left hle _).trans hr, (sub_le_sub_left hle _).trans hs,
        herr.le.trans (he.trans hle)⟩, fun i => ?_⟩
      have hi := hu i
      rw [hM i, Nat.cast_one, Real.logb_one, zero_div] at hi
      exact (sub_nonpos.mp hi).trans hle
    refine ⟨⟨hy, hz, fun ε hε => ?_⟩, funext fun i => le_antisymm ?_ (ht i)⟩
    · obtain ⟨N, hN⟩ := small ε hε
      exact ⟨N, fun n hn hn' => (hN n hn hn').1⟩
    · change R.2 i ≤ 0
      by_contra! hi
      obtain ⟨N, hN⟩ := small (R.2 i / 2) (half_pos hi)
      exact (not_le.mpr (half_lt_self hi)) ((hN (N + 1) (Nat.le_succ _) (Nat.succ_pos _)).2 i)
  · rintro ⟨⟨hy, hz, h⟩, ht⟩
    refine ⟨hy, hz, by simp [ht], fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn hn' => ?_⟩
    obtain ⟨A, B, C, hA, hB, hr, hs, he⟩ := hN n hn hn'
    exact ⟨A, B, fun _ => 1, Code.extend hK C, hA, hB, fun _ => Nat.one_pos, hr, hs,
      by simp [ht, hε.le], by rwa [Code.avgJointError_extend]⟩

theorem capacityRegion_pad (hK : 2 ≤ K) (V : K2.RationalDMBC) :
    (pad hK V).CapacityRegion = (fun r => (r, 0)) '' K2.CapacityRegion V := by
  ext R
  change (pad hK V).InCapacityRegion R ↔ _
  rw [inCapacityRegion_pad_iff]
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨R.1, h, Prod.ext rfl h0.symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, rfl⟩

theorem sumCapacity_pad (hK : 2 ≤ K) (V : K2.RationalDMBC) :
    (pad hK V).SumCapacity = K2.SumCapacity V := by
  unfold SumCapacity K2.SumCapacity
  congr 1
  ext s
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨hr, h0⟩ := (inCapacityRegion_pad_iff hK V R).mp hR
    exact ⟨R.1, hr, by simp [h0]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(r, 0), (inCapacityRegion_pad_iff hK V _).mpr ⟨hr, rfl⟩, by simp⟩

abbrev RatPoint (K : ℕ) := (K2.RatRep × K2.RatRep) × (Fin (K - 2) → K2.RatRep)

def Close (R : Rates K) (p : RatPoint K) (ε : ℝ) : Prop :=
  |R.1.1 - p.1.1.toReal| ≤ ε ∧ |R.1.2 - p.1.2.toReal| ≤ ε ∧
    ∀ i, |R.2 i - (p.2 i).toReal| ≤ ε

/-- Two-sided Hausdorff approximation in the coordinatewise maximum norm. -/
def ApproximatesCapacityRegion (W : RationalDMBC_K K) (L : List (RatPoint K)) (ε : ℝ) : Prop :=
  (∀ R, W.InCapacityRegion R → ∃ p ∈ L, Close R p ε) ∧
  (∀ p ∈ L, ∃ R, W.InCapacityRegion R ∧ Close R p ε)

def SumCapacityUncomputable (K : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalDMBC_K K → K2.RatRep,
    Computable f ∧ ∀ W : RationalDMBC_K K, |(f W).toReal - W.SumCapacity| ≤ ε

def CapacityRegionUncomputable (K : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalDMBC_K K → List (RatPoint K),
    Computable f ∧ ∀ W : RationalDMBC_K K, W.ApproximatesCapacityRegion (f W) ε

/-- Each generated program must halt on every valid table of the specified
input and K output sizes. By `encode_eq` its input is the raw rational table;
its result encodes a finite list of rational K-tuples. -/
def NoComputableAlphabetAlgorithmFamily (K : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : Alphabets K → Nat.Partrec.Code,
    Computable gen ∧ ∀ W : RationalDMBC_K K, ∃ L : List (RatPoint K),
      @Encodable.encode _ Primcodable.toEncodable L ∈
        (gen W.alphabets).eval (Encodable.encode W) ∧ W.ApproximatesCapacityRegion L ε

/-- A single partial program is the special case of a constant generator.
`inCapacityRegion_iff_joint` identifies the operational target for every coupling. -/
def HasJointFamily {α : Type} [Primcodable α] (P : RationalDMBC_K K → α → Prop) : Prop :=
  ∃ gen : Alphabets K → Nat.Partrec.Code, Computable gen ∧
    ∀ W : RationalDMBC_K K, ∀ J : JointLaw W, ∃ y : α,
      Encodable.encode y ∈ (gen W.alphabets).eval
        (@Encodable.encode _ Primcodable.toEncodable J.toRaw) ∧ P W y

private theorem computable_of_family {α β : Type} [Primcodable α] [Primcodable β]
    (P : RationalDMBC_K K → α → Prop) {input : RationalDMBC_K K → β} (hi : Computable input)
    {gen : Alphabets K → Nat.Partrec.Code} (hg : Computable gen)
    (h : ∀ W : RationalDMBC_K K, ∃ y : α, Encodable.encode y ∈
      (gen W.alphabets).eval (Encodable.encode (input W)) ∧ P W y) :
    ∃ f : RationalDMBC_K K → α, Computable f ∧ ∀ W, P W (f W) := by
  choose f hf hspec using h
  have hp : Partrec (fun W : RationalDMBC_K K =>
      (gen W.alphabets).eval (Encodable.encode (input W))) :=
    Nat.Partrec.Code.eval_part.comp (hg.comp primrec_alphabets.to_comp) (Computable.encode.comp hi)
  exact ⟨f, Computable.encode_iff.mp (hp.of_eq_tot hf), hspec⟩

theorem computable_of_jointFamily {α : Type} [Primcodable α]
    (P : RationalDMBC_K K → α → Prop) (h : HasJointFamily P) :
    ∃ f : RationalDMBC_K K → α, Computable f ∧ ∀ W, P W (f W) := by
  obtain ⟨gen, hg, h⟩ := h
  exact computable_of_family P JointLaw.primrec_product_raw.to_comp hg
    fun W => h W (JointLaw.product W)

lemma project_approximation (hK : 2 ≤ K) (V : K2.RationalDMBC)
    {L : List (RatPoint K)} {ε : ℝ} (h : (pad hK V).ApproximatesCapacityRegion L ε) :
    K2.ApproximatesCapacityRegion V (L.map Prod.fst) ε := by
  constructor
  · intro r hr
    obtain ⟨p, hp, h₁, h₂, _⟩ :=
      h.1 (r, 0) ((inCapacityRegion_pad_iff hK V _).mpr ⟨hr, rfl⟩)
    exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, h₁, h₂⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨R, hR, h₁, h₂, _⟩ := h.2 q hq
    exact ⟨R.1, ((inCapacityRegion_pad_iff hK V R).mp hR).1, h₁, h₂⟩

lemma primrec_project : Primrec (fun L : List (RatPoint K) => L.map Prod.fst) :=
  Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)

end
end RationalDMBC_K

open RationalDMBC_K

theorem broadcastK_sum_capacity_uncomputable (K : ℕ) (hK : 2 ≤ K) :
    SumCapacityUncomputable K := by
  intro ε hε
  rintro ⟨f, hf, h⟩
  refine K2.K2_sum_capacity_uncomputable ε hε
    ⟨fun V => f (pad hK V), hf.comp (primrec_pad hK).to_comp, fun V => ?_⟩
  simpa only [sumCapacity_pad] using h (pad hK V)

theorem broadcastK_capacity_region_uncomputable (K : ℕ) (hK : 2 ≤ K) :
    CapacityRegionUncomputable K := by
  intro ε hε
  rintro ⟨f, hf, h⟩
  exact K2.K2_capacity_region_uncomputable ε hε
    ⟨fun V => (f (pad hK V)).map Prod.fst,
      primrec_project.to_comp.comp (hf.comp (primrec_pad hK).to_comp),
      fun V => project_approximation hK V (h (pad hK V))⟩

theorem broadcastK_no_computable_alphabet_family (K : ℕ) (hK : 2 ≤ K) :
    NoComputableAlphabetAlgorithmFamily K := by
  intro ε hε
  rintro ⟨gen, hgen, h⟩
  exact broadcastK_capacity_region_uncomputable K hK ε hε
    (computable_of_family (K := K) (fun W L => W.ApproximatesCapacityRegion L ε)
      Computable.id hgen h)

/-- Neither approximation is possible even if the machine receives the full
joint law and is generated separately from the sizes of all K+1 alphabets. -/
theorem broadcastK_no_joint_alphabet_family (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    (¬ HasJointFamily (K := K) (fun W (q : K2.RatRep) => |q.toReal - W.SumCapacity| ≤ ε)) ∧
    (¬ HasJointFamily (K := K) (fun W L => W.ApproximatesCapacityRegion L ε)) := by
  constructor
  · exact mt (computable_of_jointFamily (fun W (q : K2.RatRep) =>
      |q.toReal - W.SumCapacity| ≤ ε)) (broadcastK_sum_capacity_uncomputable K hK ε hε)
  · exact mt (computable_of_jointFamily (K := K) (fun W L =>
      W.ApproximatesCapacityRegion L ε)) (broadcastK_capacity_region_uncomputable K hK ε hε)

/-- Even partial machines promised only valid rational tables cannot approximate
the sum capacity or give two-sided finite nets of the region. -/
theorem broadcastK_rational_programs (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    (¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalDMBC_K K, ∃ q : K2.RatRep,
      Encodable.encode q ∈ c.eval (@Encodable.encode _ Primcodable.toEncodable W.toRaw) ∧
        |q.toReal - W.SumCapacity| ≤ ε) ∧
    (¬ ∃ c : Nat.Partrec.Code, ∀ W : RationalDMBC_K K, ∃ L : List (RatPoint K),
      @Encodable.encode _ Primcodable.toEncodable L ∈
        c.eval (@Encodable.encode _ Primcodable.toEncodable W.toRaw) ∧
        W.ApproximatesCapacityRegion L ε) := by
  constructor
  · exact mt (computable_of_program (fun W (q : K2.RatRep) =>
      |q.toReal - W.SumCapacity| ≤ ε)) (broadcastK_sum_capacity_uncomputable K hK ε hε)
  · exact mt (computable_of_program (K := K) (fun W L =>
      W.ApproximatesCapacityRegion L ε)) (broadcastK_capacity_region_uncomputable K hK ε hε)

namespace RationalDMBC_K

/-- One noiseless bit for the first receiver, no information for the second. -/
def binaryToy : K2.RationalDMBC where
  a := 2
  b := 2
  c := 1
  a_pos := by decide
  b_pos := by decide
  c_pos := Nat.one_pos
  W_Y x y := if x = y then 1 else 0
  W_Z _ _ := 1
  W_Y_nonneg := by intros; split <;> simp
  W_Z_nonneg := by simp
  W_Y_sum_one := by simp
  W_Z_sum_one := by simp

/-- Every one of the `2^n` binary words is decoded on the entire output support. -/
theorem binaryToy_zeroError (K : ℕ) (hK : 2 ≤ K) (n : ℕ) :
    ∃ C : Code (pad hK binaryToy) n (2 ^ n) 1 (fun _ => 1), C.ZeroError := by
  let E : (Fin n → Fin 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv
  let C : Code (pad hK binaryToy) n (2 ^ n) 1 (fun _ => 1) :=
    ⟨fun a _ _ => E.symm a, E, fun _ => 0, fun _ _ => 0⟩
  refine ⟨C, fun a b m y z w hp => ⟨⟨?_, Subsingleton.elim ..⟩, Subsingleton.elim ..⟩⟩
  have hy : binaryToy.blockProbY (E.symm a) y ≠ 0 := by
    rw [blockProb, K2.RationalDMBC.blockProbJoint_eq_mul] at hp
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp.ne').1).1
  have h : E.symm a = y := by
    funext i
    unfold K2.RationalDMBC.blockProbY at hy
    have hi := Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)
    by_contra hne
    simp [binaryToy, K2.RationalDMBC.probY, hne] at hi
  exact E.eq_symm_apply.mp h.symm

private lemma bitRate {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ Real.logb 2 ((2 ^ n : ℕ) : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, div_self hn']
  exact sub_le_self _ hε.le

theorem binaryToy_achievable (K : ℕ) (hK : 2 ≤ K) :
    ((1, 0), 0) ∈ (pad hK binaryToy).CapacityRegion := by
  refine ⟨zero_le_one, le_rfl, fun _ => le_rfl, fun ε hε => ⟨1, fun n _ hn => ?_⟩⟩
  obtain ⟨C, hc⟩ := binaryToy_zeroError K hK n
  exact ⟨2 ^ n, 1, fun _ => 1, C, by positivity, Nat.one_pos, fun _ => Nat.one_pos,
    bitRate hn hε, by simp [hε.le], by simp [hε.le],
    (C.zeroError_iff_avgJointError_zero.mp hc).le.trans hε.le⟩

theorem binaryToy_sumCapacity (K : ℕ) (hK : 2 ≤ K) :
    (pad hK binaryToy).SumCapacity = 1 := by
  rw [sumCapacity_pad]
  apply le_antisymm
  · simpa [binaryToy, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      K2.sumCapacity_le binaryToy
  · have h : K2.InCapacityRegion binaryToy (1, 0) :=
      ((inCapacityRegion_pad_iff hK binaryToy ((1, 0), 0)).mp (binaryToy_achievable K hK)).1
    simpa using K2.le_sumCapacity h

variable {K : ℕ}

abbrev BitTuple (K : ℕ) := Fin 2 × Fin 2 × (Fin (K - 2) → Fin 2)

def packBits (hK : 2 ≤ K) : BitTuple K ≃ Fin (2 ^ K) :=
  let zw : (Fin 2 × (Fin (K - 2) → Fin 2)) ≃ Fin (2 * 2 ^ (K - 2)) :=
    ((Equiv.refl _).prodCongr finFunctionFinEquiv).trans finProdFinEquiv
  (((Equiv.refl _).prodCongr zw).trans finProdFinEquiv).trans
    (finCongr (by rw [← pow_succ', ← pow_succ', Nat.sub_add_cancel hK]))

/-- Unlike the padded example, each receiver observes its own bit of the input. -/
def privateBitsToy (hK : 2 ≤ K) : RationalDMBC_K K :=
  ofJointTable (d := fun _ => 2) hK (by positivity : 0 < 2 ^ K)
    (by decide : 0 < 2) (by decide : 0 < 2) (fun _ => by decide)
    (fun x o => if (packBits hK).symm x = o then 1 else 0)
    (fun _ _ => ite_nonneg zero_le_one le_rfl) (by simp)

private theorem privateBitsToy_support (hK : 2 ≤ K) (u o : BitTuple K)
    (h : (privateBitsToy hK).transition (packBits hK u) o ≠ 0) : u = o := by
  have marg (f : BitTuple K → Fin 2) (v : Fin 2) :
      (∑ w, if f w = v then if u = w then (1 : ℚ) else 0 else 0) = if f u = v then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) (fun w _ hw => by simp [Ne.symm hw])]
    simp
  simp only [transition, privateBitsToy, ofJointTable, marginalPair, Fin.cast_eq_self,
    Equiv.symm_apply_apply, marg, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, ite_ne_right_iff, ne_eq, one_ne_zero, not_false_eq_true, and_true] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 (funext h.2))

theorem privateBitsToy_zeroError (hK : 2 ≤ K) (n : ℕ) :
    ∃ C : Code (privateBitsToy hK) n (2 ^ n) (2 ^ n) (fun _ => 2 ^ n), C.ZeroError := by
  let E : (Fin n → Fin 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv
  let C : Code (privateBitsToy hK) n (2 ^ n) (2 ^ n) (fun _ => 2 ^ n) :=
    ⟨fun a b m t => packBits hK (E.symm a t, E.symm b t, fun i => E.symm (m i) t),
      E, E, fun _ => E⟩
  refine ⟨C, fun a b m y z w hp => ?_⟩
  have h := hp.ne'
  rw [blockProb_eq_prod, Rat.cast_ne_zero, Finset.prod_ne_zero_iff] at h
  have ht (t : Fin n) : (y t, z t, fun i => w i t) =
      (E.symm a t, E.symm b t, fun i => E.symm (m i) t) :=
    (privateBitsToy_support hK _ _ (h t (Finset.mem_univ _))).symm
  exact ⟨⟨E.eq_symm_apply.mp (funext fun t => congrArg Prod.fst (ht t)),
    E.eq_symm_apply.mp (funext fun t => congrArg (fun o => o.2.1) (ht t))⟩,
    funext fun i => E.eq_symm_apply.mp (funext fun t => congrArg (fun o => o.2.2 i) (ht t))⟩

/-- All K private messages simultaneously achieve one bit per use, saturating
the joint input bound. -/
theorem privateBitsToy_capacity (hK : 2 ≤ K) :
    ((1, 1), fun _ => 1) ∈ (privateBitsToy hK).CapacityRegion ∧
    (privateBitsToy hK).SumCapacity = K := by
  have ha : ((1, 1), fun _ => 1) ∈ (privateBitsToy hK).CapacityRegion := by
    refine ⟨zero_le_one, zero_le_one, fun _ => zero_le_one, fun ε hε => ⟨1, fun n _ hn => ?_⟩⟩
    obtain ⟨C, hc⟩ := privateBitsToy_zeroError hK n
    exact ⟨2 ^ n, 2 ^ n, fun _ => 2 ^ n, C, by positivity, by positivity, fun _ => by positivity,
      bitRate hn hε, bitRate hn hε, fun _ => bitRate hn hε,
      (C.zeroError_iff_avgJointError_zero.mp hc).le.trans hε.le⟩
  have hl := (privateBitsToy hK).isLUB_sumCapacity
  refine ⟨ha, le_antisymm (hl.2 ?_) (hl.1 ⟨_, ha, ?_⟩)⟩
  · rintro _ ⟨R, hR, rfl⟩
    have ht := sumRate_le hR
    change _ ≤ Real.logb 2 ((2 ^ K : ℕ) : ℝ) at ht
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using ht
  · simp [Nat.cast_sub hK]
    ring

end RationalDMBC_K
end ExtraChannels

#print axioms ExtraChannels.RationalDMBC_K.binaryToy_zeroError
#print axioms ExtraChannels.RationalDMBC_K.binaryToy_achievable
#print axioms ExtraChannels.RationalDMBC_K.binaryToy_sumCapacity
#print axioms ExtraChannels.RationalDMBC_K.privateBitsToy_zeroError
#print axioms ExtraChannels.RationalDMBC_K.privateBitsToy_capacity
#print axioms ExtraChannels.RationalDMBC_K.JointLaw.ofTable
#print axioms ExtraChannels.RationalDMBC_K.JointLaw.toRaw_entry
#print axioms ExtraChannels.RationalDMBC_K.JointLaw.primrec_product_raw
#print axioms ExtraChannels.RationalDMBC_K.JointLaw.error_le
#print axioms ExtraChannels.RationalDMBC_K.inCapacityRegion_iff_joint
#print axioms ExtraChannels.RationalDMBC_K.sum_blockProb
#print axioms ExtraChannels.RationalDMBC_K.Code.avgJointError_eq
#print axioms ExtraChannels.RationalDMBC_K.Code.cast_avgJointErrorRat
#print axioms ExtraChannels.RationalDMBC_K.Code.zeroError_iff_avgJointError_zero
#print axioms ExtraChannels.RationalDMBC_K.Code.success_mass_le
#print axioms ExtraChannels.RationalDMBC_K.isLUB_sumCapacity
#print axioms ExtraChannels.RationalDMBC_K.computable_iff_program
#print axioms ExtraChannels.RationalDMBC_K.primrec_pad
#print axioms ExtraChannels.RationalDMBC_K.capacityRegion_pad
#print axioms ExtraChannels.RationalDMBC_K.sumCapacity_pad
#print axioms ExtraChannels.broadcastK_sum_capacity_uncomputable
#print axioms ExtraChannels.broadcastK_capacity_region_uncomputable
#print axioms ExtraChannels.broadcastK_no_computable_alphabet_family
#print axioms ExtraChannels.broadcastK_no_joint_alphabet_family
#print axioms ExtraChannels.broadcastK_rational_programs
