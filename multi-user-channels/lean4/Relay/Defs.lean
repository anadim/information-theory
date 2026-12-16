module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The ordinary strictly causal relay channel

One source sends a uniform message without feedback. The relay and destination
observe a *joint* memoryless law; there is no conditional independence assumption.
Rates are in bits per use. The channel alphabets may grow with the instance.
-/

@[expose] public section

namespace Relay

/-- `a,b` are the source and relay input sizes; `c,d` are the relay and
destination output sizes. Each input pair selects one joint probability row. -/
structure RationalRelayChannel where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  W : Fin a → Fin b → Fin c → Fin d → ℚ
  W_nonneg : ∀ x u r y, 0 ≤ W x u r y
  W_sum_one : ∀ x u, ∑ r, ∑ y, W x u r y = 1

/-- At time `t` the relay receives exactly the first `t` observations, not
the current observation or the message. Only the destination word is decoded. -/
structure RelayCode (W : RationalRelayChannel) (n M : ℕ) where
  enc : Fin M → Fin n → Fin W.a
  relay : (t : Fin n) → (Fin t.val → Fin W.c) → Fin W.b
  dec : (Fin n → Fin W.d) → Fin M

private lemma primrec_parser {α β : Type} [Primcodable α] [Primcodable β]
    {parse : β → Option α} (raw : α → β)
    (he : ∀ x, Encodable.encode x = Encodable.encode (raw x))
    (hp : ∀ t x, parse t = some x ↔ raw x = t) : Primrec parse := by
  refine ((Primrec.decode₂ (α := α)).comp Primrec.encode).of_eq fun t => ?_
  exact Option.ext fun x => by
    rw [Encodable.decode₂_eq_some, he, Encodable.encode_inj, hp]

private lemma computable_on_tables_iff {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {raw : α → β} {parse : β → Option α} (hr : Primrec raw)
    (hp : Primrec parse) (h : ∀ a, parse (raw a) = some a) (f : α → γ) :
    Computable (fun t => (parse t).map f) ↔ Computable f := by
  constructor
  · intro hf
    exact Computable.option_some_iff.mp ((hf.comp hr.to_comp).of_eq fun a => by simp [h])
  · intro hf
    exact Computable.option_map hp.to_comp (hf.comp .snd).to₂

namespace RelayCode

variable {W : RationalRelayChannel} {n M : ℕ} (C : RelayCode W n M)

def relayInput (r : Fin n → Fin W.c) (t : Fin n) : Fin W.b :=
  C.relay t (fun i => r (Fin.castLT i (lt_trans i.isLt t.isLt)))

/-- Conditional probability of the two observation words given the message. -/
def blockProb (m : Fin M) (r : Fin n → Fin W.c) (y : Fin n → Fin W.d) : ℝ :=
  ∏ t, (W.W (C.enc m t) (C.relayInput r t) (r t) (y t) : ℝ)

/-- Average over messages, summing only the probability of decoding errors. -/
noncomputable def avgError : ℝ :=
  (∑ m, ∑ r, ∑ y, if C.dec y = m then 0 else C.blockProb m r y) / (M : ℝ)

/-- Impossible output pairs impose no decoding requirement. -/
def ZeroError : Prop :=
  ∀ m r y, 0 < C.blockProb m r y → C.dec y = m

include C in
lemma message_pos : 0 < M := Nat.zero_lt_of_lt (C.dec fun _ => ⟨0, W.d_pos⟩).isLt

lemma relayInput_congr {r r' : Fin n → Fin W.c} {t : Fin n}
    (h : ∀ i < t, r i = r' i) : C.relayInput r t = C.relayInput r' t :=
  congrArg (C.relay t) (funext fun i => h _ i.isLt)

lemma nonneg_blockProb (m r y) : 0 ≤ C.blockProb m r y :=
  Finset.prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (W.W_nonneg ..)

private lemma sum_snoc {α : Type} [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, f w = ∑ w : Fin n → α, ∑ u, f (Fin.snoc (α := fun _ => α) w u) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => α)), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Sum out the last pair first: even the last relay input is fixed by the
earlier observations, so the remaining factor is a single stochastic row. -/
lemma sum_blockProb (m : Fin M) : ∑ r, ∑ y, C.blockProb m r y = 1 := by
  induction n with
  | zero => simp [blockProb]
  | succ n ih =>
    let D : RelayCode W n M :=
      ⟨fun m t => C.enc m t.castSucc, fun t => C.relay t.castSucc, fun _ => m⟩
    have hp (r : Fin n → Fin W.c) (y : Fin n → Fin W.d) (u : Fin W.c) (v : Fin W.d) :
        C.blockProb m (Fin.snoc r u) (Fin.snoc y v) = D.blockProb m r y *
          (W.W (C.enc m (Fin.last n)) (C.relay (Fin.last n) r) u v : ℝ) := by
      have hr (t : Fin n) : C.relayInput (Fin.snoc r u) t.castSucc = D.relayInput r t := by
        apply congrArg (C.relay t.castSucc)
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Fin W.c) u r (i.castLT (lt_trans i.isLt t.isLt))
      have hl : C.relayInput (Fin.snoc r u) (Fin.last n) = C.relay (Fin.last n) r := by
        apply congrArg (C.relay (Fin.last n))
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Fin W.c) u r i
      rw [blockProb, Fin.prod_univ_castSucc]
      simp only [hr, hl, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    simp_rw [sum_snoc, hp]
    rw [← ih D]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Rat.cast_sum, W.W_sum_one, Rat.cast_one, mul_one]

lemma zeroError_iff_avgError_zero : C.ZeroError ↔ C.avgError = 0 := by
  have hp (m r y) : 0 ≤ if C.dec y = m then 0 else C.blockProb m r y :=
    ite_nonneg le_rfl (C.nonneg_blockProb m r y)
  have hr (m r) := Finset.sum_nonneg (s := Finset.univ) fun y _ => hp m r y
  have hm (m) := Finset.sum_nonneg (s := Finset.univ) fun r _ => hr m r
  rw [avgError, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr C.message_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hm m)]
  constructor
  · intro h m _
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => ?_
    split
    · rfl
    · rename_i he
      exact le_antisymm (le_of_not_gt fun hpos => he (h m r y hpos)) (C.nonneg_blockProb ..)
  · intro h m r y hpos
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hr m r)).mp
      (h m (Finset.mem_univ _)) r (Finset.mem_univ _)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp m r y)).mp
      h₁ y (Finset.mem_univ _)
    by_contra he
    exact hpos.ne' (by simpa only [ite_eq_right he] using h₂)

/-- Exact finite-block evaluation, without a decision procedure for real equality. -/
def blockProbRat (m : Fin M) (r : Fin n → Fin W.c) (y : Fin n → Fin W.d) : ℚ :=
  ∏ t, W.W (C.enc m t) (C.relayInput r t) (r t) (y t)

def avgErrorRat : ℚ :=
  (∑ m, ∑ r, ∑ y, if C.dec y = m then 0 else C.blockProbRat m r y) / (M : ℚ)

lemma cast_blockProbRat (m r y) : (C.blockProbRat m r y : ℝ) = C.blockProb m r y :=
  Rat.cast_prod _ _

lemma cast_avgErrorRat : (C.avgErrorRat : ℝ) = C.avgError := by
  simp only [avgErrorRat, avgError, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum,
    apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, cast_blockProbRat]

lemma zeroError_iff_avgErrorRat_zero : C.ZeroError ↔ C.avgErrorRat = 0 := by
  rw [C.zeroError_iff_avgError_zero, ← C.cast_avgErrorRat, Rat.cast_eq_zero]

instance : Decidable C.ZeroError :=
  decidable_of_iff (C.avgErrorRat = 0) C.zeroError_iff_avgErrorRat_zero.symm

lemma success_mass : (1 - C.avgError) * (M : ℝ) = ∑ y, ∑ r, C.blockProb (C.dec y) r y := by
  have ht : (∑ m, ∑ r, ∑ y, C.blockProb m r y) = (M : ℝ) := by simp [C.sum_blockProb]
  have hd (m r y) :
      C.blockProb m r y - (if C.dec y = m then 0 else C.blockProb m r y) =
        if C.dec y = m then C.blockProb m r y else 0 := by split <;> simp
  rw [sub_mul, one_mul, avgError, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr C.message_pos.ne'), ← ht]
  simp only [← Finset.sum_sub_distrib, hd]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun y r => C.blockProb (C.dec y) r y)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp

lemma avgError_mem_Icc : C.avgError ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun y _ => ite_nonneg le_rfl (C.nonneg_blockProb m r y)) (Nat.cast_nonneg _)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (Nat.cast_pos.mpr C.message_pos : (0 : ℝ) < M)
  rw [C.success_mass]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.nonneg_blockProb ..

/-- Each destination word is decoded as at most one message. -/
lemma success_mass_le : (1 - C.avgError) * (M : ℝ) ≤ (W.d : ℝ) ^ n := by
  have h (y : Fin n → Fin W.d) : (∑ r, C.blockProb (C.dec y) r y) ≤ 1 := by
    have hs := C.sum_blockProb (C.dec y)
    rw [Finset.sum_comm] at hs
    refine le_trans ?_ hs.le
    exact Finset.single_le_sum (f := fun z => ∑ r, C.blockProb (C.dec y) r z)
      (fun z _ => Finset.sum_nonneg fun r _ => C.nonneg_blockProb _ r z) (Finset.mem_univ y)
  rw [C.success_mass]
  simpa [Fintype.card_fun] using Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)

/-- The disjoint union of the histories seen at each time, including the
unique empty history at time zero. -/
def historyEquiv (n c : ℕ) : ((t : Fin n) × (Fin t.val → Fin c)) ≃ Fin (∑ t : Fin n, c ^ t.val) :=
  (Equiv.sigmaCongrRight (fun _ => finFunctionFinEquiv)).trans finSigmaFinEquiv

/-- The least significant `t` digits encode precisely the observations before `t`.
The offset skips all shorter histories, including for a unary alphabet. -/
lemma historyEquiv_prefix {c : ℕ} (hc : 0 < c) (r : Fin (c ^ n)) (t : Fin n) :
    (historyEquiv n c ⟨t, fun i =>
      finFunctionFinEquiv.symm r (i.castLT (lt_trans i.isLt t.isLt))⟩).val =
      (∑ i : Fin t.val, c ^ i.val) + r.val % c ^ t.val := by
  let k : Fin (c ^ t.val) := ⟨r.val % c ^ t.val, Nat.mod_lt _ (pow_pos hc _)⟩
  have he : (fun i : Fin t.val =>
      finFunctionFinEquiv.symm r (i.castLT (lt_trans i.isLt t.isLt))) =
      finFunctionFinEquiv.symm k := by
    funext i
    apply Fin.ext
    change r.val / c ^ i.val % c = r.val % c ^ t.val / c ^ i.val % c
    have hd : c ^ i.val * c ∣ c ^ t.val := by rw [← pow_succ]; exact pow_dvd_pow _ i.isLt
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]
  simp only [he, historyEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.apply_symm_apply, finSigmaFinEquiv_apply]
  rfl

def equivTables (W : RationalRelayChannel) (n M : ℕ) : RelayCode W n M ≃
    (Fin M → Fin n → Fin W.a) × (Fin (∑ t : Fin n, W.c ^ t.val) → Fin W.b) ×
      (Fin (W.d ^ n) → Fin M) where
  toFun C := (C.enc, Sigma.uncurry C.relay ∘ (historyEquiv n W.c).symm,
    C.dec ∘ finFunctionFinEquiv.symm)
  invFun p := ⟨p.1, fun t r => p.2.1 (historyEquiv n W.c ⟨t, r⟩),
    fun y => p.2.2 (finFunctionFinEquiv y)⟩
  left_inv C := by simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl
  right_inv p := by simp [Function.comp_def, Sigma.uncurry]

instance : Fintype (RelayCode W n M) := Fintype.ofEquiv _ (equivTables W n M).symm

instance : Primcodable (RelayCode W n M) := Primcodable.ofEquiv _ (equivTables W n M)

lemma primrec_toTables : Primrec (equivTables W n M) := Primrec.of_equiv

lemma primrec_ofTables : Primrec (equivTables W n M).symm := Primrec.of_equiv_symm

/-- One input word per message, one relay symbol per history in `historyEquiv`
order, and one decoded message per destination word. -/
abbrev Raw := List (List ℕ) × List ℕ × List ℕ

def toRaw : Raw :=
  let t := equivTables W n M C
  (List.ofFn (fun m => List.ofFn (fun i => (t.1 m i).val)),
   List.ofFn (fun i => (t.2.1 i).val), List.ofFn (fun i => (t.2.2 i).val))

-- `Primcodable.finArrow` encodes the values as a vector, without the indices.
private lemma encode_ofFn {α β : Type*} [Primcodable α] [Encodable β] {k : ℕ}
    (f : Fin k → α) (g : α → β) (hg : ∀ x, Encodable.encode x = Encodable.encode (g x)) :
    @Encodable.encode _ Primcodable.toEncodable f = Encodable.encode (List.ofFn fun i => g (f i)) := by
  have h (l : List α) : Encodable.encode l = Encodable.encode (l.map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, hg, ih]
  change Encodable.encode (List.Vector.ofFn f).toList = _
  rw [List.Vector.toList_ofFn, h, List.map_ofFn]
  rfl

lemma encode_eq : Encodable.encode C = Encodable.encode C.toRaw := by
  let t := equivTables W n M C
  rw [toRaw, Encodable.encode_prod_val, Encodable.encode_prod_val]
  exact congrArg₂ Nat.pair
    (encode_ofFn t.1 (fun f => List.ofFn fun i => (f i).val)
      (fun f => encode_ofFn f Fin.val (fun _ => rfl)))
    (congrArg₂ Nat.pair (encode_ofFn t.2.1 Fin.val (fun _ => rfl))
      (encode_ofFn t.2.2 Fin.val (fun _ => rfl)))

lemma primrec_toRaw : Primrec (@toRaw W n M) :=
  Primrec.encode_iff.mp <| Primrec.encode.of_eq fun C => C.encode_eq

/-- The relay table has one entry per *strict* prefix, not one per full word. -/
def ValidRaw (W : RationalRelayChannel) (n M : ℕ) (t : Raw) : Prop :=
  (t.1.length = M ∧ ∀ w ∈ t.1, w.length = n ∧ ∀ x ∈ w, x < W.a) ∧
  (t.2.1.length = ∑ i : Fin n, W.c ^ i.val ∧ ∀ u ∈ t.2.1, u < W.b) ∧
  t.2.2.length = W.d ^ n ∧ ∀ m ∈ t.2.2, m < M

instance : DecidablePred (ValidRaw W n M) := fun _ => by unfold ValidRaw; infer_instance

lemma valid_toRaw : ValidRaw W n M C.toRaw := by
  simp [ValidRaw, toRaw]

def readRow {l : List ℕ} {k a : ℕ} (h : l.length = k ∧ ∀ x ∈ l, x < a)
    (i : Fin k) : Fin a :=
  ⟨l.get (i.cast h.1.symm), h.2 _ (List.get_mem ..)⟩

private lemma ofFn_readRow {l : List ℕ} {k a : ℕ} (h : l.length = k ∧ ∀ x ∈ l, x < a) :
    List.ofFn (fun i => (readRow h i).val) = l := by
  rcases h with ⟨rfl, _⟩
  exact List.ofFn_get l

def ofValidRaw {t : Raw} (h : ValidRaw W n M t) : RelayCode W n M :=
  (equivTables W n M).symm
    (fun m => readRow (h.1.2 _ (t.1.get_mem (m.cast h.1.1.symm))),
      readRow h.2.1, readRow h.2.2)

lemma toRaw_ofValidRaw {t : Raw} (h : ValidRaw W n M t) : (ofValidRaw h).toRaw = t := by
  simp only [toRaw, ofValidRaw, Equiv.apply_symm_apply, ofFn_readRow]
  refine Prod.ext (List.ext_getElem (List.length_ofFn.trans h.1.1.symm) ?_) rfl
  intro i _ _
  rw [List.getElem_ofFn]
  rfl

@[simp] lemma ofValidRaw_toRaw : ofValidRaw C.valid_toRaw = C := by
  apply Encodable.encode_injective
  rw [encode_eq, toRaw_ofValidRaw, C.encode_eq]

/-- Check lengths and ranges without encoding the tables as one large integer. -/
def ofRaw? (W : RationalRelayChannel) (n M : ℕ) (t : Raw) : Option (RelayCode W n M) :=
  if h : ValidRaw W n M t then some (ofValidRaw h) else none

lemma ofRaw?_eq_some_iff {t} : ofRaw? W n M t = some C ↔ C.toRaw = t := by
  constructor
  · unfold ofRaw?
    split
    · intro he
      rw [← Option.some.inj he, toRaw_ofValidRaw]
    · simp
  · rintro rfl
    rw [ofRaw?, dite_eq_left C.valid_toRaw, ofValidRaw_toRaw]

@[simp] lemma ofRaw?_toRaw : ofRaw? W n M C.toRaw = some C := C.ofRaw?_eq_some_iff.mpr rfl

lemma toRaw_injective : Function.Injective (@toRaw W n M) := by
  intro C D h
  simpa using congrArg (ofRaw? W n M) h

instance : DecidableEq (RelayCode W n M) := toRaw_injective.decidableEq

lemma ofRaw?_eq_none_iff {t} : ofRaw? W n M t = none ↔ ¬ValidRaw W n M t := by
  unfold ofRaw?
  split <;> simp_all

lemma primrec_ofRaw? : Primrec (ofRaw? W n M) :=
  primrec_parser toRaw encode_eq fun _ C => C.ofRaw?_eq_some_iff

lemma computable_iff {α : Type*} [Primcodable α] (f : α → RelayCode W n M) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  simp_rw [encode_eq]

lemma computable_on_raw_iff {β : Type*} [Primcodable β] (f : RelayCode W n M → β) :
    Computable (fun t => (ofRaw? W n M t).map f) ↔ Computable f :=
  computable_on_tables_iff primrec_toRaw primrec_ofRaw? ofRaw?_toRaw f

end RelayCode

/-- Vanishing average error, with rate slack on all sufficiently long blocks. -/
def RelayAchievable (W : RationalRelayChannel) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (M : ℕ) (C : RelayCode W n M),
        0 < M ∧ R - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧ C.avgError ≤ ε

noncomputable def RelayCapacity (W : RationalRelayChannel) : ℝ :=
  sSup {R : ℝ | RelayAchievable W R}

abbrev relayZeroErrorRates (W : RationalRelayChannel) : Set ℝ :=
  {R : ℝ | ∃ (n M : ℕ) (C : RelayCode W n M),
    0 < n ∧ 0 < M ∧ C.ZeroError ∧ R = Real.logb 2 (M : ℝ) / (n : ℝ)}

/-- Supremum over finite zero-error blocks, not a maximum or a one-use rate. -/
noncomputable def RelayZeroErrorCapacity (W : RationalRelayChannel) : ℝ :=
  sSup (relayZeroErrorRates W)

/-! Both real suprema are over nonempty, bounded sets. -/

def RelayCode.singleton (W : RationalRelayChannel) (n : ℕ) : RelayCode W n 1 where
  enc _ _ := ⟨0, W.a_pos⟩
  relay _ _ := ⟨0, W.b_pos⟩
  dec _ := 0

lemma RelayCode.singleton_zeroError (W : RationalRelayChannel) (n : ℕ) :
    (RelayCode.singleton W n).ZeroError := fun _ _ _ _ => Subsingleton.elim _ _

lemma zero_relayAchievable (W : RationalRelayChannel) : RelayAchievable W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ _ => ⟨1, RelayCode.singleton W n, one_pos, ?_, ?_⟩⟩⟩
  · simpa using hε.le
  · rw [(RelayCode.singleton W n).zeroError_iff_avgError_zero.mp
      (RelayCode.singleton_zeroError W n)]
    exact hε.le

lemma zero_mem_relayZeroErrorRates (W : RationalRelayChannel) : 0 ∈ relayZeroErrorRates W :=
  ⟨1, 1, RelayCode.singleton W 1, one_pos, one_pos, RelayCode.singleton_zeroError W 1, by simp⟩

lemma RelayAchievable.le_logb {W : RationalRelayChannel} {R : ℝ} (hR : RelayAchievable W R) :
    R ≤ Real.logb 2 (W.d : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hR.2 (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (1 / (ε / 2)))
  obtain ⟨hNn, hlarge⟩ := max_lt_iff.mp hn
  have hlt : N < n := by exact_mod_cast hNn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlt)
  obtain ⟨M, C, hM, hr, he⟩ := hN n hlt.le (Nat.zero_lt_of_lt hlt)
  have hs : (1 / 2 : ℝ) ≤ 1 - C.avgError := by linarith [he.trans (min_le_right ..)]
  have hv := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg M)).trans C.success_mass_le
  have hvol : (M : ℝ) ≤ 2 * (W.d : ℝ) ^ n := by linarith
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le h₂ (Nat.cast_pos.mpr hM) hvol
  rw [Real.logb_mul (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr W.d_pos.ne')),
    Real.logb_self_eq_one h₂, Real.logb_pow] at hlog
  rw [le_div_iff₀ hn'] at hr
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hr, hlog, (div_lt_iff₀ (half_pos hε)).mp hlarge,
    mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (1 / 2)) hn'.le]

lemma relayAchievable_bddAbove (W : RationalRelayChannel) :
    BddAbove {R : ℝ | RelayAchievable W R} :=
  ⟨Real.logb 2 (W.d : ℝ), fun _ h => RelayAchievable.le_logb h⟩

/-- Pass a finite-block Fano bound with one bit of slack to the vanishing-error
capacity. No finite block need attain the supremum. -/
theorem relayCapacity_le_of_fano {W : RationalRelayChannel} {B : ℝ}
    (h : ∀ (n M : ℕ) (C : RelayCode W n M), 0 < n →
      (1 - C.avgError) * Real.logb 2 (M : ℝ) ≤ (n : ℝ) * B + 1) :
    RelayCapacity W ≤ B := by
  refine csSup_le ⟨0, zero_relayAchievable W⟩ ?_
  intro R hR
  change RelayAchievable W R at hR
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden : 0 < R + 2 := by linarith [hR.1]
  let δ := ε / (R + 2)
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨N, hN⟩ := hR.2 δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (1 / δ))
  obtain ⟨hNn, hlarge⟩ := max_lt_iff.mp hn
  have hlt : N < n := by exact_mod_cast hNn
  have hn' : 0 < n := Nat.zero_lt_of_lt hlt
  obtain ⟨M, C, _, hr, he⟩ := hN n hlt.le hn'
  have hupper : (1 - C.avgError) * (R - δ) ≤ B + δ := by
    refine (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr C.avgError_mem_Icc.2)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn')]
    linarith only [h n M C hn', (div_lt_iff₀ hδ).mp hlarge]
  have hδ' : δ * (R + 2) = ε := div_mul_cancel₀ _ hden.ne'
  linarith only [hupper, hδ', mul_le_mul_of_nonneg_right he hR.1,
    mul_nonneg C.avgError_mem_Icc.1 hδ.le]

lemma relayZeroErrorRates_bddAbove (W : RationalRelayChannel) : BddAbove (relayZeroErrorRates W) := by
  refine ⟨Real.logb 2 (W.d : ℝ), ?_⟩
  rintro _ ⟨n, M, C, hn, hM, hz, rfl⟩
  have hv := C.success_mass_le
  rw [C.zeroError_iff_avgError_zero.mp hz, sub_zero, one_mul] at hv
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  simpa only [Real.logb_pow] using
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hM) hv

/-- Signed rational output of an approximation algorithm; no reduction required. -/
structure RatRep where
  neg : Bool
  num : ℕ
  denPred : ℕ
  deriving DecidableEq, Repr

namespace RatRep

def den (q : RatRep) : ℕ := q.denPred + 1

def toRat (q : RatRep) : ℚ :=
  if q.neg then -((q.num : ℚ) / q.den) else (q.num : ℚ) / q.den

def toReal (q : RatRep) : ℝ := (q.toRat : ℝ)

def ofRat (q : ℚ) : RatRep := ⟨decide (q.num < 0), q.num.natAbs, q.den - 1⟩

@[simp] lemma toRat_ofRat (q : ℚ) : (ofRat q).toRat = q := by
  simp only [toRat, ofRat, den, Nat.sub_add_cancel q.den_pos, decide_eq_true_eq]
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h, Int.cast_neg, neg_div, neg_neg, Rat.num_div_den]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h), Rat.num_div_den]

def equivTriple : RatRep ≃ Bool × ℕ × ℕ where
  toFun q := (q.neg, q.num, q.denPred)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatRep := Primcodable.ofEquiv _ equivTriple

lemma encode_eq (q : RatRep) :
    Encodable.encode q = Encodable.encode (q.neg, q.num, q.denPred) := rfl

lemma primrec_mk : Primrec fun p : Bool × ℕ × ℕ => RatRep.mk p.1 p.2.1 p.2.2 :=
  Primrec.of_equiv_symm

lemma primrec_neg : Primrec RatRep.neg := Primrec.fst.comp Primrec.of_equiv

lemma primrec_num : Primrec RatRep.num :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

lemma primrec_den : Primrec RatRep.den :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

end RatRep

/-! ## Effective descriptions of channels -/

/-- Four dimensions followed by reduced nonnegative fractions, in row-major
order with input pairs indexing rows and output pairs indexing columns. -/
abbrev RawRelayChannel := ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)

namespace RationalRelayChannel

def ratToPair (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den)

def pairToRat (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2

private lemma canonical (q : ℚ) (hq : 0 ≤ q) :
    0 < (ratToPair q).2 ∧ Nat.Coprime (ratToPair q).1 (ratToPair q).2 := by
  have hn := Rat.num_nonneg.mpr hq
  have he : q.num.toNat = q.num.natAbs := by omega
  exact ⟨q.den_pos, by simpa only [ratToPair, he] using q.reduced⟩

lemma pairToRat_ratToPair (q : ℚ) (hq : 0 ≤ q) : pairToRat (ratToPair q) = q := by
  change (q.num.toNat : ℚ) / q.den = q
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), Rat.num_div_den]

lemma ratToPair_pairToRat (p : ℕ × ℕ) (hp : 0 < p.2 ∧ Nat.Coprime p.1 p.2) :
    ratToPair (pairToRat p) = p := by
  let q : ℚ := ⟨p.1, p.2, hp.1.ne', by simpa using hp.2⟩
  have hq : pairToRat p = q := by simpa [q, pairToRat] using Rat.num_div_den q
  rw [hq]
  simp [ratToPair, q]

private lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun (p : ℕ × ℕ) (k : ℕ) => k ∣ p.1 ∧ k ∣ p.2 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp .fst) .snd) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp .fst) .snd) (.const 0))
  refine (Primrec.ite (Primrec.eq.comp .snd (.const 0)) .fst
    (Primrec.nat_findGreatest .snd h)).to₂.of_eq fun m n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn]
  have hn' := Nat.pos_of_ne_zero hn
  refine Nat.findGreatest_eq_iff.mpr ⟨Nat.gcd_le_right _ hn',
    fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩, ?_⟩
  exact fun _ hk _ hd => hk.not_ge
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn') (Nat.dvd_gcd hd.1 hd.2))

private lemma primrec_canonical :
    PrimrecPred fun p : ℕ × ℕ => 0 < p.2 ∧ Nat.Coprime p.1 p.2 :=
  (Primrec.nat_lt.comp (.const 0) .snd).and (Primrec.eq.comp primrec_gcd (.const 1))

/-- Reduce an entry to lowest terms. A zero denominator stays invalid. -/
def reduceFraction (p : ℕ × ℕ) : ℕ × ℕ :=
  let g := p.2.gcd p.1
  (p.1 / g, p.2 / g)

lemma primrec_reduceFraction : Primrec reduceFraction := by
  have hg : Primrec fun p : ℕ × ℕ => p.2.gcd p.1 := primrec_gcd.comp .snd .fst
  exact (Primrec.nat_div.comp .fst hg).pair (Primrec.nat_div.comp .snd hg)

lemma reduceFraction_eq (p : ℕ × ℕ) (hd : 0 < p.2) :
    reduceFraction p = ratToPair (pairToRat p) := by
  rw [ratToPair, pairToRat, Rat.natCast_div_eq_divInt, Rat.divInt_ofNat,
    Rat.num_mkRat, Rat.den_mkRat]
  simp [reduceFraction, hd.ne', ← Int.natCast_ediv]

def addPair (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * q.2 + p.2 * q.1, p.2 * q.2)

/-- Fractions need not be reduced while checking a row sum. -/
def rowTotal (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldr addPair (0, 1)

private lemma primrec_rowTotal : Primrec rowTotal := by
  have hadd : Primrec₂ addPair :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))
  exact Primrec.list_foldr .id (.const (0, 1))
    (hadd.comp₂ (Primrec.fst.comp₂ .right) (Primrec.snd.comp₂ .right))

private lemma rowTotal_spec (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.2) :
    0 < (rowTotal l).2 ∧ pairToRat (rowTotal l) = (l.map pairToRat).sum := by
  induction l with
  | nil => simp [rowTotal, pairToRat]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨hd, he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    change 0 < p.2 * (rowTotal l).2 ∧ pairToRat (addPair p (rowTotal l)) = _
    refine ⟨Nat.mul_pos hp hd, ?_⟩
    rw [List.map_cons, List.sum_cons, ← he]
    simp only [pairToRat, addPair, Nat.cast_add, Nat.cast_mul]
    exact (div_add_div _ _ (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hd.ne')).symm

def rowOK (l : List (ℕ × ℕ)) : Prop := (rowTotal l).1 = (rowTotal l).2

/-- Validation checks the dimensions, exact table length, canonical fractions
and normalization of *every* input row, before constructing a channel. -/
def ValidRaw (t : RawRelayChannel) : Prop :=
  let (a, b, c, d, l) := t
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ l.length = a * b * (c * d) ∧
    (∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2) ∧
    ∀ i ∈ List.range (a * b), rowOK ((l.drop (i * (c * d))).take (c * d))

instance : DecidablePred ValidRaw := fun ⟨_, _, _, _, _⟩ => by
  unfold ValidRaw rowOK
  infer_instance

lemma primrec_validRaw : PrimrecPred ValidRaw := by
  have ha : Primrec fun t : RawRelayChannel => t.1 := .fst
  have hb : Primrec fun t : RawRelayChannel => t.2.1 := Primrec.fst.comp .snd
  have hc : Primrec fun t : RawRelayChannel => t.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hd : Primrec fun t : RawRelayChannel => t.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hl : Primrec fun t : RawRelayChannel => t.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hab := Primrec.nat_mul.comp ha hb
  have hcd := Primrec.nat_mul.comp hc hd
  have hs := primrec_rowTotal.comp (Primrec.list_take.comp (hcd.comp (Primrec.snd (α := ℕ)))
    (Primrec.list_drop.comp (Primrec.nat_mul.comp .fst (hcd.comp .snd)) (hl.comp .snd)))
  have hrow := (Primrec.eq.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs)).primrecRel
  exact (Primrec.nat_lt.comp (.const 0) ha).and <|
    (Primrec.nat_lt.comp (.const 0) hb).and <|
    (Primrec.nat_lt.comp (.const 0) hc).and <|
    (Primrec.nat_lt.comp (.const 0) hd).and <|
    (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.nat_mul.comp hab hcd)).and <|
    (primrec_canonical.forall_mem_list.comp hl).and
      (hrow.forall_mem_list.comp (Primrec.list_range.comp hab) .id)

def entry {A B : ℕ} (l : List (ℕ × ℕ)) (hlen : l.length = A * B)
    (i : Fin A) (j : Fin B) : ℕ × ℕ :=
  l[(finProdFinEquiv (i, j)).val]'(by rw [hlen]; exact (finProdFinEquiv (i, j)).isLt)

lemma rowOK_iff {A c d : ℕ} (l : List (ℕ × ℕ)) (hlen : l.length = A * (c * d))
    (hl : ∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2) (i : Fin A) :
    rowOK ((l.drop (i.val * (c * d))).take (c * d)) ↔
      ∑ r : Fin c, ∑ y : Fin d, pairToRat (entry l hlen i (finProdFinEquiv (r, y))) = 1 := by
  have hs : (l.drop (i.val * (c * d))).take (c * d) = List.ofFn (entry l hlen i) := by
    apply List.ext_getElem
    · have hi := Nat.mul_le_mul_right (c * d) i.isLt
      rw [Nat.succ_mul] at hi
      simp only [List.length_take, List.length_drop, List.length_ofFn, hlen]
      omega
    · intro j h₁ h₂
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, entry,
        finProdFinEquiv_apply_val, Nat.mul_comm (c * d) i.val,
        Nat.add_comm j (i.val * (c * d))]
  rw [hs]
  obtain ⟨hd, he⟩ := rowTotal_spec (List.ofFn (entry l hlen i)) (by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact (hl _ (List.getElem_mem _)).1)
  rw [List.map_ofFn, List.sum_ofFn, ← Equiv.sum_comp (finProdFinEquiv (m := c) (n := d)),
    Fintype.sum_prod_type] at he
  change _ ↔ (∑ p : Fin c, ∑ q : Fin d, (pairToRat ∘ entry l hlen i) (finProdFinEquiv (p, q))) = 1
  rw [← he, pairToRat, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hd.ne')]
  simp [rowOK]

def toRaw (W : RationalRelayChannel) : RawRelayChannel :=
  (W.a, W.b, W.c, W.d, List.ofFn fun k : Fin (W.a * W.b * (W.c * W.d)) =>
    let ij := finProdFinEquiv.symm k
    let xu := finProdFinEquiv.symm ij.1
    let ry := finProdFinEquiv.symm ij.2
    ratToPair (W.W xu.1 xu.2 ry.1 ry.2))

lemma valid_toRaw (W : RationalRelayChannel) : ValidRaw W.toRaw := by
  let l := W.toRaw.2.2.2.2
  have hlen : l.length = W.a * W.b * (W.c * W.d) := List.length_ofFn
  have hl : ∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2 := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact canonical _ (W.W_nonneg ..)
  refine ⟨W.a_pos, W.b_pos, W.c_pos, W.d_pos, hlen, hl, ?_⟩
  intro k hk
  let i : Fin (W.a * W.b) := ⟨k, List.mem_range.mp hk⟩
  refine (rowOK_iff l hlen hl i).mpr ?_
  simp only [l, toRaw, entry, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply,
    pairToRat_ratToPair _ (W.W_nonneg ..)]
  exact W.W_sum_one _ _

def ofValidRaw (s : {t // ValidRaw t}) : RationalRelayChannel := by
  rcases s with ⟨⟨a, b, c, d, l⟩, ha, hb, hc, hd, hlen, hl, hs⟩
  exact {
    a := a, b := b, c := c, d := d
    a_pos := ha, b_pos := hb, c_pos := hc, d_pos := hd
    W := fun x u r y => pairToRat (entry l hlen (finProdFinEquiv (x, u)) (finProdFinEquiv (r, y)))
    W_nonneg := fun _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    W_sum_one := fun x u => (rowOK_iff l hlen hl (finProdFinEquiv (x, u))).mp
      (hs _ (List.mem_range.mpr (finProdFinEquiv (x, u)).isLt)) }

def equivValidRaw : RationalRelayChannel ≃ {t // ValidRaw t} where
  toFun W := ⟨W.toRaw, W.valid_toRaw⟩
  invFun := ofValidRaw
  left_inv W := by
    cases W with
    | mk a b c d ha hb hc hd f hn hs =>
      dsimp [ofValidRaw, toRaw]
      congr 1
      funext x u r y
      simp only [entry, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
      exact pairToRat_ratToPair _ (hn x u r y)
  right_inv s := by
    rcases s with ⟨⟨a, b, c, d, l⟩, ha, hb, hc, hd, hlen, hl, hs⟩
    apply Subtype.ext
    dsimp [ofValidRaw, toRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    apply List.ext_getElem
    · simp [hlen]
    · intro k h₁ h₂
      simp only [List.getElem_ofFn, entry, Prod.mk.eta, Equiv.apply_symm_apply]
      exact ratToPair_pairToRat _ (hl _ (List.getElem_mem h₂))

instance : Primcodable {t // ValidRaw t} := Primcodable.subtype primrec_validRaw

instance : Primcodable RationalRelayChannel := Primcodable.ofEquiv _ equivValidRaw

lemma toRaw_injective : Function.Injective toRaw :=
  Subtype.val_injective.comp equivValidRaw.injective

set_option synthInstance.maxSize 512 in
instance : DecidableEq RationalRelayChannel := toRaw_injective.decidableEq

lemma encode_eq (W : RationalRelayChannel) : Encodable.encode W = Encodable.encode W.toRaw := rfl

lemma primrec_ofValidRaw : Primrec ofValidRaw := Primrec.of_equiv_symm

lemma primrec_toRaw : Primrec toRaw := Primrec.subtype_val.comp Primrec.of_equiv

/-- Parse an untrusted table without requiring a validity proof from the caller. -/
def ofRaw? (t : RawRelayChannel) : Option RationalRelayChannel :=
  if h : ValidRaw t then some (ofValidRaw ⟨t, h⟩) else none

lemma ofRaw?_eq_some_iff {t : RawRelayChannel} {W : RationalRelayChannel} :
    ofRaw? t = some W ↔ W.toRaw = t := by
  unfold ofRaw?
  split
  · rename_i h
    change some (equivValidRaw.symm ⟨t, h⟩) = some W ↔ _
    rw [Option.some.injEq, Equiv.symm_apply_eq, Subtype.ext_iff]
    exact eq_comm
  · rename_i h
    exact iff_of_false (by simp) (fun he => h (he ▸ W.valid_toRaw))

@[simp] lemma ofRaw?_toRaw (W : RationalRelayChannel) : ofRaw? W.toRaw = some W :=
  ofRaw?_eq_some_iff.mpr rfl

lemma ofRaw?_eq_none_iff {t : RawRelayChannel} : ofRaw? t = none ↔ ¬ValidRaw t := by
  unfold ofRaw?
  split <;> simp_all

lemma primrec_ofRaw? : Primrec ofRaw? :=
  primrec_parser toRaw encode_eq fun _ _ => ofRaw?_eq_some_iff

lemma primrec_iff {α : Type*} [Primcodable α] (f : α → RationalRelayChannel) :
    Primrec f ↔ Primrec (fun x => (f x).toRaw) := by
  rw [← Primrec.encode_iff (f := f), ← Primrec.encode_iff (f := fun x => (f x).toRaw)]
  rfl

lemma computable_iff {α : Type*} [Primcodable α] (f : α → RationalRelayChannel) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

/-- A channel algorithm can equivalently take raw tables, rejecting malformed
inputs. No proof of stochasticity has to be supplied to the algorithm. -/
lemma computable_on_raw_iff {β : Type*} [Primcodable β] (f : RationalRelayChannel → β) :
    Computable (fun t => (ofRaw? t).map f) ↔ Computable f :=
  computable_on_tables_iff primrec_toRaw primrec_ofRaw? ofRaw?_toRaw f

def dims (W : RationalRelayChannel) : ℕ × ℕ × ℕ × ℕ := (W.a, W.b, W.c, W.d)

lemma primrec_dims : Primrec dims := by
  have h := Primrec.snd.comp primrec_toRaw
  have h' := Primrec.snd.comp h
  exact (Primrec.fst.comp primrec_toRaw).pair ((Primrec.fst.comp h).pair
    ((Primrec.fst.comp h').pair (Primrec.fst.comp (Primrec.snd.comp h'))))

lemma computable_dims : Computable fun W : RationalRelayChannel => (W.a, W.b, W.c, W.d) :=
  primrec_dims.to_comp

/-- A single program need only return the right result on valid encoded tables.
It may diverge on every other input. -/
lemma computable_iff_program {β : Type*} [Primcodable β] (f : RationalRelayChannel → β) :
    Computable f ↔ ∃ c : Nat.Partrec.Code, ∀ W,
      Encodable.encode (f W) ∈ c.eval (Encodable.encode W.toRaw) := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c, fun W => ?_⟩
    rw [← encode_eq, hc]
    simp
  · rintro ⟨c, hc⟩
    exact Computable.encode_iff.mp <|
      (Nat.Partrec.Code.eval_part.comp (.const c) Computable.encode).of_eq_tot hc

/-- Read a reduced fraction at natural-number indices. Check each coordinate
before flattening so that an invalid index cannot alias another row. -/
def lookup (W : RationalRelayChannel) (p : ℕ × ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (x, u, r, y) := p
  if x < W.a ∧ u < W.b ∧ r < W.c ∧ y < W.d then
    W.toRaw.2.2.2.2[y + W.d * r + W.c * W.d * (u + W.b * x)]?
  else none

lemma primrec₂_lookup : Primrec₂ lookup := by
  have hw : Primrec fun p : RationalRelayChannel × ℕ × ℕ × ℕ × ℕ => p.1 := .fst
  have hi : Primrec fun p : RationalRelayChannel × ℕ × ℕ × ℕ × ℕ => p.2 := .snd
  have h := primrec_toRaw.comp hw
  have ha := Primrec.fst.comp h
  have hb := Primrec.fst.comp (Primrec.snd.comp h)
  have h' := Primrec.snd.comp (Primrec.snd.comp h)
  have hc := Primrec.fst.comp h'
  have hd := Primrec.fst.comp (Primrec.snd.comp h')
  have hl := Primrec.snd.comp (Primrec.snd.comp h')
  have hx := Primrec.fst.comp hi
  have hu := Primrec.fst.comp (Primrec.snd.comp hi)
  have hr := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hi))
  have hy := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hi))
  have hrow := Primrec.nat_add.comp hu (Primrec.nat_mul.comp hb hx)
  have hcol := Primrec.nat_add.comp hy (Primrec.nat_mul.comp hd hr)
  exact Primrec.ite ((Primrec.nat_lt.comp hx ha).and <| (Primrec.nat_lt.comp hu hb).and <|
    (Primrec.nat_lt.comp hr hc).and (Primrec.nat_lt.comp hy hd))
    (Primrec.list_getElem?.comp hl (Primrec.nat_add.comp hcol
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hc hd) hrow))) (.const none)

@[simp] lemma lookup_fin (W : RationalRelayChannel) (x : Fin W.a) (u : Fin W.b)
    (r : Fin W.c) (y : Fin W.d) :
    W.lookup (x.val, u.val, r.val, y.val) = some (ratToPair (W.W x u r y)) := by
  rw [lookup, ite_eq_left ⟨x.isLt, u.isLt, r.isLt, y.isLt⟩]
  let k := finProdFinEquiv (finProdFinEquiv (x, u), finProdFinEquiv (r, y))
  change W.toRaw.2.2.2.2[k.val]? = _
  rw [toRaw, List.getElem?_ofFn, dite_eq_left k.isLt]
  simp only [Fin.eta, k, Equiv.symm_apply_apply]

/-- A uniform algorithm for the four sizes and each reduced entry suffices to
print the channel. The algorithm's values outside the alphabets do not matter. -/
lemma computable_of_table {α : Type*} [Primcodable α] (f : α → RationalRelayChannel)
    (hdims : Computable fun p => (f p).dims) {table : α → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ}
    (ht : Computable₂ table)
    (hs : ∀ p (x : Fin (f p).a) (u : Fin (f p).b) (r : Fin (f p).c) (y : Fin (f p).d),
      table p (x.val, u.val, r.val, y.val) = ratToPair ((f p).W x u r y)) :
    Computable f := by
  have ha : Computable fun p => (f p).a := Computable.fst.comp hdims
  have hb : Computable fun p => (f p).b := Computable.fst.comp (Computable.snd.comp hdims)
  have hout := Computable.snd.comp (Computable.snd.comp hdims)
  have hc : Computable fun p => (f p).c := Computable.fst.comp hout
  have hd : Computable fun p => (f p).d := Computable.snd.comp hout
  have hcd := Primrec.nat_mul.to_comp.comp hc hd
  have hsize := Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp ha hb) hcd
  let value (p : α) (k : ℕ) :=
    let i := k / ((f p).c * (f p).d)
    let j := k % ((f p).c * (f p).d)
    table p (i / (f p).b, i % (f p).b, j / (f p).d, j % (f p).d)
  have hv : Computable₂ value := by
    have hk : Computable fun t : α × ℕ => t.2 := .snd
    have hi := Primrec.nat_div.to_comp.comp hk (hcd.comp .fst)
    have hj := Primrec.nat_mod.to_comp.comp hk (hcd.comp .fst)
    exact ht.comp .fst ((Primrec.nat_div.to_comp.comp hi (hb.comp .fst)).pair
      ((Primrec.nat_mod.to_comp.comp hi (hb.comp .fst)).pair
        ((Primrec.nat_div.to_comp.comp hj (hd.comp .fst)).pair
          (Primrec.nat_mod.to_comp.comp hj (hd.comp .fst)))))
  have hstep : Computable₂ (fun p (s : ℕ × List (ℕ × ℕ)) => s.2 ++ [value p s.1]) :=
    Computable.list_concat.comp (Computable.snd.comp .snd)
      (hv.comp .fst (Computable.fst.comp .snd))
  have hl : Computable fun p =>
      (List.range ((f p).a * (f p).b * ((f p).c * (f p).d))).map (value p) := by
    refine (Computable.nat_rec hsize (.const []) hstep).of_eq fun p => ?_
    induction (f p).a * (f p).b * ((f p).c * (f p).d) with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  refine (computable_iff f).mpr ((ha.pair (hb.pair (hc.pair (hd.pair hl)))).of_eq fun p => ?_)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  apply List.ext_getElem
  · simp [toRaw]
  · intro k _ hk
    let i : Fin ((f p).a * (f p).b * ((f p).c * (f p).d)) := ⟨k, by simpa [toRaw] using hk⟩
    let xu := finProdFinEquiv.symm (finProdFinEquiv.symm i).1
    let ry := finProdFinEquiv.symm (finProdFinEquiv.symm i).2
    simp only [List.getElem_map, List.getElem_range, toRaw, List.getElem_ofFn]
    exact hs p xu.1 xu.2 ry.1 ry.2

/-- Computing a channel is equivalent to computing its sizes and its entries.
The entry algorithm may return unreduced fractions on the valid indices. -/
theorem computable_iff_table {α : Type*} [Primcodable α] (f : α → RationalRelayChannel) :
    Computable f ↔ (Computable fun p => (f p).dims) ∧
      ∃ table : α → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ, Computable₂ table ∧
        ∀ p (x : Fin (f p).a) (u : Fin (f p).b) (r : Fin (f p).c) (y : Fin (f p).d),
          let q := table p (x.val, u.val, r.val, y.val)
          0 < q.2 ∧ pairToRat q = (f p).W x u r y := by
  constructor
  · intro hf
    refine ⟨primrec_dims.to_comp.comp hf, fun p i => ((f p).lookup i).getD (0, 0), ?_, ?_⟩
    · exact (primrec₂_lookup.to_comp.comp (hf.comp .fst) .snd).option_getD (.const (0, 0))
    intro p x u r y
    simp only [lookup_fin, Option.getD_some]
    exact ⟨Rat.den_pos _, pairToRat_ratToPair _ ((f p).W_nonneg ..)⟩
  · rintro ⟨hdims, table, ht, hs⟩
    refine computable_of_table f hdims (primrec_reduceFraction.to_comp.comp₂ ht) ?_
    intro p x u r y
    obtain ⟨hd, he⟩ := hs p x u r y
    rw [reduceFraction_eq _ hd, he]

end RationalRelayChannel

namespace RatRep

open RationalRelayChannel

private lemma encode_rat (q : ℚ) :
    Encodable.encode q = Nat.pair (Encodable.encode q.num) q.den := rfl

/-- Mathlib encodes a reduced numerator `n ≥ 0` by `2*n` and `-n` by
`2*n - 1`. Both signs of zero therefore give the same code. -/
lemma primrec_encode_toRat : Primrec fun q : RatRep => Encodable.encode q.toRat := by
  have h := primrec_reduceFraction.comp (primrec_num.pair primrec_den)
  have hn := Primrec.nat_double.comp (Primrec.fst.comp h)
  refine (Primrec₂.natPair.comp (Primrec.cond primrec_neg
    (Primrec.nat_sub.comp hn (.const 1)) hn) (Primrec.snd.comp h)).of_eq fun q => ?_
  rw [reduceFraction_eq _ (Nat.succ_pos q.denPred), encode_rat]
  let r := pairToRat (q.num, q.den)
  have hr : 0 ≤ r.num := Rat.num_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  change Nat.pair (bif q.neg then 2 * r.num.toNat - 1 else 2 * r.num.toNat) r.den =
    Nat.pair (Encodable.encode (if q.neg then -r else r).num) (if q.neg then -r else r).den
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r.num = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg hr).symm⟩
  cases q.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, hn]
    rfl
  · simp only [↓reduceIte, Rat.neg_num, Rat.neg_den, hn]
    cases n with
    | zero => rfl
    | succ n =>
      change Nat.pair (2 * n.succ - 1) r.den = Nat.pair (2 * n + 1) r.den
      rw [show 2 * n.succ - 1 = 2 * n + 1 by omega]

/-- Switching between signed triples and Mathlib's `Encodable ℚ` requires
no extra computability assumption on the rational-valued function. -/
theorem computable_ofRat_iff {α : Type*} [Primcodable α] (f : α → ℚ) :
    Computable (fun x => ofRat (f x)) ↔ Computable (fun x => Encodable.encode (f x)) := by
  constructor
  · intro hf
    exact (primrec_encode_toRat.to_comp.comp hf).of_eq fun x => by simp
  · intro hf
    have unpack : Primrec fun p : ℕ × ℕ => mk p.1.bodd (p.1 + 1).div2 (p.2 - 1) :=
      primrec_mk.comp ((Primrec.nat_bodd.comp .fst).pair
        ((Primrec.nat_div2.comp (Primrec.succ.comp .fst)).pair (Primrec.nat_sub.comp .snd (.const 1))))
    refine (unpack.to_comp.comp (Computable.unpair.comp hf)).of_eq fun x => ?_
    rw [encode_rat, Nat.unpair_pair, ofRat]
    cases (f x).num with
    | ofNat n =>
      change mk (2 * n).bodd (2 * n + 1).div2 _ = _
      simp
    | negSucc n =>
      change mk (2 * n + 1).bodd (2 * n + 2).div2 _ = _
      rw [← Nat.mul_succ]
      simp

end RatRep

/-! ## Uniform encoding with variable channel, blocklength and message count -/

namespace RelayCode

-- Count proper prefixes and full words in the same recursion, also for unary alphabets.
private lemma primrec_wordCounts :
    Primrec₂ fun c n : ℕ => ((∑ i : Fin n, c ^ i.val), c ^ n) := by
  have step : Primrec₂ fun c : ℕ => fun p : ℕ × ℕ => (p.1 + p.2, p.2 * c) :=
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp .snd) .fst)
  refine (Primrec.nat_rec (.const (0, 1)) (step.comp₂ .left (Primrec.snd.comp₂ .right))).of_eq ?_
  intro c n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    exact congrArg (fun p : ℕ × ℕ => (p.1 + p.2, p.2 * c)) ih

lemma primrec_validRaw : PrimrecRel fun (W : RationalRelayChannel) (p : ℕ × ℕ × Raw) =>
    ValidRaw W p.1 p.2.1 p.2.2 := by
  have dims : Primrec fun t : RationalRelayChannel × ℕ × ℕ × Raw => t.1.dims :=
    RationalRelayChannel.primrec_dims.comp .fst
  have data : Primrec (@Prod.snd RationalRelayChannel (ℕ × ℕ × Raw)) := .snd
  have hn := Primrec.fst.comp data
  have rest := Primrec.snd.comp data
  have hM := Primrec.fst.comp rest
  have tables := Primrec.snd.comp rest
  have enc := Primrec.fst.comp tables
  have hr := Primrec.fst.comp (Primrec.snd.comp tables)
  have hd := Primrec.snd.comp (Primrec.snd.comp tables)
  have outputs := Primrec.snd.comp (Primrec.snd.comp dims)
  have prefixes := Primrec.fst.comp (primrec_wordCounts.comp (Primrec.fst.comp outputs) hn)
  have words := Primrec.snd.comp (primrec_wordCounts.comp (Primrec.snd.comp outputs) hn)
  have row : PrimrecRel fun (l : List ℕ) (p : ℕ × ℕ) =>
      l.length = p.1 ∧ ∀ x ∈ l, x < p.2 :=
    (Primrec.eq.comp (Primrec.list_length.comp .fst) (Primrec.fst.comp .snd)).and
      (Primrec.nat_lt.forall_mem_list.comp .fst (Primrec.snd.comp .snd))
  exact ((Primrec.eq.comp (Primrec.list_length.comp enc) hM).and
    (row.forall_mem_list.comp enc (hn.pair (Primrec.fst.comp dims)))).and
    ((row.comp hr (prefixes.pair (Primrec.fst.comp (Primrec.snd.comp dims)))).and
      (row.comp hd (words.pair hM)))

/-- Unlike a code in a fixed finite type, a packed code carries its own parameters. -/
structure Packed where
  W : RationalRelayChannel
  n : ℕ
  M : ℕ
  code : RelayCode W n M

namespace Packed

abbrev Raw := RawRelayChannel × ℕ × ℕ × RelayCode.Raw

def toRaw (B : Packed) : Raw := (B.W.toRaw, B.n, B.M, B.code.toRaw)

def ofRaw? (t : Raw) : Option Packed :=
  (RationalRelayChannel.ofRaw? t.1).bind fun W =>
    (RelayCode.ofRaw? W t.2.1 t.2.2.1 t.2.2.2).map (Packed.mk W t.2.1 t.2.2.1)

lemma ofRaw?_eq_some_iff {t : Raw} {B : Packed} : ofRaw? t = some B ↔ B.toRaw = t := by
  constructor
  · intro h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Prod.ext (RationalRelayChannel.ofRaw?_eq_some_iff.mp hW)
      (Prod.ext rfl (Prod.ext rfl (C.ofRaw?_eq_some_iff.mp hC)))
  · rintro rfl
    simp [ofRaw?, toRaw]

@[simp] lemma ofRaw?_toRaw (B : Packed) : ofRaw? B.toRaw = some B :=
  ofRaw?_eq_some_iff.mpr rfl

def ValidRaw (t : Raw) : Prop := (ofRaw? t).isSome

instance : DecidablePred ValidRaw := fun _ => by unfold ValidRaw; infer_instance

lemma primrec_validRaw : PrimrecPred ValidRaw := by
  have hc : Primrec fun t : Raw => RationalRelayChannel.ofRaw? t.1 :=
    RationalRelayChannel.primrec_ofRaw?.comp .fst
  have ht : Primrec₂ fun (t : Raw) (W : RationalRelayChannel) =>
      decide (RelayCode.ValidRaw W t.2.1 t.2.2.1 t.2.2.2) :=
    RelayCode.primrec_validRaw.decide.comp₂ .right (Primrec.snd.comp₂ .left)
  refine (Primrec.eq.comp (Primrec.option_casesOn hc (.const false) ht) (.const true)).of_eq ?_
  intro t
  unfold ValidRaw ofRaw?
  cases RationalRelayChannel.ofRaw? t.1 <;>
    simp [Option.isSome_iff_ne_none, RelayCode.ofRaw?_eq_none_iff]

def equivValidRaw : Packed ≃ {t // ValidRaw t} where
  toFun B := ⟨B.toRaw, by simp [ValidRaw]⟩
  invFun t := (ofRaw? t.1).get t.2
  left_inv B := Option.get_of_eq_some _ B.ofRaw?_toRaw
  right_inv t := Subtype.ext (ofRaw?_eq_some_iff.mp (Option.some_get t.2).symm)

instance : Primcodable {t // ValidRaw t} := Primcodable.subtype primrec_validRaw

instance : Primcodable Packed := Primcodable.ofEquiv _ equivValidRaw

lemma toRaw_injective : Function.Injective toRaw :=
  Subtype.val_injective.comp equivValidRaw.injective

set_option synthInstance.maxSize 512 in
instance : DecidableEq Packed := toRaw_injective.decidableEq

lemma encode_eq (B : Packed) : Encodable.encode B = Encodable.encode B.toRaw := rfl

lemma primrec_mk (W : RationalRelayChannel) (n M : ℕ) : Primrec (Packed.mk W n M) := by
  rw [← Primrec.encode_iff]
  simp_rw [encode_eq]
  exact Primrec.encode.comp ((Primrec.const W.toRaw).pair
    ((Primrec.const n).pair ((Primrec.const M).pair RelayCode.primrec_toRaw)))

lemma primrec_toRaw : Primrec toRaw :=
  Primrec.encode_iff.mp <| Primrec.encode.of_eq fun B => B.encode_eq

lemma primrec_ofRaw? : Primrec ofRaw? :=
  primrec_parser toRaw encode_eq fun _ _ => ofRaw?_eq_some_iff

lemma computable_iff {α : Type*} [Primcodable α] (f : α → Packed) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

/-- A uniform code algorithm can check the channel, sizes and three tables
itself, returning `none` on malformed input. -/
lemma computable_on_raw_iff {β : Type*} [Primcodable β] (f : Packed → β) :
    Computable (fun t => (ofRaw? t).map f) ↔ Computable f :=
  computable_on_tables_iff primrec_toRaw primrec_ofRaw? ofRaw?_toRaw f

lemma primrec_W : Primrec Packed.W :=
  (RationalRelayChannel.primrec_iff _).mpr (Primrec.fst.comp primrec_toRaw)

lemma primrec_n : Primrec Packed.n := Primrec.fst.comp (Primrec.snd.comp primrec_toRaw)

lemma primrec_M : Primrec Packed.M :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_toRaw))

lemma primrec_tables : Primrec fun B : Packed => B.code.toRaw :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_toRaw))

/-! ### Uniform finite-block evaluation -/

open RationalRelayChannel

private lemma primrec_outputs : Primrec fun B : Packed => (B.W.c, B.W.d) :=
  Primrec.snd.comp (Primrec.snd.comp (primrec_dims.comp primrec_W))

private lemma getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

-- Extend the table lookups to natural indices for primitive recursion.
-- On the summation ranges all lookups succeed, as proved in `factor_eq`.
private def factor (B : Packed) (m r y t : ℕ) : ℕ × ℕ :=
  let s := B.code.toRaw
  let i := (∑ j : Fin t, B.W.c ^ j.val) + r % B.W.c ^ t
  (B.W.lookup ((s.1.getD m []).getD t 0, s.2.1.getD i 0,
    r / B.W.c ^ t % B.W.c, y / B.W.d ^ t % B.W.d)).getD (0, 1)

private lemma factor_eq (B : Packed) (m : Fin B.M) (r : Fin (B.W.c ^ B.n))
    (y : Fin (B.W.d ^ B.n)) (t : Fin B.n) :
    factor B m.val r.val y.val t.val =
      ratToPair (B.W.W (B.code.enc m t) (B.code.relayInput (finFunctionFinEquiv.symm r) t)
        (finFunctionFinEquiv.symm r t) (finFunctionFinEquiv.symm y t)) := by
  have hu : B.code.toRaw.2.1.getD ((∑ j : Fin t.val, B.W.c ^ j.val) + r.val % B.W.c ^ t.val) 0 =
      (B.code.relayInput (finFunctionFinEquiv.symm r) t).val := by
    rw [← historyEquiv_prefix B.W.c_pos r t, RelayCode.toRaw, getD_ofFn]
    simp only [equivTables, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  dsimp only [factor]
  rw [hu, RelayCode.toRaw, getD_ofFn, getD_ofFn]
  exact congrArg (fun p => p.getD (0, 1))
    (B.W.lookup_fin (B.code.enc m t) (B.code.relayInput (finFunctionFinEquiv.symm r) t)
      (finFunctionFinEquiv.symm r t) (finFunctionFinEquiv.symm y t))

private lemma primrec_prod {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → ℕ}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec fun a => ∏ i : Fin (k a), f a i.val := by
  have step : Primrec₂ fun a (p : ℕ × ℕ) => p.2 * f a p.1 :=
    Primrec.nat_mul.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec' hk (.const 1) step).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    exact congrArg (· * f a k) ih

private def errorTerm (B : Packed) (m r y : ℕ) : ℕ × ℕ :=
  if B.code.toRaw.2.2.getD y 0 = m then (0, 1)
  else (∏ t : Fin B.n, (factor B m r y t.val).1, ∏ t : Fin B.n, (factor B m r y t.val).2)

private lemma primrec_errorTerm {α : Type} [Primcodable α] {b : α → Packed} {m r y : α → ℕ}
    (hb : Primrec b) (hm : Primrec m) (hr : Primrec r) (hy : Primrec y) :
    Primrec fun a => errorTerm (b a) (m a) (r a) (y a) := by
  have tables := primrec_tables.comp hb
  have dec := (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp tables)) hy
  have hf : Primrec₂ fun a t => factor (b a) (m a) (r a) (y a) t := by
    have hb' : Primrec fun p : α × ℕ => b p.1 := hb.comp .fst
    have hc := Primrec.fst.comp (primrec_outputs.comp hb')
    have hd := Primrec.snd.comp (primrec_outputs.comp hb')
    have counts := primrec_wordCounts.comp hc .snd
    have cpow := Primrec.snd.comp counts
    have dpow := Primrec.snd.comp (primrec_wordCounts.comp hd .snd)
    have hi := Primrec.nat_add.comp (Primrec.fst.comp counts)
      (Primrec.nat_mod.comp (hr.comp .fst) cpow)
    have hx := (Primrec.list_getD 0).comp
      (((Primrec.list_getD []).comp (Primrec.fst.comp tables) hm).comp .fst) Primrec.snd
    have hu := (Primrec.list_getD 0).comp
      ((Primrec.fst.comp (Primrec.snd.comp tables)).comp .fst) hi
    have hr' := Primrec.nat_mod.comp (Primrec.nat_div.comp (hr.comp .fst) cpow) hc
    have hy' := Primrec.nat_mod.comp (Primrec.nat_div.comp (hy.comp .fst) dpow) hd
    exact Primrec.option_getD.comp (primrec₂_lookup.comp (primrec_W.comp hb')
      (hx.pair (hu.pair (hr'.pair hy')))) (.const (0, 1))
  exact Primrec.ite (Primrec.eq.comp dec hm) (.const (0, 1))
    ((primrec_prod (primrec_n.comp hb) (Primrec.fst.comp₂ hf)).pair
      (primrec_prod (primrec_n.comp hb) (Primrec.snd.comp₂ hf)))

private def total (k : ℕ) (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  rowTotal (List.ofFn fun i : Fin k => f i.val)

private lemma primrec_total {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → ℕ × ℕ}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec fun a => total (k a) (f a) := by
  refine primrec_rowTotal.comp ((Primrec.list_map (Primrec.list_range.comp hk) hf).of_eq ?_)
  intro a
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private lemma total_spec {k : ℕ} {f : ℕ → ℕ × ℕ} {g : Fin k → ℚ}
    (h : ∀ i : Fin k, 0 < (f i.val).2 ∧ pairToRat (f i.val) = g i) :
    0 < (total k f).2 ∧ pairToRat (total k f) = ∑ i, g i := by
  obtain ⟨hd, he⟩ := rowTotal_spec (List.ofFn fun i : Fin k => f i.val) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (h i).1)
  rw [List.map_ofFn, List.sum_ofFn] at he
  exact ⟨hd, he.trans (Finset.sum_congr rfl fun i _ => (h i).2)⟩

private def errorSum (B : Packed) : ℕ × ℕ :=
  total B.M fun m => total (B.W.c ^ B.n) fun r => total (B.W.d ^ B.n) (errorTerm B m r)

private lemma primrec_errorSum : Primrec errorSum := by
  have hc := Primrec.snd.comp (primrec_wordCounts.comp (Primrec.fst.comp primrec_outputs) primrec_n)
  have hd := Primrec.snd.comp (primrec_wordCounts.comp (Primrec.snd.comp primrec_outputs) primrec_n)
  unfold errorSum
  refine primrec_total primrec_M (Primrec₂.mk ?_)
  refine primrec_total (hc.comp .fst) (Primrec₂.mk ?_)
  refine primrec_total (hd.comp (Primrec.fst.comp .fst)) (Primrec₂.mk ?_)
  exact primrec_errorTerm (Primrec.fst.comp (Primrec.fst.comp .fst))
    (Primrec.snd.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst) .snd

private lemma errorSum_spec (B : Packed) :
    0 < (errorSum B).2 ∧ pairToRat (errorSum B) =
      ∑ m, ∑ r, ∑ y, if B.code.dec y = m then 0 else B.code.blockProbRat m r y := by
  unfold errorSum
  apply total_spec
  intro m
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := B.W.c) (n := B.n)).symm]
  apply total_spec
  intro r
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := B.W.d) (n := B.n)).symm]
  apply total_spec
  intro y
  have hdec : B.code.toRaw.2.2.getD y.val 0 = (B.code.dec (finFunctionFinEquiv.symm y)).val := by
    rw [RelayCode.toRaw, getD_ofFn]
    rfl
  simp only [errorTerm, hdec, ← Fin.ext_iff]
  split
  · simp [pairToRat]
  · simp only [factor_eq, pairToRat, Nat.cast_prod, ← Finset.prod_div_distrib, blockProbRat]
    exact ⟨Finset.prod_pos fun _ _ => Rat.den_pos _,
      Finset.prod_congr rfl fun _ _ => pairToRat_ratToPair _ (B.W.W_nonneg ..)⟩

/-- One primitive-recursive evaluator for all channels, blocklengths and message counts. -/
lemma primrec_avgErrorRat : Primrec fun B : Packed => RatRep.ofRat B.code.avgErrorRat := by
  have hn := Primrec.fst.comp primrec_errorSum
  have hd := Primrec.nat_mul.comp (Primrec.snd.comp primrec_errorSum) primrec_M
  have hq := primrec_reduceFraction.comp (hn.pair hd)
  refine (RatRep.primrec_mk.comp ((Primrec.const false).pair
    ((Primrec.fst.comp hq).pair (Primrec.nat_sub.comp (Primrec.snd.comp hq) (.const 1))))).of_eq ?_
  intro B
  obtain ⟨h, hs⟩ := errorSum_spec B
  have he : pairToRat ((errorSum B).1, (errorSum B).2 * B.M) = B.code.avgErrorRat := by
    simp only [avgErrorRat, ← hs, pairToRat, div_div, Nat.cast_mul]
  rw [reduceFraction_eq _ (Nat.mul_pos h B.code.message_pos), he]
  have hnum : 0 ≤ B.code.avgErrorRat.num := Rat.num_nonneg.mpr (by
    rw [← he, pairToRat]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simp [RatRep.ofRat, ratToPair, not_lt.mpr hnum,
    show B.code.avgErrorRat.num.toNat = B.code.avgErrorRat.num.natAbs by omega]

lemma primrec_zeroError : PrimrecPred fun B : Packed => B.code.ZeroError := by
  refine (Primrec.eq.comp (RatRep.primrec_num.comp primrec_avgErrorRat) (.const 0)).of_eq ?_
  intro B
  simp [RatRep.ofRat, B.code.zeroError_iff_avgErrorRat_zero]

/-- Reject malformed channel or code tables before evaluating the exact error. -/
def avgErrorRat? (t : Raw) : Option RatRep :=
  (ofRaw? t).map fun B => RatRep.ofRat B.code.avgErrorRat

lemma primrec_avgErrorRat? : Primrec avgErrorRat? :=
  (Primrec.option_map₁ primrec_avgErrorRat).comp primrec_ofRaw?

@[simp] lemma avgErrorRat?_toRaw (B : Packed) :
    avgErrorRat? B.toRaw = some (RatRep.ofRat B.code.avgErrorRat) := by
  simp [avgErrorRat?]

lemma avgErrorRat?_eq_none_iff {t : Raw} : avgErrorRat? t = none ↔ ¬ValidRaw t := by
  simp [avgErrorRat?, ValidRaw, Option.isSome_iff_ne_none]

lemma avgErrorRat?_eq_some_iff {W : RationalRelayChannel} {n M : ℕ} {t : RelayCode.Raw} {q : RatRep} :
    avgErrorRat? (W.toRaw, n, M, t) = some q ↔
      ∃ C : RelayCode W n M, C.toRaw = t ∧ RatRep.ofRat C.avgErrorRat = q := by
  simp [avgErrorRat?, ofRaw?, Option.map_eq_some_iff, RelayCode.ofRaw?_eq_some_iff]

lemma avgErrorRat?_eq_zero_iff {W : RationalRelayChannel} {n M : ℕ} {t : RelayCode.Raw} :
    avgErrorRat? (W.toRaw, n, M, t) = some (RatRep.ofRat 0) ↔
      ∃ C : RelayCode W n M, C.toRaw = t ∧ C.ZeroError := by
  have hi : Function.Injective RatRep.ofRat := Function.LeftInverse.injective RatRep.toRat_ofRat
  simp only [avgErrorRat?_eq_some_iff, hi.eq_iff, zeroError_iff_avgErrorRat_zero]

end Packed

/-- Specialize the uniform evaluator to the three tables of a fixed-size code. -/
lemma primrec_avgErrorRat (W : RationalRelayChannel) (n M : ℕ) :
    Primrec fun C : RelayCode W n M => RatRep.ofRat C.avgErrorRat := by
  simpa only using Packed.primrec_avgErrorRat.comp (Packed.primrec_mk W n M)

lemma primrec_zeroError {W : RationalRelayChannel} {n M : ℕ} : PrimrecPred (@ZeroError W n M) := by
  simpa only using Packed.primrec_zeroError.comp (Packed.primrec_mk W n M)

/-- Uniform verification on untyped tables rejects malformed codes, even at zero error. -/
lemma primrec_zeroErrorRaw : PrimrecRel fun (W : RationalRelayChannel) (p : ℕ × ℕ × Raw) =>
    ∃ C : RelayCode W p.1 p.2.1, C.toRaw = p.2.2 ∧ C.ZeroError :=
  (Primrec.eq.comp (Packed.primrec_avgErrorRat?.comp
    ((RationalRelayChannel.primrec_toRaw.comp .fst).pair .snd))
    (.const (some (RatRep.ofRat 0)))).of_eq fun _ => Packed.avgErrorRat?_eq_zero_iff

end RelayCode

/-! ## Uniform fixed-additive-error problems -/

/-- No single algorithm approximates ordinary capacity on all input sizes. -/
def RelayCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalRelayChannel → RatRep,
      Computable f ∧ ∀ W, |(f W).toReal - RelayCapacity W| ≤ ε

def RelayZeroErrorUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalRelayChannel → RatRep,
      Computable f ∧ ∀ W, |(f W).toReal - RelayZeroErrorCapacity W| ≤ ε

/-- The generator must be computable in the four sizes; the generated program
need only halt with an accurate output on valid channels of those sizes. -/
def NoComputableRelayAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧ ∀ W : RationalRelayChannel,
        ∃ q : RatRep,
          Encodable.encode q ∈ (gen (W.a, W.b, W.c, W.d)).eval (Encodable.encode W) ∧
          |q.toReal - RelayCapacity W| ≤ ε

/-- For either capacity, the typed approximation problem is exactly the
program problem on printed tables with ordinary rational outputs. The program
need only halt on valid inputs and may choose any estimate in the interval. -/
theorem exists_approximation_iff_rat_program (cap : RationalRelayChannel → ℝ) (ε : ℝ) :
    (∃ f : RationalRelayChannel → RatRep, Computable f ∧ ∀ W, |(f W).toReal - cap W| ≤ ε) ↔
      ∃ c : Nat.Partrec.Code, ∀ W : RationalRelayChannel, ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧ |(q : ℝ) - cap W| ≤ ε := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc⟩ := (RationalRelayChannel.computable_iff_program _).mp
      (RatRep.primrec_encode_toRat.to_comp.comp hf)
    exact ⟨c, fun W => ⟨(f W).toRat, hc W, h W⟩⟩
  · rintro ⟨c, h⟩
    choose f hf herr using h
    have hcomp : Computable fun W => Encodable.encode (f W) :=
      (RationalRelayChannel.computable_iff_program _).mpr ⟨c, hf⟩
    refine ⟨fun W => RatRep.ofRat (f W), (RatRep.computable_ofRat_iff f).mpr hcomp, fun W => ?_⟩
    simpa only [RatRep.toReal, RatRep.toRat_ofRat] using herr W

/-- A uniform algorithm can be used at every size. Conversely, the sizes can
be read from the table before running the generated program. -/
theorem noComputableRelayAlphabetFamily_iff :
    NoComputableRelayAlphabetFamily ↔ RelayCapacityUncomputable := by
  constructor
  · rintro h ε hε ⟨f, hf, hspec⟩
    obtain ⟨c, hc⟩ := (RationalRelayChannel.computable_iff_program f).mp hf
    exact h ε hε ⟨fun _ => c, Computable.const c, fun W => ⟨f W, hc W, hspec W⟩⟩
  · rintro h ε hε ⟨gen, hgen, hspec⟩
    choose f hf herr using hspec
    have hp := Nat.Partrec.Code.eval_part.comp
      (hgen.comp RationalRelayChannel.computable_dims) Computable.encode
    exact h ε hε ⟨f, Computable.encode_iff.mp (hp.of_eq_tot hf), herr⟩

end Relay
