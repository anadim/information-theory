module

public import K2.MainTheorem
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
The two models share the same row-major rational tables but differ in which
messages each encoder knows. Neither encoder receives feedback. Rates are in
bits/use. We use the product coupling as in `K2` and prove equivalence with
joint average error under every rational coupling of the two marginals.
The finite-block embeddings compare codes under the very same coupling,
without a loss in the error budget.

Both operational regions are compact. Finite rational nets exist at every
positive tolerance; what fails is computable selection uniformly in the table.
-/

@[expose] public section

namespace ExtraChannels

open K2 (RationalDMBC RatRep)

/-- The positive row count of the table forces both input sizes to be positive. -/
abbrev TwoInputTable :=
  { t : (ℕ × ℕ) × RationalDMBC // t.1.1 * t.1.2 = t.2.a }

namespace TwoInputTable

theorem valid_primrec : PrimrecPred fun t : (ℕ × ℕ) × RationalDMBC =>
    t.1.1 * t.1.2 = t.2.a :=
  Primrec.eq.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp (RationalDMBC.primrec_toRaw.comp Primrec.snd))

instance : Primcodable TwoInputTable := Primcodable.subtype valid_primrec

theorem input_pos (T : TwoInputTable) : 0 < T.val.1.1 ∧ 0 < T.val.1.2 := by
  have h : 0 < T.val.1.1 * T.val.1.2 := T.property.symm ▸ T.val.2.a_pos
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

def toRaw (T : TwoInputTable) := (T.val.1, T.val.2.toRaw)

theorem encode_eq (T : TwoInputTable) :
    Encodable.encode T = Encodable.encode T.toRaw := rfl

private theorem computable_of_run {α β : Type} [Primcodable α] [Primcodable β]
    {P : TwoInputTable → α → Prop} {input : TwoInputTable → β} (hi : Computable input)
    (c : Nat.Partrec.Code) (h : ∀ T, ∃ y, Encodable.encode y ∈ c.eval (Encodable.encode (input T)) ∧
      P T y) : ∃ f : TwoInputTable → α, Computable f ∧ ∀ T, P T (f T) := by
  choose f hf hp using h
  have he : Partrec (fun T => c.eval (Encodable.encode (input T))) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const c) (Computable.encode.comp hi)
  exact ⟨f, Computable.encode_iff.mp (he.of_eq_tot hf), hp⟩

/-- A program may diverge on malformed tables. -/
def HasProgram {α : Type} [Primcodable α] (P : TwoInputTable → α → Prop) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ T : TwoInputTable, ∃ y : α,
    Encodable.encode y ∈ c.eval (Encodable.encode T.toRaw) ∧ P T y

theorem computable_iff_program {α : Type} [Primcodable α] (P : TwoInputTable → α → Prop) :
    (∃ f : TwoInputTable → α, Computable f ∧ ∀ T, P T (f T)) ↔ HasProgram P := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c, fun T => ⟨f T, ?_, h T⟩⟩
    rw [← encode_eq, hc]
    simp
  · rintro ⟨c, h⟩
    exact computable_of_run Computable.id c h

def join (T : TwoInputTable) {n : ℕ}
    (x : Fin n → Fin T.val.1.1) (u : Fin n → Fin T.val.1.2) : Fin n → Fin T.val.2.a :=
  fun i => Fin.cast T.property (finProdFinEquiv (x i, u i))

abbrev embed (W : RationalDMBC) : TwoInputTable := ⟨((W.a, 1), W), Nat.mul_one _⟩

theorem primrec_embed : Primrec embed := by
  have h : Primrec (fun W : RationalDMBC => ((W.a, 1), W)) :=
    ((Primrec.fst.comp RationalDMBC.primrec_toRaw).pair (Primrec.const 1)).pair Primrec.id
  exact (Primrec.subtype_val_iff (hp := valid_primrec) (f := embed)).mp h

theorem computable_embed : Computable embed := primrec_embed.to_comp

@[simp] theorem join_embed (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (u : Fin n → Fin 1) : (embed W).join x u = x := by
  funext i
  apply Fin.ext
  change (u i).val + 1 * (x i).val = (x i).val
  simp

/-- A joint transition table, indexed by the same pair of input letters as `join`.
The marginal equations imply normalization and allow arbitrary output correlation. -/
structure JointLaw (T : TwoInputTable) where
  prob : Fin T.val.2.a → Fin T.val.2.b → Fin T.val.2.c → ℚ
  nonneg : ∀ x y z, 0 ≤ prob x y z
  sum_z : ∀ x y, ∑ z, prob x y z = T.val.2.W_Y x y
  sum_y : ∀ x z, ∑ y, prob x y z = T.val.2.W_Z x z

namespace JointLaw

variable {T : TwoInputTable}

def product (T : TwoInputTable) : JointLaw T where
  prob x y z := T.val.2.W_Y x y * T.val.2.W_Z x z
  nonneg x y z := mul_nonneg (T.val.2.W_Y_nonneg x y) (T.val.2.W_Z_nonneg x z)
  sum_z x y := by rw [← Finset.mul_sum, T.val.2.W_Z_sum_one, mul_one]
  sum_y x z := by rw [← Finset.sum_mul, T.val.2.W_Y_sum_one, one_mul]

/-- Exact rational error on a code with messages grouped by destination. -/
def errorRat (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) : ℚ :=
  1 - (∑ a, ∑ b, ∑ y, ∑ z, if C.decY y = a ∧ C.decZ z = b then
    ∏ i, J.prob (C.enc a b i) (y i) (z i) else 0) / ((A : ℚ) * B)

theorem cast_errorRat (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    (J.errorRat C : ℝ) = C.avgJointErrorWith (fun x y z => J.prob x y z) := by
  simp only [errorRat, K2.Code.avgJointErrorWith, K2.blockProbWith, Rat.cast_sub, Rat.cast_one,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℝ)),
    Rat.cast_zero, Rat.cast_prod]

theorem product_errorRat {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    ((product T).errorRat C : ℝ) = C.avgJointError := by
  simp only [cast_errorRat, product, Rat.cast_mul, K2.Code.avgJointErrorWith, K2.blockProbWith,
    K2.Code.avgJointError, K2.Code.avgJointSuccess, K2.Code.jointSuccessProb,
    RationalDMBC.blockProbJoint, RationalDMBC.probJoint, RationalDMBC.probY,
    RationalDMBC.probZ, Nat.cast_mul, ← div_eq_inv_mul]

/-- Coupling changes the finite-block error by at most a factor of two in
either direction, without changing either encoder or either decoder. -/
theorem error_bounds (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    C.avgJointError ≤ 2 * (J.errorRat C : ℝ) ∧ (J.errorRat C : ℝ) ≤ 2 * C.avgJointError := by
  have ha := Nat.zero_lt_of_lt (C.decY (fun _ => ⟨0, T.val.2.b_pos⟩)).isLt
  have hb := Nat.zero_lt_of_lt (C.decZ (fun _ => ⟨0, T.val.2.c_pos⟩)).isLt
  rw [cast_errorRat]
  obtain ⟨hy, hz, hu⟩ := C.avgJointErrorWith_bounds ha hb (fun x y z => J.prob x y z)
    (fun x y z => Rat.cast_nonneg.mpr (J.nonneg x y z))
    (fun x y => by rw [← Rat.cast_sum, J.sum_z]; rfl)
    (fun x z => by rw [← Rat.cast_sum, J.sum_y]; rfl)
  constructor
  · linarith only [hy, hz, C.avgJointError_le_add]
  · linarith only [hu, C.avgErrorY_le_avgJointError, C.avgErrorZ_le_avgJointError]

theorem errorRat_eq_zero_iff (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    J.errorRat C = 0 ↔ C.avgJointError = 0 := by
  rw [← Rat.cast_eq_zero (α := ℝ)]
  obtain ⟨h₁, h₂⟩ := J.error_bounds C
  have h₀ := C.avgJointError_nonneg
  constructor <;> intro h <;> linarith

theorem errorRat_nonneg (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    0 ≤ J.errorRat C := by
  have h : 0 ≤ (J.errorRat C : ℝ) := by
    linarith only [C.avgJointError_nonneg, (J.error_bounds C).1]
  exact_mod_cast h

theorem errorRat_le_zero_iff (J : JointLaw T) {n A B : ℕ} (C : K2.Code T.val.2 n A B) :
    J.errorRat C ≤ 0 ↔ C.avgJointError = 0 := by
  rw [← J.errorRat_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (J.errorRat_nonneg C), fun h => h.le⟩

/-- Only the dimensions and the entries of the joint table are printed,
not the marginals or any proofs. Rows are ordered by input pair, then Y, then Z. -/
def toRaw (J : JointLaw T) :=
  (T.val.1, (T.val.2.b, T.val.2.c),
    List.ofFn fun x => List.ofFn fun y => List.ofFn fun z => K2.ratToPair (J.prob x y z))

private def mulEntry (p q : ℕ × ℕ) := K2.reduceFrac (p.1 * q.1, p.2 * q.2)

private theorem mulEntry_spec {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    mulEntry (K2.ratToPair p) (K2.ratToPair q) = K2.ratToPair (p * q) := by
  have div_eq (r : ℚ) (hr : 0 ≤ r) :
      ((K2.ratToPair r).1 : ℚ) / (K2.ratToPair r).2 = r := by
    obtain ⟨hd, hc⟩ := K2.ratToPair_valid r hr
    rw [← K2.pairToRat_eq_div _ hd hc, K2.pairToRat_ratToPair _ hr]
  have hd : 0 < (K2.ratToPair p).2 * (K2.ratToPair q).2 := Nat.mul_pos p.den_pos q.den_pos
  rw [mulEntry, K2.reduceFrac_eq_ratToPair _ _ hd,
    Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, div_eq p hp, div_eq q hq]

private def outer (l r : List (ℕ × ℕ)) := l.map fun p => r.map (mulEntry p)

private theorem primrec_outer : Primrec₂ outer := by
  open Primrec in
    have hm : Primrec₂ mulEntry := K2.primrec_reduceFrac.comp
      ((nat_mul.comp (fst.comp fst) (fst.comp snd)).pair
        (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    exact list_map fst (list_map (snd.comp fst) (hm.comp (snd.comp fst) snd).to₂).to₂

theorem primrec_product_raw : Primrec (fun T : TwoInputTable => (product T).toRaw) := by
  have ht : Primrec (fun T : TwoInputTable => T.val) := Primrec.subtype_val (hp := valid_primrec)
  have hr := RationalDMBC.primrec_toRaw.comp (Primrec.snd.comp ht)
  have ha := Primrec.fst.comp hr
  have hb := Primrec.fst.comp (Primrec.snd.comp hr)
  have hc := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  have hl := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr))
  have row {f : TwoInputTable → List (ℕ × ℕ)} {d : TwoInputTable → ℕ}
      (hf : Primrec f) (hd : Primrec d) :
      Primrec (fun p : TwoInputTable × ℕ => ((f p.1).drop (p.2 * d p.1)).take (d p.1)) :=
    Primrec.list_take.comp (hd.comp Primrec.fst)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp Primrec.snd (hd.comp Primrec.fst))
        (hf.comp Primrec.fst))
  have hrows := Primrec.list_map (Primrec.list_range.comp ha)
    (primrec_outer.comp (row (Primrec.fst.comp hl) hb) (row (Primrec.snd.comp hl) hc)).to₂
  refine ((Primrec.fst.comp ht).pair ((hb.pair hc).pair hrows)).of_eq fun T => ?_
  dsimp only [toRaw, RationalDMBC.toRaw]
  refine Prod.ext rfl (Prod.ext rfl (List.ext_getElem (by simp) ?_))
  intro i _ hi
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let x : Fin T.val.2.a := ⟨i, hi⟩
  rw [K2.drop_take_ofFn_matrix _ (b := T.val.2.b) List.length_ofFn x,
    K2.drop_take_ofFn_matrix _ (b := T.val.2.c) List.length_ofFn x]
  simp only [outer, List.map_ofFn, Function.comp_def,
    List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, product]
  exact congrArg List.ofFn (funext fun y => congrArg List.ofFn (funext fun z =>
    mulEntry_spec (T.val.2.W_Y_nonneg x y) (T.val.2.W_Z_nonneg x z)))

end JointLaw

/-- A partial program receiving a full joint transition tensor instead of its marginals. -/
def HasJointProgram {α : Type} [Primcodable α] (P : TwoInputTable → α → Prop) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ T : TwoInputTable, ∀ J : JointLaw T, ∃ y : α,
    Encodable.encode y ∈ c.eval (Encodable.encode J.toRaw) ∧ P T y

theorem computable_of_jointProgram {α : Type} [Primcodable α] {P : TwoInputTable → α → Prop}
    (h : HasJointProgram P) : ∃ f : TwoInputTable → α, Computable f ∧ ∀ T, P T (f T) := by
  obtain ⟨c, hc⟩ := h
  exact computable_of_run JointLaw.primrec_product_raw.to_comp c fun T => hc T (JointLaw.product T)

end TwoInputTable

open TwoInputTable (embed computable_embed)

abbrev CognitiveIC := TwoInputTable
abbrev XChannel2x2 := TwoInputTable

/-- Both receivers must decode correctly on the entire positive-probability support. -/
def BroadcastZeroError {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) : Prop :=
  ∀ a b y z, 0 < W.blockProbJoint (C.enc a b) y z → C.decY y = a ∧ C.decZ z = b

theorem broadcastZeroError_iff {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) :
    BroadcastZeroError C ↔ C.avgJointError = 0 := by
  have ha := Nat.zero_lt_of_lt (C.decY (fun _ => ⟨0, W.b_pos⟩)).isLt
  have hb := Nat.zero_lt_of_lt (C.decZ (fun _ => ⟨0, W.c_pos⟩)).isLt
  have hp : (↑(A * B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos ha hb).ne'
  have ht : (∑ a, ∑ b, ∑ y, ∑ z, W.blockProbJoint (C.enc a b) y z) = (↑(A * B) : ℝ) := by
    simp [RationalDMBC.blockProbJoint_eq_mul, ← Finset.mul_sum, W.sum_blockProbZ, W.sum_blockProbY]
  have h0 (a b y z) : 0 ≤ W.blockProbJoint (C.enc a b) y z :=
    Finset.prod_nonneg fun _ _ => W.probJoint_nonneg ..
  have hz (a b y z) : (if C.decY y = a ∧ C.decZ z = b then W.blockProbJoint (C.enc a b) y z
      else 0) ≤ W.blockProbJoint (C.enc a b) y z := by
    split <;> [exact le_rfl; exact h0 ..]
  have hy (a b y) := Finset.sum_le_sum (s := Finset.univ) fun z _ => hz a b y z
  have hj (a b) := Finset.sum_le_sum (s := Finset.univ) fun y _ => hy a b y
  have hi (a) := Finset.sum_le_sum (s := Finset.univ) fun b _ => hj a b
  rw [K2.Code.avgJointError, sub_eq_zero, eq_comm, K2.Code.avgJointSuccess,
    ← div_eq_inv_mul, div_eq_one_iff_eq hp, ← ht]
  simp only [K2.Code.jointSuccessProb, Finset.sum_eq_sum_iff_of_le (fun a _ => hi a),
    Finset.sum_eq_sum_iff_of_le (fun b _ => hj _ b), Finset.sum_eq_sum_iff_of_le (fun y _ => hy _ _ y),
    Finset.sum_eq_sum_iff_of_le (fun z _ => hz _ _ _ z), Finset.mem_univ, forall_true_left]
  constructor
  · intro h a b y z
    split
    · rfl
    · rename_i he
      exact le_antisymm (h0 ..) (le_of_not_gt fun hpos => he (h a b y z hpos))
  · intro h a b y z hpos
    by_contra he
    exact hpos.ne (by simpa only [ite_eq_right he] using h a b y z)

private theorem dense_ratRep : DenseRange RatRep.toReal := by
  intro x
  refine closure_mono ?_ ((Rat.denseRange_cast (𝕜 := ℝ)) x)
  rintro _ ⟨q, rfl⟩
  refine ⟨⟨decide (q.num < 0), q.num.natAbs, q.den - 1⟩, ?_⟩
  rw [Rat.cast_def]
  have hn (n : ℕ) : ¬ (n : ℤ) < 0 := (Int.natCast_nonneg n).not_gt
  cases q.num <;>
    simp [RatRep.toReal, RatRep.toRat, RatRep.den, Nat.sub_add_cancel q.den_pos, hn]
  ring

private theorem exists_net {α β : Type} [MetricSpace α] {S : Set α} (hs : IsCompact S)
    {f : β → α} (hf : DenseRange f) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List β, (∀ x ∈ S, ∃ p ∈ L, dist x (f p) ≤ ε) ∧
      (∀ p ∈ L, ∃ x ∈ S, dist x (f p) ≤ ε) := by
  choose p hp using fun x : S => Metric.denseRange_iff.mp hf x ε hε
  have cover : S ⊆ ⋃ x : S, Metric.ball (f (p x)) ε :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball.mpr (hp ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cover
  refine ⟨t.toList.map p, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨p y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, (Metric.mem_ball.mp hxy).le⟩
  · intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨x, x.property, (hp x).le⟩

/-- Real Hausdorff distance alone would also accept the empty list. -/
private theorem net_iff_hausdorff {α β : Type} [MetricSpace α] {S : Set α}
    (hs : IsCompact S) (hne : S.Nonempty) (f : β → α) (L : List β) (ε : ℝ) :
    ((∀ x ∈ S, ∃ p ∈ L, dist x (f p) ≤ ε) ∧ (∀ p ∈ L, ∃ x ∈ S, dist x (f p) ≤ ε)) ↔
      L ≠ [] ∧ Metric.hausdorffDist S (f '' {p | p ∈ L}) ≤ ε := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨_, hp, hd⟩ := h₁ x hx
    refine ⟨List.ne_nil_of_mem hp, Metric.hausdorffDist_le_of_mem_dist (dist_nonneg.trans hd) ?_ ?_⟩
    · intro y hy
      obtain ⟨q, hq, he⟩ := h₁ y hy
      exact ⟨_, ⟨q, hq, rfl⟩, he⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨y, hy, he⟩ := h₂ q hq
      exact ⟨y, hy, (dist_comm _ _).trans_le he⟩
  · rintro ⟨hL, hd⟩
    have hn : (f '' {p | p ∈ L}).Nonempty := Set.image_nonempty.mpr (L.exists_mem_of_ne_nil hL)
    have ht := (L.finite_toSet.image f).isCompact
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne hn hs.isBounded ht.isBounded
    constructor
    · intro x hx
      obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := ht.exists_infDist_eq_dist hn x
      exact ⟨p, hp, he.symm.trans_le ((Metric.infDist_le_hausdorffDist_of_mem hx hfin).trans hd)⟩
    · intro p hp
      have hm : f p ∈ f '' {p | p ∈ L} := ⟨p, hp, rfl⟩
      obtain ⟨x, hx, he⟩ := hs.exists_infDist_eq_dist hne (f p)
      rw [Metric.hausdorffEDist_comm] at hfin
      rw [Metric.hausdorffDist_comm] at hd
      have hu := (Metric.infDist_le_hausdorffDist_of_mem hm hfin).trans hd
      exact ⟨x, hx, by rwa [he, dist_comm] at hu⟩

namespace CognitiveIC

structure Code (T : CognitiveIC) (n A B : ℕ) where
  enc1 : Fin A → Fin B → Fin n → Fin T.val.1.1
  enc2 : Fin B → Fin n → Fin T.val.1.2
  decY : (Fin n → Fin T.val.2.b) → Fin A
  decZ : (Fin n → Fin T.val.2.c) → Fin B

def Code.paired {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B) :
    K2.Code T.val.2 n A B :=
  ⟨fun a b => T.join (C.enc1 a b) (C.enc2 b), C.decY, C.decZ⟩

noncomputable def Code.avgJointError {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B) : ℝ :=
  C.paired.avgJointError

def Code.ZeroError {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B) : Prop :=
  BroadcastZeroError C.paired

theorem Code.zeroError_iff_avgJointError_zero {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B) :
    C.ZeroError ↔ C.avgJointError = 0 := broadcastZeroError_iff C.paired

theorem Code.zeroError_iff_joint {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B)
    (J : TwoInputTable.JointLaw T) : C.ZeroError ↔ J.errorRat C.paired = 0 := by
  rw [J.errorRat_eq_zero_iff]
  exact C.zeroError_iff_avgJointError_zero

instance {T : CognitiveIC} {n A B : ℕ} (C : Code T n A B) : Decidable C.ZeroError :=
  decidable_of_iff _ (C.zeroError_iff_joint (.product T)).symm

def CapacityRegion (T : CognitiveIC) : Set (ℝ × ℝ) :=
  { R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ (A B : ℕ) (C : Code T n A B), 0 < A ∧ 0 < B ∧
      R.1 - ε ≤ Real.logb 2 A / n ∧ R.2 - ε ≤ Real.logb 2 B / n ∧ C.avgJointError ≤ ε }

noncomputable def SumCapacity (T : CognitiveIC) : ℝ :=
  sSup {s | ∃ R ∈ CapacityRegion T, s = R.1 + R.2}

theorem zero_mem (T : CognitiveIC) : (0, 0) ∈ CapacityRegion T := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : Code T n 1 1 := ⟨fun _ _ _ => ⟨0, T.input_pos.1⟩, fun _ _ => ⟨0, T.input_pos.2⟩,
    fun _ => 0, fun _ => 0⟩
  have h : C.ZeroError := fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ⟨1, 1, C, Nat.one_pos, Nat.one_pos, by simp [hε.le], by simp [hε.le],
    (C.zeroError_iff_avgJointError_zero.mp h).le.trans hε.le⟩

theorem paired_mem {T : CognitiveIC} {R : ℝ × ℝ} (hR : R ∈ CapacityRegion T) :
    K2.InCapacityRegion T.val.2 R := by
  obtain ⟨h₁, h₂, h⟩ := hR
  refine ⟨h₁, h₂, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn hp => ?_⟩
  obtain ⟨A, B, C, ha, hb, ra, rb, he⟩ := hN n hn hp
  exact ⟨A, B, C.paired, ha, hb, ra, rb, he⟩

theorem isCompact_capacityRegion (T : CognitiveIC) : IsCompact (CapacityRegion T) := by
  have hb : CapacityRegion T ⊆ Set.Icc (0, 0)
      (Real.logb 2 T.val.2.b, Real.logb 2 T.val.2.c) := fun _ h =>
    ⟨⟨h.1, h.2.1⟩, K2.inCapacityRegion_le_logb_left (paired_mem h),
      K2.inCapacityRegion_le_logb_right (paired_mem h)⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hb
  rw [← closure_subset_iff_isClosed]
  intro R hR
  have h₀ := (closure_minimal hb isClosed_Icc hR).1
  refine ⟨h₀.1, h₀.2, fun ε hε => ?_⟩
  obtain ⟨S, hS, hd⟩ := Metric.mem_closure_iff.mp hR (ε / 2) (half_pos hε)
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] at hd
  obtain ⟨N, hN⟩ := hS.2.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hp => ?_⟩
  obtain ⟨A, B, C, ha, hb, ra, rb, he⟩ := hN n hn hp
  exact ⟨A, B, C, ha, hb, by linarith only [ra, hd.1.2], by linarith only [rb, hd.2.2],
    he.trans (half_le_self hε.le)⟩

theorem isGreatest_sumCapacity (T : CognitiveIC) :
    IsGreatest {s | ∃ R ∈ CapacityRegion T, s = R.1 + R.2} (SumCapacity T) := by
  refine IsCompact.isGreatest_sSup ?_ ⟨_, _, zero_mem T, rfl⟩
  convert (isCompact_capacityRegion T).image (f := fun R => R.1 + R.2) (by fun_prop) using 1
  ext s
  simp [eq_comm]

theorem isLUB_sumCapacity (T : CognitiveIC) :
    IsLUB {s | ∃ R ∈ CapacityRegion T, s = R.1 + R.2} (SumCapacity T) :=
  (isGreatest_sumCapacity T).isLUB

theorem capacityRegion_iff_joint {T : CognitiveIC} (J : TwoInputTable.JointLaw T) (R : ℝ × ℝ) :
    R ∈ CapacityRegion T ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ (A B : ℕ) (C : Code T n A B), 0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 A / n ∧ R.2 - ε ≤ Real.logb 2 B / n ∧
        (J.errorRat C.paired : ℝ) ≤ ε := by
  constructor
  all_goals
    rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁, h₂, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn hp => ?_⟩
    obtain ⟨A, B, C, ha, hb, ra, rb, he⟩ := hN n hn hp
    refine ⟨A, B, C, ha, hb, by linarith, by linarith, ?_⟩
  · rw [Code.avgJointError] at he
    linarith only [he, (J.error_bounds C.paired).2]
  · rw [Code.avgJointError]
    linarith only [he, (J.error_bounds C.paired).1]

def liftCode {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) :
    Code (embed W) n A B := ⟨C.enc, fun _ _ => (0 : Fin 1), C.decY, C.decZ⟩

theorem paired_liftCode {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) :
    (liftCode C).paired = C := by
  have hj : (fun a b => (embed W).join (C.enc a b) (fun _ => (0 : Fin 1))) = C.enc :=
    funext fun a => funext fun b => TwoInputTable.join_embed W _ _
  exact congrArg (fun e => K2.Code.mk e C.decY C.decZ) hj

theorem finiteBlock_embed (W : RationalDMBC) (J : TwoInputTable.JointLaw (embed W))
    (n A B : ℕ) (ε : ℚ) :
    (∃ C : Code (embed W) n A B, J.errorRat C.paired ≤ ε) ↔
    ∃ C : K2.Code W n A B, J.errorRat C ≤ ε := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C.paired, h⟩
  · rintro ⟨C, h⟩
    exact ⟨liftCode C, by rwa [paired_liftCode]⟩

theorem zeroError_embed (W : RationalDMBC) (n A B : ℕ) :
    (∃ C : Code (embed W) n A B, C.ZeroError) ↔
    ∃ C : K2.Code W n A B, BroadcastZeroError C := by
  simp only [Code.ZeroError, broadcastZeroError_iff]
  simpa only [TwoInputTable.JointLaw.errorRat_le_zero_iff] using
    finiteBlock_embed W (.product (embed W)) n A B 0

theorem capacityRegion_embed (W : RationalDMBC) :
    CapacityRegion (embed W) = K2.CapacityRegion W := by
  ext R
  refine ⟨paired_mem, ?_⟩
  rintro ⟨h₁, h₂, h⟩
  refine ⟨h₁, h₂, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn hp => ?_⟩
  obtain ⟨A, B, C, ha, hb, ra, rb, he⟩ := hN n hn hp
  refine ⟨A, B, liftCode C, ha, hb, ra, rb, ?_⟩
  rwa [Code.avgJointError, paired_liftCode]

theorem sumCapacity_embed (W : RationalDMBC) : SumCapacity (embed W) = K2.SumCapacity W := by
  rw [SumCapacity, capacityRegion_embed]
  rfl

def ApproximatesCapacityRegion (T : CognitiveIC) (L : List (RatRep × RatRep)) (ε : ℝ) : Prop :=
  (∀ R ∈ CapacityRegion T, ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L, ∃ R ∈ CapacityRegion T, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

theorem exists_approximation (T : CognitiveIC) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ApproximatesCapacityRegion T L ε := by
  simpa only [ApproximatesCapacityRegion, Prod.dist_eq, Real.dist_eq, Prod.map, max_le_iff] using
    exists_net (isCompact_capacityRegion T) (dense_ratRep.prodMap dense_ratRep) hε

theorem approximates_iff_hausdorff (T : CognitiveIC) (L : List (RatRep × RatRep)) (ε : ℝ) :
    ApproximatesCapacityRegion T L ε ↔ L ≠ [] ∧
      Metric.hausdorffDist (CapacityRegion T)
        (Prod.map RatRep.toReal RatRep.toReal '' {p | p ∈ L}) ≤ ε := by
  simpa only [ApproximatesCapacityRegion, Prod.dist_eq, Real.dist_eq, Prod.map, max_le_iff] using
    net_iff_hausdorff (isCompact_capacityRegion T) ⟨_, zero_mem T⟩
      (Prod.map RatRep.toReal RatRep.toReal) L ε

end CognitiveIC

theorem cognitiveIC_sum_capacity_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : CognitiveIC → RatRep,
      Computable f ∧ ∀ T, |(f T).toReal - CognitiveIC.SumCapacity T| ≤ ε := by
  intro ε hε ⟨f, hf, h⟩
  apply K2.K2_sum_capacity_uncomputable ε hε
  exact ⟨f ∘ embed, hf.comp computable_embed, fun W => by
    simpa only [Function.comp_apply, CognitiveIC.sumCapacity_embed] using h (embed W)⟩

theorem cognitiveIC_capacity_region_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : CognitiveIC → List (RatRep × RatRep),
      Computable f ∧ ∀ T, CognitiveIC.ApproximatesCapacityRegion T (f T) ε := by
  intro ε hε ⟨f, hf, h⟩
  apply K2.K2_capacity_region_uncomputable ε hε
  refine ⟨f ∘ embed, hf.comp computable_embed, fun W => ?_⟩
  have hw := h (embed W)
  rw [CognitiveIC.ApproximatesCapacityRegion, CognitiveIC.capacityRegion_embed] at hw
  exact hw

theorem cognitiveIC_no_program (ε : ℝ) (hε : 0 < ε) :
    (¬ TwoInputTable.HasProgram (fun T (q : RatRep) => |q.toReal - CognitiveIC.SumCapacity T| ≤ ε)) ∧
    ¬ TwoInputTable.HasProgram (fun T L => CognitiveIC.ApproximatesCapacityRegion T L ε) := by
  rw [← TwoInputTable.computable_iff_program, ← TwoInputTable.computable_iff_program]
  exact ⟨cognitiveIC_sum_capacity_uncomputable ε hε, cognitiveIC_capacity_region_uncomputable ε hε⟩

theorem cognitiveIC_no_joint_program (ε : ℝ) (hε : 0 < ε) :
    (¬ TwoInputTable.HasJointProgram (fun T (q : RatRep) => |q.toReal - CognitiveIC.SumCapacity T| ≤ ε)) ∧
    ¬ TwoInputTable.HasJointProgram (fun T L => CognitiveIC.ApproximatesCapacityRegion T L ε) :=
  ⟨fun h => cognitiveIC_sum_capacity_uncomputable ε hε (TwoInputTable.computable_of_jointProgram h),
   fun h => cognitiveIC_capacity_region_uncomputable ε hε (TwoInputTable.computable_of_jointProgram h)⟩

namespace XChannel2x2

/-- In row order: A = M11, B = M12, U = M21, V = M22. -/
structure Code (T : XChannel2x2) (n A B U V : ℕ) where
  enc1 : Fin A → Fin B → Fin n → Fin T.val.1.1
  enc2 : Fin U → Fin V → Fin n → Fin T.val.1.2
  decY : (Fin n → Fin T.val.2.b) → Fin A × Fin U
  decZ : (Fin n → Fin T.val.2.c) → Fin B × Fin V

namespace Code

variable {T : XChannel2x2} {n A B U V : ℕ}

/-- Sum over the second row of independent messages, conditional on the first
row and with the two received words fixed in the success test. -/
noncomputable def mass (C : Code T n A B U V) (a : Fin A) (b : Fin B)
    (y : Fin n → Fin T.val.2.b) (z : Fin n → Fin T.val.2.c) : ℝ :=
  ∑ u : Fin U, if (C.decY y).2 = u then
    ∑ v : Fin V, if (C.decZ z).2 = v then
      T.val.2.blockProbJoint (T.join (C.enc1 a b) (C.enc2 u v)) y z
    else 0
  else 0

noncomputable def avgJointError (C : Code T n A B U V) : ℝ :=
  1 - ((U * V : ℕ) : ℝ)⁻¹ * (((A * B : ℕ) : ℝ)⁻¹ *
    ∑ a : Fin A, ∑ b : Fin B, ∑ y : Fin n → Fin T.val.2.b, ∑ z : Fin n → Fin T.val.2.c,
      if (C.decY y).1 = a ∧ (C.decZ z).1 = b then C.mass a b y z else 0)

/-- Group the independent messages by destination, without giving either
encoder access to the other sender's messages. -/
def paired (C : Code T n A B U V) : K2.Code T.val.2 n (A * U) (B * V) where
  enc i j :=
    let au := finProdFinEquiv.symm i
    let bv := finProdFinEquiv.symm j
    T.join (C.enc1 au.1 bv.1) (C.enc2 au.2 bv.2)
  decY y := finProdFinEquiv (C.decY y)
  decZ z := finProdFinEquiv (C.decZ z)

private theorem success_sum {I J Y Z R : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype Z]
    [DecidableEq I] [DecidableEq J] [AddCommMonoid R]
    (d : Y → I) (e : Z → J) (p : I → J → Y → Z → R) :
    (∑ i, ∑ j, ∑ y, ∑ z, if d y = i ∧ e z = j then p i j y z else 0) =
      ∑ y, ∑ z, p (d y) (e z) y z := by
  rw [← Fintype.sum_prod_type']
  simp_rw [← Fintype.sum_prod_type' (α₁ := Y) (α₂ := Z)]
  rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel]

theorem avgJointError_eq_paired (C : Code T n A B U V) :
    C.avgJointError = C.paired.avgJointError := by
  unfold avgJointError K2.Code.avgJointError K2.Code.avgJointSuccess K2.Code.jointSuccessProb
  rw [success_sum, success_sum, ← mul_assoc, ← mul_inv, ← Nat.cast_mul,
    show U * V * (A * B) = A * U * (B * V) by ac_rfl]
  simp only [paired, mass, Equiv.symm_apply_apply, Fintype.sum_ite_eq]

def ZeroError (C : Code T n A B U V) : Prop :=
  ∀ a u b v y z, 0 < T.val.2.blockProbJoint (T.join (C.enc1 a b) (C.enc2 u v)) y z →
    C.decY y = (a, u) ∧ C.decZ z = (b, v)

theorem zeroError_iff_avgJointError_zero (C : Code T n A B U V) :
    C.ZeroError ↔ C.avgJointError = 0 := by
  rw [avgJointError_eq_paired, ← broadcastZeroError_iff]
  simp only [BroadcastZeroError, ← finProdFinEquiv.forall_congr_right, Prod.forall,
    paired, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, ZeroError]

theorem zeroError_iff_joint (C : Code T n A B U V) (J : TwoInputTable.JointLaw T) :
    C.ZeroError ↔ J.errorRat C.paired = 0 := by
  rw [zeroError_iff_avgJointError_zero, avgJointError_eq_paired, J.errorRat_eq_zero_iff]

instance (C : Code T n A B U V) : Decidable C.ZeroError :=
  decidable_of_iff _ (C.zeroError_iff_joint (.product T)).symm

variable {W : RationalDMBC}

def project (C : Code (embed W) n A B U V) : K2.Code W n A B :=
  ⟨C.enc1, fun y => (C.decY y).1, fun z => (C.decZ z).1⟩

/-- For any output coupling, each received pair fixes exactly one second-row
guess. The singleton input makes its probability independent of that guess. -/
theorem errorRat_embed (C : Code (embed W) n A B U V) (J : TwoInputTable.JointLaw (embed W)) :
    J.errorRat C.paired = 1 - (1 - J.errorRat C.project) / (↑(U * V) : ℚ) := by
  unfold TwoInputTable.JointLaw.errorRat
  rw [success_sum, success_sum, sub_sub_cancel, div_div]
  simp only [paired, project, Equiv.symm_apply_apply, TwoInputTable.join_embed, Nat.cast_mul]
  rw [show (A : ℚ) * U * ((B : ℚ) * V) = (A : ℚ) * B * ((U : ℚ) * V) by ac_rfl]

theorem error_embed (C : Code (embed W) n A B U V) :
    C.avgJointError = 1 - ((U * V : ℕ) : ℝ)⁻¹ * C.project.avgJointSuccess := by
  rw [avgJointError_eq_paired, ← TwoInputTable.JointLaw.product_errorRat (T := embed W),
    errorRat_embed]
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
    TwoInputTable.JointLaw.product_errorRat, K2.Code.avgJointError, sub_sub_cancel]
  rw [div_eq_inv_mul]

theorem singleton_of_reliable_joint (C : Code (embed W) n A B U V)
    (J : TwoInputTable.JointLaw (embed W)) (hu : 0 < U) (hv : 0 < V)
    (he : J.errorRat C.paired < 1 / 2) : U = 1 ∧ V = 1 := by
  rw [errorRat_embed] at he
  have hp : (0 : ℚ) < ↑(U * V) := Nat.cast_pos.mpr (Nat.mul_pos hu hv)
  have hs : (1 / 2 : ℚ) < (1 - J.errorRat C.project) / ↑(U * V) := by linarith
  rw [lt_div_iff₀ hp] at hs
  have hlt : (↑(U * V) : ℚ) < 2 := by linarith only [hs, J.errorRat_nonneg C.project]
  have hnat : U * V < 2 := by exact_mod_cast hlt
  have hU := Nat.le_mul_of_pos_right U hv
  have hV := Nat.le_mul_of_pos_left V hu
  omega

theorem singleton_of_reliable (C : Code (embed W) n A B U V)
    (hu : 0 < U) (hv : 0 < V) (he : C.avgJointError < 1 / 2) : U = 1 ∧ V = 1 := by
  apply C.singleton_of_reliable_joint (.product (embed W)) hu hv
  rw [← Rat.cast_lt (K := ℝ), TwoInputTable.JointLaw.product_errorRat,
    ← avgJointError_eq_paired, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  exact he

end Code

abbrev Rates := (ℝ × ℝ) × ℝ × ℝ
abbrev Point := (RatRep × RatRep) × RatRep × RatRep

def CapacityRegion (T : XChannel2x2) : Set Rates :=
  { R | 0 ≤ R.1.1 ∧ 0 ≤ R.1.2 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (A B U V : ℕ) (C : Code T n A B U V), 0 < A ∧ 0 < B ∧ 0 < U ∧ 0 < V ∧
        R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
        R.2.1 - ε ≤ Real.logb 2 U / n ∧ R.2.2 - ε ≤ Real.logb 2 V / n ∧
        C.avgJointError ≤ ε }

noncomputable def SumCapacity (T : XChannel2x2) : ℝ :=
  sSup {s | ∃ R ∈ CapacityRegion T, s = R.1.1 + R.1.2 + R.2.1 + R.2.2}

theorem zero_mem (T : XChannel2x2) : ((0, 0), 0, 0) ∈ CapacityRegion T := by
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : Code T n 1 1 1 1 := ⟨fun _ _ _ => ⟨0, T.input_pos.1⟩,
    fun _ _ _ => ⟨0, T.input_pos.2⟩, fun _ => (0, 0), fun _ => (0, 0)⟩
  have h : C.ZeroError := fun _ _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ⟨1, 1, 1, 1, C, Nat.one_pos, Nat.one_pos, Nat.one_pos, Nat.one_pos,
    by simp [hε.le], by simp [hε.le], by simp [hε.le], by simp [hε.le],
    (C.zeroError_iff_avgJointError_zero.mp h).le.trans hε.le⟩

theorem paired_mem {T : XChannel2x2} {R : Rates} (hR : R ∈ CapacityRegion T) :
    K2.InCapacityRegion T.val.2 (R.1.1 + R.2.1, R.1.2 + R.2.2) := by
  obtain ⟨h₁, h₂, h₃, h₄, h⟩ := hR
  refine ⟨add_nonneg h₁ h₃, add_nonneg h₂ h₄, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hp => ?_⟩
  obtain ⟨A, B, U, V, C, ha, hb, hu, hv, ra, rb, ru, rv, he⟩ := hN n hn hp
  refine ⟨A * U, B * V, C.paired, Nat.mul_pos ha hu, Nat.mul_pos hb hv, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_div]
    dsimp only
    linarith only [ra, ru]
  · rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_div]
    dsimp only
    linarith only [rb, rv]
  · rw [← C.avgJointError_eq_paired]
    exact he.trans (half_le_self hε.le)

theorem isCompact_capacityRegion (T : XChannel2x2) : IsCompact (CapacityRegion T) := by
  let b := (Real.logb 2 T.val.2.b, Real.logb 2 T.val.2.c)
  have hb : CapacityRegion T ⊆ Set.Icc ((0, 0), 0, 0) (b, b) := by
    intro R hR
    have hy := K2.inCapacityRegion_le_logb_left (paired_mem hR)
    have hz := K2.inCapacityRegion_le_logb_right (paired_mem hR)
    obtain ⟨ha, hb, hu, hv, _⟩ := hR
    exact ⟨⟨⟨ha, hb⟩, hu, hv⟩,
      ⟨(le_add_of_nonneg_right hu).trans hy, (le_add_of_nonneg_right hv).trans hz⟩,
      (le_add_of_nonneg_left ha).trans hy, (le_add_of_nonneg_left hb).trans hz⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hb
  rw [← closure_subset_iff_isClosed]
  intro R hR
  have h₀ := (closure_minimal hb isClosed_Icc hR).1
  refine ⟨h₀.1.1, h₀.1.2, h₀.2.1, h₀.2.2, fun ε hε => ?_⟩
  obtain ⟨S, hS, hd⟩ := Metric.mem_closure_iff.mp hR (ε / 2) (half_pos hε)
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] at hd
  obtain ⟨N, hN⟩ := hS.2.2.2.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hp => ?_⟩
  obtain ⟨A, B, U, V, C, ha, hb, hu, hv, ra, rb, ru, rv, he⟩ := hN n hn hp
  exact ⟨A, B, U, V, C, ha, hb, hu, hv, by linarith only [ra, hd.1.1.2],
    by linarith only [rb, hd.1.2.2], by linarith only [ru, hd.2.1.2],
    by linarith only [rv, hd.2.2.2], he.trans (half_le_self hε.le)⟩

theorem isGreatest_sumCapacity (T : XChannel2x2) :
    IsGreatest {s | ∃ R ∈ CapacityRegion T, s = R.1.1 + R.1.2 + R.2.1 + R.2.2} (SumCapacity T) := by
  refine IsCompact.isGreatest_sSup ?_ ⟨_, _, zero_mem T, rfl⟩
  convert (isCompact_capacityRegion T).image
    (f := fun R => R.1.1 + R.1.2 + R.2.1 + R.2.2) (by fun_prop) using 1
  ext s
  simp [eq_comm]

theorem isLUB_sumCapacity (T : XChannel2x2) :
    IsLUB {s | ∃ R ∈ CapacityRegion T, s = R.1.1 + R.1.2 + R.2.1 + R.2.2} (SumCapacity T) :=
  (isGreatest_sumCapacity T).isLUB

theorem capacityRegion_iff_joint {T : XChannel2x2} (J : TwoInputTable.JointLaw T) (R : Rates) :
    R ∈ CapacityRegion T ↔ 0 ≤ R.1.1 ∧ 0 ≤ R.1.2 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∃ (A B U V : ℕ) (C : Code T n A B U V), 0 < A ∧ 0 < B ∧ 0 < U ∧ 0 < V ∧
          R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
          R.2.1 - ε ≤ Real.logb 2 U / n ∧ R.2.2 - ε ≤ Real.logb 2 V / n ∧
          (J.errorRat C.paired : ℝ) ≤ ε := by
  constructor
  all_goals
    rintro ⟨h₁, h₂, h₃, h₄, h⟩
    refine ⟨h₁, h₂, h₃, h₄, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn hp => ?_⟩
    obtain ⟨A, B, U, V, C, ha, hb, hu, hv, ra, rb, ru, rv, he⟩ := hN n hn hp
    refine ⟨A, B, U, V, C, ha, hb, hu, hv, by linarith, by linarith, by linarith, by linarith, ?_⟩
  · rw [C.avgJointError_eq_paired] at he
    linarith only [he, (J.error_bounds C.paired).2]
  · rw [C.avgJointError_eq_paired]
    linarith only [he, (J.error_bounds C.paired).1]

def liftCode {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) :
    Code (embed W) n A B 1 1 :=
  ⟨C.enc, fun _ _ _ => (0 : Fin 1), fun y => (C.decY y, 0), fun z => (C.decZ z, 0)⟩

theorem error_liftCode {W : RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B) :
    (liftCode C).avgJointError = C.avgJointError := by
  rw [Code.error_embed]
  simp [liftCode, Code.project, K2.Code.avgJointError]

theorem finiteBlock_embed (W : RationalDMBC) (J : TwoInputTable.JointLaw (embed W))
    (n A B U V : ℕ) {ε : ℚ} (hε : ε < 1 / 2) :
    (∃ C : Code (embed W) n A B U V, J.errorRat C.paired ≤ ε) ↔
    U = 1 ∧ V = 1 ∧ ∃ C : K2.Code W n A B, J.errorRat C ≤ ε := by
  constructor
  · rintro ⟨C, h⟩
    have hu := Nat.zero_lt_of_lt (C.decY (fun _ => ⟨0, W.b_pos⟩)).2.isLt
    have hv := Nat.zero_lt_of_lt (C.decZ (fun _ => ⟨0, W.c_pos⟩)).2.isLt
    obtain ⟨rfl, rfl⟩ := C.singleton_of_reliable_joint J hu hv (h.trans_lt hε)
    exact ⟨rfl, rfl, C.project, by simpa [C.errorRat_embed] using h⟩
  · rintro ⟨rfl, rfl, C, h⟩
    refine ⟨liftCode C, ?_⟩
    rw [Code.errorRat_embed, show (liftCode C).project = C from rfl]
    simpa using h

theorem zeroError_embed (W : RationalDMBC) (n A B U V : ℕ) :
    (∃ C : Code (embed W) n A B U V, C.ZeroError) ↔
    U = 1 ∧ V = 1 ∧ ∃ C : K2.Code W n A B, BroadcastZeroError C := by
  simp only [Code.zeroError_iff_avgJointError_zero, Code.avgJointError_eq_paired,
    broadcastZeroError_iff]
  simpa only [TwoInputTable.JointLaw.errorRat_le_zero_iff] using
    finiteBlock_embed W (.product (embed W)) n A B U V (ε := 0) (by norm_num)

theorem capacityRegion_embed (W : RationalDMBC) (R : Rates) :
    R ∈ CapacityRegion (embed W) ↔ K2.InCapacityRegion W R.1 ∧ R.2 = (0, 0) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h⟩
    have small (ε : ℝ) (hε : 0 < ε) :
        ∃ N : ℕ, ∀ n ≥ N, 0 < n →
          ∃ (A B : ℕ) (D : K2.Code W n A B), 0 < A ∧ 0 < B ∧
            R.1.1 - ε ≤ Real.logb 2 A / n ∧ R.1.2 - ε ≤ Real.logb 2 B / n ∧
            D.avgJointError ≤ ε ∧ R.2.1 ≤ ε ∧ R.2.2 ≤ ε := by
      obtain ⟨N, hN⟩ := h (min ε (1 / 4)) (lt_min hε (by norm_num))
      refine ⟨N, fun n hn hp => ?_⟩
      obtain ⟨A, B, U, V, C, ha, hb, hu, hv, ra, rb, ru, rv, he⟩ := hN n hn hp
      have hl := min_le_left ε (1 / 4)
      obtain ⟨rfl, rfl⟩ := C.singleton_of_reliable hu hv
        (he.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
      rw [Code.error_embed] at he
      simp only [Nat.cast_one, Real.logb_one, zero_div, mul_one, inv_one, one_mul] at he ru rv
      exact ⟨A, B, C.project, ha, hb, by linarith, by linarith,
        he.trans hl, by linarith, by linarith⟩
    refine ⟨⟨h₁, h₂, fun ε hε => ?_⟩, ?_⟩
    · obtain ⟨N, hN⟩ := small ε hε
      refine ⟨N, fun n hn hp => ?_⟩
      obtain ⟨A, B, C, ha, hb, ra, rb, he, _⟩ := hN n hn hp
      exact ⟨A, B, C, ha, hb, ra, rb, he⟩
    · have hz (ε : ℝ) (hε : 0 < ε) : R.2.1 ≤ ε ∧ R.2.2 ≤ ε := by
        obtain ⟨N, hN⟩ := small ε hε
        obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := hN (N + 1) (by omega) (by omega)
        exact hr
      apply Prod.ext
      · change R.2.1 = 0
        by_contra hne
        have hpos := lt_of_le_of_ne h₃ (Ne.symm hne)
        exact (half_lt_self hpos).not_ge (hz _ (half_pos hpos)).1
      · change R.2.2 = 0
        by_contra hne
        have hpos := lt_of_le_of_ne h₄ (Ne.symm hne)
        exact (half_lt_self hpos).not_ge (hz _ (half_pos hpos)).2
  · rintro ⟨⟨h₁, h₂, h⟩, hz⟩
    refine ⟨h₁, h₂, by simp [hz], by simp [hz], fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn hp => ?_⟩
    obtain ⟨A, B, C, ha, hb, ra, rb, he⟩ := hN n hn hp
    refine ⟨A, B, 1, 1, liftCode C, ha, hb, Nat.one_pos, Nat.one_pos, ra, rb,
      by simp [hz, hε.le], by simp [hz, hε.le], ?_⟩
    rwa [error_liftCode]

theorem capacityRegion_embed_eq (W : RationalDMBC) :
    CapacityRegion (embed W) = K2.CapacityRegion W ×ˢ {(0, 0)} :=
  Set.ext (capacityRegion_embed W)

theorem sumCapacity_embed (W : RationalDMBC) : SumCapacity (embed W) = K2.SumCapacity W := by
  unfold SumCapacity K2.SumCapacity
  apply congrArg sSup
  ext s
  simp only [Set.mem_ofPred_eq, capacityRegion_embed]
  constructor
  · rintro ⟨R, ⟨hr, hz⟩, rfl⟩
    exact ⟨R.1, hr, by simp [hz]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(r, 0, 0), ⟨hr, rfl⟩, by simp⟩

def Close (R : Rates) (p : Point) (ε : ℝ) : Prop :=
  |R.1.1 - p.1.1.toReal| ≤ ε ∧ |R.1.2 - p.1.2.toReal| ≤ ε ∧
  |R.2.1 - p.2.1.toReal| ≤ ε ∧ |R.2.2 - p.2.2.toReal| ≤ ε

def ApproximatesCapacityRegion (T : XChannel2x2) (L : List Point) (ε : ℝ) : Prop :=
  (∀ R ∈ CapacityRegion T, ∃ p ∈ L, Close R p ε) ∧
  (∀ p ∈ L, ∃ R ∈ CapacityRegion T, Close R p ε)

abbrev toRates : Point → Rates :=
  Prod.map (Prod.map RatRep.toReal RatRep.toReal) (Prod.map RatRep.toReal RatRep.toReal)

theorem exists_approximation (T : XChannel2x2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ApproximatesCapacityRegion T L ε := by
  have hd := dense_ratRep.prodMap dense_ratRep
  simpa only [ApproximatesCapacityRegion, Close, Prod.dist_eq, Real.dist_eq, Prod.map,
    max_le_iff, and_assoc] using exists_net (isCompact_capacityRegion T) (hd.prodMap hd) hε

theorem approximates_iff_hausdorff (T : XChannel2x2) (L : List Point) (ε : ℝ) :
    ApproximatesCapacityRegion T L ε ↔ L ≠ [] ∧
      Metric.hausdorffDist (CapacityRegion T) (toRates '' {p | p ∈ L}) ≤ ε := by
  simpa only [ApproximatesCapacityRegion, Close, toRates, Prod.dist_eq, Real.dist_eq, Prod.map,
    max_le_iff, and_assoc] using
    net_iff_hausdorff (isCompact_capacityRegion T) ⟨_, zero_mem T⟩ toRates L ε

theorem project_net {W : RationalDMBC} {L : List Point} {ε : ℝ}
    (h : ApproximatesCapacityRegion (embed W) L ε) :
    K2.ApproximatesCapacityRegion W (L.map Prod.fst) ε := by
  constructor
  · intro r hr
    obtain ⟨p, hp, h₁, h₂, _⟩ :=
      h.1 (r, 0, 0) ((capacityRegion_embed W _).mpr ⟨hr, rfl⟩)
    exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, h₁, h₂⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨R, hr, h₁, h₂, _⟩ := h.2 p hp
    exact ⟨R.1, ((capacityRegion_embed W _).mp hr).1, h₁, h₂⟩

end XChannel2x2

theorem xChannel_sum_capacity_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : XChannel2x2 → RatRep,
      Computable f ∧ ∀ T, |(f T).toReal - XChannel2x2.SumCapacity T| ≤ ε := by
  intro ε hε ⟨f, hf, h⟩
  apply K2.K2_sum_capacity_uncomputable ε hε
  exact ⟨f ∘ embed, hf.comp computable_embed, fun W => by
    simpa only [Function.comp_apply, XChannel2x2.sumCapacity_embed] using h (embed W)⟩

theorem xChannel_capacity_region_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : XChannel2x2 → List XChannel2x2.Point,
      Computable f ∧ ∀ T, XChannel2x2.ApproximatesCapacityRegion T (f T) ε := by
  intro ε hε ⟨f, hf, h⟩
  apply K2.K2_capacity_region_uncomputable ε hε
  have hp : Primrec (fun L : List XChannel2x2.Point => L.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)
  exact ⟨fun W => (f (embed W)).map Prod.fst, hp.to_comp.comp (hf.comp computable_embed),
    fun W => XChannel2x2.project_net (h (embed W))⟩

theorem xChannel_no_program (ε : ℝ) (hε : 0 < ε) :
    (¬ TwoInputTable.HasProgram (fun T (q : RatRep) => |q.toReal - XChannel2x2.SumCapacity T| ≤ ε)) ∧
    ¬ TwoInputTable.HasProgram (fun T L => XChannel2x2.ApproximatesCapacityRegion T L ε) := by
  rw [← TwoInputTable.computable_iff_program, ← TwoInputTable.computable_iff_program]
  exact ⟨xChannel_sum_capacity_uncomputable ε hε, xChannel_capacity_region_uncomputable ε hε⟩

theorem xChannel_no_joint_program (ε : ℝ) (hε : 0 < ε) :
    (¬ TwoInputTable.HasJointProgram (fun T (q : RatRep) => |q.toReal - XChannel2x2.SumCapacity T| ≤ ε)) ∧
    ¬ TwoInputTable.HasJointProgram (fun T L => XChannel2x2.ApproximatesCapacityRegion T L ε) :=
  ⟨fun h => xChannel_sum_capacity_uncomputable ε hε (TwoInputTable.computable_of_jointProgram h),
   fun h => xChannel_capacity_region_uncomputable ε hε (TwoInputTable.computable_of_jointProgram h)⟩

/-- A noiseless binary first receiver and a constant second receiver. -/
abbrev cognitiveXToy : RationalDMBC where
  a := 2
  b := 2
  c := 1
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y x y := if x = y then 1 else 0
  W_Z _ _ := 1
  W_Y_nonneg _ _ := by split <;> norm_num
  W_Z_nonneg _ _ := by norm_num
  W_Y_sum_one _ := by simp
  W_Z_sum_one _ := by simp

theorem cognitiveXToy_block (n : ℕ) :
    ∃ C : K2.Code cognitiveXToy n (2 ^ n) 1, BroadcastZeroError C := by
  let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv
  refine ⟨⟨fun a _ => e.symm a, e, fun _ => 0⟩, ?_⟩
  intro a b y z hp
  refine ⟨e.eq_symm_apply.mp ?_, Subsingleton.elim _ _⟩
  funext i
  by_contra h
  apply hp.ne'
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  change cognitiveXToy.probJoint (e.symm a i) (y i) (z i) = 0
  simp [RationalDMBC.probJoint, RationalDMBC.probY, cognitiveXToy, Ne.symm h]

theorem cognitiveXToy_zeroError (n : ℕ) :
    (∃ C : CognitiveIC.Code (embed cognitiveXToy) n (2 ^ n) 1, C.ZeroError) ∧
    ∃ C : XChannel2x2.Code (embed cognitiveXToy) n (2 ^ n) 1 1 1, C.ZeroError := by
  rw [CognitiveIC.zeroError_embed, XChannel2x2.zeroError_embed]
  exact ⟨cognitiveXToy_block n, rfl, rfl, cognitiveXToy_block n⟩

/-- The strict cutoff is sharp: guess one independent bit from the silent sender. -/
theorem cognitiveXToy_half_error (n : ℕ) :
    ∃ C : XChannel2x2.Code (embed cognitiveXToy) n (2 ^ n) 1 2 1,
      C.avgJointError = 1 / 2 := by
  obtain ⟨D, hD⟩ := cognitiveXToy_block n
  let C : XChannel2x2.Code (embed cognitiveXToy) n (2 ^ n) 1 2 1 :=
    ⟨D.enc, fun _ _ _ => 0, fun y => (D.decY y, 0), fun z => (D.decZ z, 0)⟩
  have hs : D.avgJointSuccess = 1 := (sub_eq_zero.mp ((broadcastZeroError_iff D).mp hD)).symm
  refine ⟨C, ?_⟩
  rw [C.error_embed, show C.project = D from rfl, hs]
  norm_num

private theorem bit_rate {n : ℕ} (hn : 0 < n) :
    Real.logb 2 ((2 ^ n : ℕ) : ℝ) / n = 1 := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, div_self (Nat.cast_ne_zero.mpr hn.ne')]

theorem cognitiveXToy_bit : K2.InCapacityRegion cognitiveXToy (1, 0) := by
  refine ⟨by norm_num, le_rfl, fun ε hε => ⟨1, fun n _ hn => ?_⟩⟩
  obtain ⟨C, hc⟩ := cognitiveXToy_block n
  refine ⟨2 ^ n, 1, C, by positivity, Nat.one_pos, ?_, ?_,
    ((broadcastZeroError_iff C).mp hc).le.trans hε.le⟩
  · rw [bit_rate hn]
    exact sub_le_self _ hε.le
  · simp [hε.le]

theorem cognitiveXToy_achievable :
    (1, 0) ∈ CognitiveIC.CapacityRegion (embed cognitiveXToy) ∧
    ((1, 0), 0, 0) ∈ XChannel2x2.CapacityRegion (embed cognitiveXToy) := by
  rw [CognitiveIC.capacityRegion_embed, XChannel2x2.capacityRegion_embed]
  exact ⟨cognitiveXToy_bit, cognitiveXToy_bit, rfl⟩

theorem cognitiveXToy_sum :
    CognitiveIC.SumCapacity (embed cognitiveXToy) = 1 ∧
    XChannel2x2.SumCapacity (embed cognitiveXToy) = 1 := by
  rw [CognitiveIC.sumCapacity_embed, XChannel2x2.sumCapacity_embed, and_self]
  apply le_antisymm
  · simpa [cognitiveXToy, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      K2.sumCapacity_le cognitiveXToy
  · simpa using K2.le_sumCapacity cognitiveXToy_bit

namespace ActiveToy

abbrev bits : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
abbrev inputs : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

def route (select : Fin 2 × Fin 2 → Fin 2) (x : Fin 16) : Fin 4 :=
  let p := inputs.symm x
  bits (select (bits.symm p.1), select (bits.symm p.2))

/-- Each sender supplies two bits. Y sees both first bits; Z sees both second bits. -/
abbrev channel : TwoInputTable := ⟨((4, 4), {
    a := 16, b := 4, c := 4
    a_pos := by decide
    b_pos := by decide
    c_pos := by decide
    W_Y x y := if route Prod.fst x = y then 1 else 0
    W_Z x z := if route Prod.snd x = z then 1 else 0
    W_Y_nonneg _ _ := by split <;> norm_num
    W_Z_nonneg _ _ := by split <;> norm_num
    W_Y_sum_one _ := by simp
    W_Z_sum_one _ := by simp }), rfl⟩

private def send {n : ℕ} (a b : Fin (2 ^ n)) (i : Fin n) : Fin 4 :=
  bits (finFunctionFinEquiv.symm a i, finFunctionFinEquiv.symm b i)

private def read {n : ℕ} (w : Fin n → Fin 4) : Fin (2 ^ n) × Fin (2 ^ n) :=
  (finFunctionFinEquiv fun i => (bits.symm (w i)).1,
   finFunctionFinEquiv fun i => (bits.symm (w i)).2)

private theorem read_send {n : ℕ} (a b : Fin (2 ^ n)) : read (send a b) = (a, b) := by
  simp [read, send]

theorem zeroError (n : ℕ) :
    (∃ C : CognitiveIC.Code channel n (2 ^ n) (2 ^ n * 2 ^ n), C.ZeroError) ∧
    ∃ D : XChannel2x2.Code channel n (2 ^ n) (2 ^ n) (2 ^ n) (2 ^ n), D.ZeroError := by
  let D : XChannel2x2.Code channel n (2 ^ n) (2 ^ n) (2 ^ n) (2 ^ n) :=
    ⟨send, send, read, read⟩
  have hd : D.ZeroError := by
    intro a u b v y z hp
    have hs (i : Fin n) : send a u i = y i ∧ send b v i = z i := by
      have hi : channel.val.2.probJoint (inputs (send a b i, send u v i)) (y i) (z i) ≠ 0 := by
        intro h
        apply hp.ne'
        exact Finset.prod_eq_zero (Finset.mem_univ i) h
      simpa [RationalDMBC.probJoint, RationalDMBC.probY, RationalDMBC.probZ,
        channel, route, send, mul_eq_zero, not_or] using hi
    change read y = (a, u) ∧ read z = (b, v)
    rw [← funext (fun i => (hs i).1), ← funext (fun i => (hs i).2), read_send, read_send]
    exact ⟨rfl, rfl⟩
  let e : Fin (2 ^ n) × Fin (2 ^ n) ≃ Fin (2 ^ n * 2 ^ n) := finProdFinEquiv
  refine ⟨⟨⟨fun a t => D.enc1 a (e.symm t).1, fun t => D.enc2 (e.symm t).1 (e.symm t).2,
    fun y => (D.decY y).1, fun z => e (D.decZ z)⟩, ?_⟩, D, hd⟩
  intro a t y z hp
  obtain ⟨hy, hz⟩ := hd a (e.symm t).1 (e.symm t).1 (e.symm t).2 y z hp
  exact ⟨congrArg Prod.fst hy, (congrArg e hz).trans (e.apply_symm_apply t)⟩

theorem achievable :
    (1, 2) ∈ CognitiveIC.CapacityRegion channel ∧
    ((1, 1), 1, 1) ∈ XChannel2x2.CapacityRegion channel := by
  constructor
  · refine ⟨by norm_num, by norm_num, fun ε hε => ⟨1, fun n _ hn => ?_⟩⟩
    obtain ⟨C, hc⟩ := (zeroError n).1
    refine ⟨_, _, C, by positivity, by positivity, ?_, ?_,
      (C.zeroError_iff_avgJointError_zero.mp hc).le.trans hε.le⟩
    · rw [bit_rate hn]; exact sub_le_self _ hε.le
    · rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_div, bit_rate hn]
      norm_num
      linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ε hε =>
      ⟨1, fun n _ hn => ?_⟩⟩
    obtain ⟨D, hd⟩ := (zeroError n).2
    have hr : 1 - ε ≤ Real.logb 2 ((2 ^ n : ℕ) : ℝ) / n := by
      rw [bit_rate hn]; exact sub_le_self _ hε.le
    exact ⟨_, _, _, _, D, by positivity, by positivity, by positivity, by positivity,
      hr, hr, hr, hr, (D.zeroError_iff_avgJointError_zero.mp hd).le.trans hε.le⟩

theorem x_sum : XChannel2x2.SumCapacity channel = 4 := by
  have h := XChannel2x2.isLUB_sumCapacity channel
  refine le_antisymm (h.2 ?_) (h.1 ⟨_, achievable.2, by norm_num⟩)
  rintro s ⟨R, hR, rfl⟩
  have hu := (K2.le_sumCapacity (XChannel2x2.paired_mem hR)).trans (K2.sumCapacity_le _)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  norm_num [channel, h4] at hu
  linarith

end ActiveToy

end ExtraChannels

#print axioms ExtraChannels.cognitiveIC_sum_capacity_uncomputable
#print axioms ExtraChannels.cognitiveIC_capacity_region_uncomputable
#print axioms ExtraChannels.xChannel_sum_capacity_uncomputable
#print axioms ExtraChannels.xChannel_capacity_region_uncomputable
#print axioms ExtraChannels.TwoInputTable.computable_iff_program
#print axioms ExtraChannels.cognitiveIC_no_program
#print axioms ExtraChannels.xChannel_no_program
#print axioms ExtraChannels.TwoInputTable.JointLaw.primrec_product_raw
#print axioms ExtraChannels.CognitiveIC.capacityRegion_iff_joint
#print axioms ExtraChannels.XChannel2x2.capacityRegion_iff_joint
#print axioms ExtraChannels.CognitiveIC.isLUB_sumCapacity
#print axioms ExtraChannels.XChannel2x2.isLUB_sumCapacity
#print axioms ExtraChannels.CognitiveIC.isGreatest_sumCapacity
#print axioms ExtraChannels.XChannel2x2.isGreatest_sumCapacity
#print axioms ExtraChannels.CognitiveIC.exists_approximation
#print axioms ExtraChannels.XChannel2x2.exists_approximation
#print axioms ExtraChannels.CognitiveIC.approximates_iff_hausdorff
#print axioms ExtraChannels.XChannel2x2.approximates_iff_hausdorff
#print axioms ExtraChannels.cognitiveIC_no_joint_program
#print axioms ExtraChannels.xChannel_no_joint_program
#print axioms ExtraChannels.CognitiveIC.capacityRegion_embed
#print axioms ExtraChannels.XChannel2x2.capacityRegion_embed_eq
#print axioms ExtraChannels.CognitiveIC.sumCapacity_embed
#print axioms ExtraChannels.XChannel2x2.sumCapacity_embed
#print axioms ExtraChannels.CognitiveIC.finiteBlock_embed
#print axioms ExtraChannels.XChannel2x2.Code.errorRat_embed
#print axioms ExtraChannels.XChannel2x2.finiteBlock_embed
#print axioms ExtraChannels.CognitiveIC.zeroError_embed
#print axioms ExtraChannels.XChannel2x2.zeroError_embed
#print axioms ExtraChannels.cognitiveXToy_zeroError
#print axioms ExtraChannels.cognitiveXToy_half_error
#print axioms ExtraChannels.cognitiveXToy_achievable
#print axioms ExtraChannels.cognitiveXToy_sum
#print axioms ExtraChannels.ActiveToy.zeroError
#print axioms ExtraChannels.ActiveToy.achievable
#print axioms ExtraChannels.ActiveToy.x_sum
