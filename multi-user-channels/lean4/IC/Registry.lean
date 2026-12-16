module

public import K2.ZPCtoFA
public import K2.Catalogue.Printer
public import IC.RegistryCoupling

/-!
# A local interface to the finite-action gap

K2 words act rightmost first. `traversal` puts them in path order and removes
out-of-range identity letters. We use K2's bounded charts as a padded suffix
registry: entries on unused words do not enter the predicate or the loss count.
Each entry holds a challenge and a paint. The fixation bits are a separate chart
and are never sent across ports.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace IC.Registry

open SubgroupTestValue (SubgroupTestData FiniteAction)
open K2.Catalogue K2.Catalogue.Printer

set_option synthInstance.maxSize 1024

def W (T : SubgroupTestData) := T.challenges.flatMap fun c => c.2.1

def s (T : SubgroupTestData) : ℕ := (W T).length + depth T

theorem s_eq (T : SubgroupTestData) :
    s T = 1 + (W T).length + ((W T).map List.length).sum := by
  have he : ((W T).map List.length).sum =
      (T.challenges.map fun c => (c.2.1.map List.length).sum).sum := by
    unfold W
    induction T.challenges with
    | nil => rfl
    | cons c cs ih => simp [ih]
  rw [s, depth, he]
  omega

theorem s_pos (T : SubgroupTestData) : 0 < s T := by rw [s_eq]; omega

def alpha (T : SubgroupTestData) (η : ℝ) := η / (32 * T.nGen * s T)

def paints (T : SubgroupTestData) := 2 * (W T).length + 1
abbrev radix (T : SubgroupTestData) (b : ℕ) := 2^b * paints T
def bitCount (T : SubgroupTestData) := 2 ^ wordCount T.nGen (depth T)
def cardR (T : SubgroupTestData) (b : ℕ) :=
  radix T b ^ wordCount T.nGen (depth T) * bitCount T

abbrev Challenge (b : ℕ) := Fin (2^b)
abbrev Paint (T : SubgroupTestData) := Fin (paints T)
abbrev Port (T : SubgroupTestData) (n : ℕ) := Fin n × Fin T.nGen
abbrev R (T : SubgroupTestData) (b : ℕ) := Fin (cardR T b)
abbrev Table (T : SubgroupTestData) (b : ℕ) :=
  Chart (Fin T.nGen) (Fin (radix T b)) (depth T)
abbrev Flags (T : SubgroupTestData) := Chart (Fin T.nGen) (Fin 2) (depth T)

theorem cardR_pos (T : SubgroupTestData) (b : ℕ) : 0 < cardR T b := by
  unfold cardR radix paints bitCount
  positivity

def pack (T : SubgroupTestData) (b : ℕ) : Table T b × Flags T ≃ R T b :=
  ((vector (wordOrder _ _)).prodCongr (vector (wordOrder _ _))).trans finProdFinEquiv

/-- Numeric predicate on the sender's four fields: b, challenge, table, flags.
The convention for the flag digit is zero for a claimed fixation. -/
def rawOK (T : SubgroupTestData) (b z a k : ℕ) : Prop :=
  checked T 2 0 k ∧ digit (radix T b) a 0 / paints T = z ∧
  ∀ w ∈ W T,
    let j := traversalNo T.nGen w
    let v := digit (radix T b) a j
    (digit 2 k j = 0 ∧ v / paints T = z) ∨
      (digit 2 k j ≠ 0 ∧ v % paints T ≠ digit (radix T b) a 0 % paints T)

def rawLabel (T : SubgroupTestData) (b z r i : ℕ) (neg : Bool) : ℕ :=
  if rawOK T b z (r / bitCount T) (r % bitCount T) then
    Encodable.encode (true, false,
      portNo T.nGen (depth T - 1) (radix T b) (r / bitCount T) i neg)
  else Encodable.encode (false, neg, ((i, [], []) : Name))

def upper (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i m => max (f i) m) n

private theorem le_upper (f : ℕ → ℕ) {i n : ℕ} (h : i < n) : f i ≤ upper n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ max (f n) (upper n f)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hi
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hi)

/-- A padded, effective directory, independent of any model or matching. -/
def cardLabel (T : SubgroupTestData) (b : ℕ) :=
  2 + upper (2^b) fun z => upper (cardR T b) fun r => upper T.nGen fun i =>
    max (rawLabel T b z r i false) (rawLabel T b z r i true)

abbrev Label (T : SubgroupTestData) (b : ℕ) := Fin (cardLabel T b)

theorem cardLabel_ge_two (T : SubgroupTestData) (b : ℕ) : 2 ≤ cardLabel T b :=
  Nat.le_add_right _ _

section Effective
open Primrec

theorem primrec_W : Primrec W :=
  list_flatMap (snd.comp (Primrec.of_equiv (e := SubgroupTestData.equivTuple)))
    (fst.comp (snd.comp snd)).to₂

theorem primrec_s : Primrec s := nat_add.comp (list_length.comp primrec_W) primrec_depth

theorem primrec_paints : Primrec paints :=
  succ.comp (nat_mul.comp (const 2) (list_length.comp primrec_W))

theorem primrec_radix : Primrec₂ radix :=
  (nat_mul.comp (primrec_pow.comp (const 2) snd) (primrec_paints.comp fst)).to₂

theorem primrec_bitCount : Primrec bitCount :=
  primrec_pow.comp (const 2) (primrec_wordCount.comp primrec_gen primrec_depth)

theorem primrec_cardR : Primrec₂ cardR :=
  (nat_mul.comp (primrec_pow.comp (primrec_radix.comp fst snd)
    (primrec_wordCount.comp (primrec_gen.comp fst) (primrec_depth.comp fst)))
    (primrec_bitCount.comp fst)).to₂

variable {X : Type} [Primcodable X]

theorem primrec_rawOK {T : X → SubgroupTestData} {b z a k : X → ℕ}
    (hT : Primrec T) (hb : Primrec b) (hz : Primrec z) (ha : Primrec a) (hk : Primrec k) :
    PrimrecPred fun x => rawOK (T x) (b x) (z x) (a x) (k x) := by
  have hq := primrec_radix.comp hT hb
  have hm := primrec_paints.comp hT
  have h0 := pr_digit hq ha (const 0)
  refine (pr_checked hT (const 2) (const 0) hk).and
    ((Primrec.eq.comp (nat_div.comp h0 hm) hz).and (pr_all (primrec_W.comp hT) ?_))
  have hj : Primrec fun p : X × SubgroupTestValue.Word => traversalNo (T p.1).nGen p.2 :=
    pr_traversalNo.comp (primrec_gen.comp (hT.comp fst)) snd
  have hv := pr_digit (hq.comp fst) (ha.comp fst) hj
  have hf := Primrec.eq.comp (pr_digit (const 2) (hk.comp fst) hj) (const 0)
  exact (hf.and (Primrec.eq.comp (nat_div.comp hv (hm.comp fst)) (hz.comp fst))).or
    (hf.not.and (Primrec.eq.comp (nat_mod.comp hv (hm.comp fst))
      ((nat_mod.comp h0 hm).comp fst)).not)

theorem primrec_rawLabel (neg : Bool) {T : X → SubgroupTestData} {b z r i : X → ℕ}
    (hT : Primrec T) (hb : Primrec b) (hz : Primrec z) (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => rawLabel (T x) (b x) (z x) (r x) (i x) neg := by
  have ha := nat_div.comp hr (primrec_bitCount.comp hT)
  have hk := nat_mod.comp hr (primrec_bitCount.comp hT)
  have hn := pr_portNo neg (primrec_gen.comp hT) (nat_sub.comp (primrec_depth.comp hT)
    (const 1)) (primrec_radix.comp hT hb) ha hi
  exact Primrec.ite (primrec_rawOK hT hb hz ha hk)
    (Primrec.encode.comp ((const true).pair ((const false).pair hn)))
    (Primrec.encode.comp ((const false).pair ((const neg).pair
      (hi.pair (const (([], []) : List ℕ × List ℕ))))))

private theorem primrec_upper {n : X → ℕ} {f : X → ℕ → ℕ} (hn : Primrec n)
    (hf : Primrec fun p : X × ℕ => f p.1 p.2) : Primrec fun x => upper (n x) (f x) :=
  nat_rec' (h := fun x p => max (f x p.1) p.2) hn (const 0)
    (nat_max.comp (hf.comp (fst.pair (fst.comp snd))) (snd.comp snd)).to₂

theorem primrec_cardLabel : Primrec₂ cardLabel := by
  have h (neg : Bool) : Primrec fun p : (((SubgroupTestData × ℕ) × ℕ) × ℕ) × ℕ =>
      rawLabel p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 neg :=
    primrec_rawLabel neg (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (fst.comp fst)))
      (snd.comp (fst.comp fst)) (snd.comp fst) snd
  let f := fun (x : SubgroupTestData × ℕ) z r i =>
    max (rawLabel x.1 x.2 z r i false) (rawLabel x.1 x.2 z r i true)
  have hi := primrec_upper (X := ((SubgroupTestData × ℕ) × ℕ) × ℕ)
    (n := fun p => p.1.1.1.nGen) (f := fun p => f p.1.1 p.1.2 p.2)
    (primrec_gen.comp (fst.comp (fst.comp fst))) (nat_max.comp (h false) (h true))
  have hr := primrec_upper (X := (SubgroupTestData × ℕ) × ℕ)
    (n := fun p => cardR p.1.1 p.1.2) (f := fun p r => upper p.1.1.nGen (f p.1 p.2 r))
    (primrec_cardR.comp (fst.comp fst) (snd.comp fst)) hi
  have hz := primrec_upper (X := SubgroupTestData × ℕ) (n := fun p => 2^p.2)
    (f := fun p z => upper (cardR p.1 p.2) fun r => upper p.1.nGen (f p z r))
    (primrec_pow.comp (const 2) snd) hr
  exact (nat_add.comp (const 2) hz).to₂

end Effective

variable {T : SubgroupTestData} {b n : ℕ}

def label (z : Challenge b) (r : R T b) (i : Fin T.nGen) (neg : Bool) : Label T b :=
  ⟨rawLabel T b z r i neg, by
    have h : rawLabel T b z r i neg ≤
        max (rawLabel T b z r i false) (rawLabel T b z r i true) := by
      cases neg
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hi := h.trans (le_upper (fun j => max (rawLabel T b z r j false)
      (rawLabel T b z r j true)) i.isLt)
    have hr := hi.trans (le_upper (fun k => upper T.nGen fun j =>
      max (rawLabel T b z k j false) (rawLabel T b z k j true)) r.isLt)
    have hz := hr.trans (le_upper (fun x => upper (cardR T b) fun k => upper T.nGen fun j =>
      max (rawLabel T b x k j false) (rawLabel T b x k j true)) z.isLt)
    unfold cardLabel
    omega⟩

def labels (z : Fin n → Challenge b) (r : Fin n → R T b) (neg : Bool)
    (p : Port T n) : Label T b := label (z p.1) (r p.1) p.2 neg

def mismatch (M : Equiv.Perm (Port T n)) (z : Fin n → Challenge b)
    (r : Fin n → R T b) : ℝ :=
  ∑ p, err (labels z r false p) (labels z r true (M p))

theorem mismatch_eq_card (M : Equiv.Perm (Port T n)) (z : Fin n → Challenge b)
    (r : Fin n → R T b) :
    mismatch M z r = ((univ.filter fun p => labels z r false p ≠ labels z r true (M p)).card : ℝ) :=
  dH_eq_hammingDist (labels z r false) (fun p => labels z r true (M p))

/-- In the selector converse `i` sends negative indices to positive partners,
whereas the registry matching sends positive ports to negative ports. -/
theorem mismatch_indexed {N : ℕ} (port : Fin N ≃ Port T n) (i : Equiv.Perm (Fin N))
    (z : Fin n → Challenge b) (r : Fin n → R T b) :
    mismatch (port.permCongr i.symm) z r =
      ∑ j, if labels z r false (port (i j)) = labels z r true (port j) then (0 : ℝ) else 1 := by
  symm
  unfold mismatch
  refine Fintype.sum_equiv (i.trans port) _ _ fun j => ?_
  simp [err, Equiv.permCongr_apply]

def table (r : R T b) : Table T b := ((pack T b).symm r).1
def flags (r : R T b) : Flags T := ((pack T b).symm r).2

def atWord {G X : Type} [Fintype G] {D : ℕ} (a : Chart G X D) (w : Word G) : X :=
  if h : w ∈ words G D then a ⟨w,h⟩ else a ⟨[],by simp⟩

theorem atWord_eq {G X : Type} [Fintype G] {D : ℕ} (a : Chart G X D)
    {w : Word G} (h : w ∈ words G D) : atWord a w = a ⟨w,h⟩ := dite_eq_left h

theorem mem_chart {w : SubgroupTestValue.Word} (h : w ∈ W T) :
    traversal T.nGen w ∈ words (Fin T.nGen) (depth T) := by
  obtain ⟨c,hc,hw⟩ := List.mem_flatMap.mp h
  exact traversal_mem T c hc w hw

def valid (z : Challenge b) (r : R T b) : Prop :=
  legal (accepts T) 0 (flags r) ∧ (atWord (table r) []).val / paints T = z.val ∧
  ∀ w ∈ W T,
    let u := traversal T.nGen w
    let v := (atWord (table r) u).val
    (atWord (flags r) u = 0 ∧ v / paints T = z.val) ∨
      (atWord (flags r) u ≠ 0 ∧ v % paints T ≠ (atWord (table r) []).val % paints T)

private theorem decode_table (r : R T b) :
    r.val / bitCount T = (vector (wordOrder _ _) (table r)).val := by
  obtain ⟨⟨a,k⟩,rfl⟩ := (pack T b).surjective r
  rw [table, Equiv.symm_apply_apply]
  exact pair_div (vector (wordOrder _ _) a) (vector (wordOrder _ _) k)

private theorem decode_flags (r : R T b) :
    r.val % bitCount T = (vector (wordOrder _ _) (flags r)).val := by
  obtain ⟨⟨a,k⟩,rfl⟩ := (pack T b).surjective r
  rw [flags, Equiv.symm_apply_apply]
  exact pair_mod (vector (wordOrder _ _) a) (vector (wordOrder _ _) k)

private theorem digit_at {m : ℕ} (a : Chart (Fin T.nGen) (Fin m) (depth T))
    {w : Word (Fin T.nGen)} (hw : w ∈ words (Fin T.nGen) (depth T)) :
    digit m (vector (wordOrder _ _) a) (wordNo w) = (atWord a w).val := by
  rw [atWord_eq a hw]
  exact digit_vector (wordOrder _ _) a ⟨w,hw⟩

theorem rawOK_iff (z : Challenge b) (r : R T b) :
    rawOK T b z (r.val / bitCount T) (r.val % bitCount T) ↔ valid z r := by
  have he := digit_at (table r) (w := []) (by simp)
  rw [wordNo] at he
  rw [rawOK, valid, decode_table r, decode_flags r, he]
  refine and_congr (checked_iff T (0 : Fin 2) (flags r))
    (and_congr Iff.rfl (forall_congr' fun w => forall_congr' fun hw => ?_))
  dsimp only
  rw [traversalNo_eq, digit_at (table r) (mem_chart hw), digit_at (flags r) (mem_chart hw)]
  have hf : (atWord (flags r) (traversal T.nGen w)).val = 0 ↔
      atWord (flags r) (traversal T.nGen w) = 0 :=
    ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  exact or_congr (and_congr hf Iff.rfl) (and_congr (not_congr hf) Iff.rfl)

/-- On opposite signs, tag equality implies both local tests and exact agreement
of both directed suffix lists. No failure tag can be mistaken for success. -/
theorem label_eq_iff (z z' : Challenge b) (r r' : R T b) (i j : Fin T.nGen) :
    label z r i false = label z' r' j true ↔
      valid z r ∧ valid z' r' ∧ portLabel (table r) (i,false) = portLabel (table r') (j,true) := by
  rw [Fin.ext_iff]
  change rawLabel T b z r i false = rawLabel T b z' r' j true ↔ _
  have hn (a : R T b) (g : Fin T.nGen) (d : Bool) :
      portNo T.nGen (depth T - 1) (radix T b) (a.val / bitCount T) g d =
        labelNo (D := (depth T).pred) (portLabel (table a) (g,d)) := by
    rw [decode_table]
    exact portNo_eq (D := (depth T).pred) (table a) g d
  simp only [rawLabel, rawOK_iff, hn]
  by_cases h : valid z r <;> by_cases h' : valid z' r' <;>
    simp only [h, h', ↓reduceIte, Encodable.encode_injective.eq_iff, Prod.mk.injEq,
      labelNo_inj.eq_iff] <;> simp
  rfl

/-- The two rows of the port test, without any reference to the label encoding.
An inverse letter transfers the suffix in the opposite direction. -/
theorem label_eq_iff_suffixes (z z' : Challenge b) (r r' : R T b) (i j : Fin T.nGen) :
    label z r i false = label z' r' j true ↔
      valid z r ∧ valid z' r' ∧ i = j ∧
      ∀ w : Word (Fin T.nGen), w.length < depth T →
        atWord (table r) ((i,false) :: w) = atWord (table r') w ∧
        atWord (table r') ((j,true) :: w) = atWord (table r) w := by
  simp only [label_eq_iff, portLabel, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, funext_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [← forall_and, Subtype.forall]
  refine forall_congr' fun w => ?_
  rw [← mem_short (D := depth T) w]
  refine forall_congr' fun hw => ?_
  have h := (mem_short w).mp hw
  have hm (a : Letter (Fin T.nGen)) : a :: w ∈ words (Fin T.nGen) (depth T) :=
    (mem_words _).mpr h
  rw [atWord_eq _ (hm _), atWord_eq _ ((mem_words w).mpr h.le),
    atWord_eq _ (hm _), atWord_eq _ ((mem_words w).mpr h.le)]
  exact and_comm.trans (and_congr Iff.rfl eq_comm)

section Completeness

/-- A word contributes no edge at a fixed point. -/
def permutationGraph {V X : Type} (L : List X) (F : X → Equiv.Perm V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ w ∈ L, F w i = j ∨ F w j = i
  symm := ⟨by rintro i j ⟨h,w,hw,e⟩; exact ⟨h.symm,w,hw,e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem permutationGraph_degree_le {V X : Type} [Fintype V] (L : List X)
    (F : X → Equiv.Perm V) (v : V) : (permutationGraph L F).degree v ≤ 2 * L.length := by
  let ends := (L.map fun w => F w v) ++ (L.map fun w => (F w).symm v)
  have hsub : (permutationGraph L F).neighborFinset v ⊆ ends.toFinset := by
    intro u hu
    obtain ⟨_,w,hw,h⟩ := ((permutationGraph L F).mem_neighborFinset v u).mp hu
    apply List.mem_toFinset.mpr
    rcases h with h | h
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨w,hw,h⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w,hw,(F w).symm_apply_eq.mpr h.symm⟩))
  refine (card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
  simp [ends, two_mul]

private theorem greedy_colorable {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hd : ∀ v, G.degree v ≤ d) : G.Colorable (d + 1) := by
  have partialColor (S : Finset V) : ∃ c : V → Fin (d + 1),
      ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → c i ≠ c j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert v S _ ih =>
      obtain ⟨c,hc⟩ := ih
      have hlt : ((G.neighborFinset v).image c).card < (univ : Finset (Fin (d + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (hd v))
      obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      have free {j} (e : G.Adj v j) : k ≠ c j :=
        fun he => hk (mem_image.mpr ⟨j, (G.mem_neighborFinset v j).mpr e, he.symm⟩)
      refine ⟨fun i => if i = v then k else c i, ?_⟩
      intro i hi j hj e
      by_cases h : i = v
      · subst i
        simpa only [ite_true, e.ne', ite_false] using free e
      by_cases h' : j = v
      · subst j
        simpa only [ite_true, h, ite_false] using (free e.symm).symm
      · simp only [h, h', ite_false]
        exact hc i ((mem_insert.mp hi).resolve_left h) j ((mem_insert.mp hj).resolve_left h') e
  obtain ⟨c,hc⟩ := partialColor univ
  exact ⟨SimpleGraph.Coloring.mk c fun {i j} => hc i (mem_univ i) j (mem_univ j)⟩

theorem greedy_coloring {V X : Type} [Fintype V] (L : List X) (F : X → Equiv.Perm V) :
    ∃ c : V → Fin (2 * L.length + 1), ∀ w ∈ L, ∀ i, F w i ≠ i → c (F w i) ≠ c i := by
  obtain ⟨c⟩ := greedy_colorable (permutationGraph L F) (permutationGraph_degree_le L F)
  exact ⟨c, fun w hw i hi => c.valid ⟨hi,w,hw,.inr rfl⟩⟩

def links {G V : Type} (P : G → Equiv.Perm V) : Equiv.Perm (V × G) where
  toFun p := (P p.2 p.1, p.2)
  invFun p := ((P p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def modelMatching {g : ℕ} (σ : FiniteAction g) : Equiv.Perm (Fin σ.N × Fin g) :=
  links σ.σ

@[simp] theorem modelMatching_apply {g : ℕ} (σ : FiniteAction g) (i : Fin σ.N) (a : Fin g) :
    modelMatching σ (i,a) = (σ.σ a i,a) := rfl

/-- A vertex is counted once if it fails any supported test, regardless of
the number or weights of the tests it fails. -/
def failingRoots (T : SubgroupTestData) (σ : FiniteAction T.nGen) : Finset (Fin σ.N) :=
  univ.filter fun i => ∃ c ∈ T.challenges, 0 < c.1 ∧ ¬σ.Passes c.2.1 c.2.2 i

theorem failingRoots_eq_rejected (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    failingRoots T σ = rejected σ.σ (accepts T) := by
  ext i
  simp [failingRoots, rejected, accepts_iff, not_forall, Classical.not_imp]

theorem failingRoots_eq_empty_iff (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    failingRoots T σ = ∅ ↔ K2.FA.Perfect T σ := by
  rw [failingRoots_eq_rejected, eq_empty_iff_forall_notMem]
  simp only [rejected, mem_filter, mem_univ, true_and, not_not, accepts_iff]
  exact ⟨fun h c hc hp i => h i c hc hp, fun h i c hc hp => h c hc hp i⟩

/-- Positive tails whose own root or matched head fails. This set is fixed
before the challenges, so both encoders know which ports to omit. -/
def incidentPorts (T : SubgroupTestData) (σ : FiniteAction T.nGen) : Finset (Port T σ.N) :=
  let out := failingRoots T σ ×ˢ (univ : Finset (Fin T.nGen))
  out ∪ out.image (modelMatching σ).symm

theorem incidentPorts_card_le (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    (incidentPorts T σ).card ≤ 2 * T.nGen * (failingRoots T σ).card := by
  unfold incidentPorts
  refine (card_union_le _ _).trans ?_
  rw [card_image_of_injective _ (modelMatching σ).symm.injective, card_product, card_univ,
    Fintype.card_fin]
  exact le_of_eq (by ring)

def honest (σ : FiniteAction T.nGen) (z : Fin σ.N → Challenge b)
    (c : Fin σ.N → Paint T) (i : Fin σ.N) : R T b :=
  pack T b ((fun w => finProdFinEquiv (z (path σ.σ w.val i), c (path σ.σ w.val i))),
    fun w => if path σ.σ w.val i = i then 0 else 1)

theorem honest_valid_iff (σ : FiniteAction T.nGen)
    (z : Fin σ.N → Challenge b) (c : Fin σ.N → Paint T)
    (hc : ∀ w ∈ W T, ∀ i, σ.wordPerm w i ≠ i → c (σ.wordPerm w i) ≠ c i) (i : Fin σ.N) :
    valid (z i) (honest σ z c i) ↔ i ∉ failingRoots T σ := by
  rw [failingRoots_eq_rejected]
  simp only [valid, legal, flags, table, honest, Equiv.symm_apply_apply, rejected, mem_filter,
    mem_univ, true_and, not_not]
  refine ⟨fun h => ?_, fun h => ⟨⟨by simp [path], ?_⟩, ?_, ?_⟩⟩
  · simpa using h.1.2
  · simpa using h
  · rw [atWord_eq _ (w := []) (D := depth T) (G := Fin T.nGen) (by simp)]
    exact pair_div (z i) (c i)
  · intro w hw
    rw [atWord_eq _ (mem_chart hw), atWord_eq _ (mem_chart hw),
      atWord_eq _ (w := []) (D := depth T) (G := Fin T.nGen) (by simp)]
    simp only [path_traversal, path, Equiv.refl_apply, pair_div, pair_mod]
    by_cases h : σ.wordPerm w i = i
    · simp [h]
    · exact .inr ⟨by simp [h], fun he => hc w hw i h (Fin.ext he)⟩

theorem honest_valid (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ)
    (z : Fin σ.N → Challenge b) (c : Fin σ.N → Paint T)
    (hc : ∀ w ∈ W T, ∀ i, σ.wordPerm w i ≠ i → c (σ.wordPerm w i) ≠ c i) (i : Fin σ.N) :
    valid (z i) (honest σ z c i) := by
  rw [honest_valid_iff σ z c hc, (failingRoots_eq_empty_iff T σ).mpr hy]
  exact notMem_empty _

theorem honest_ports (σ : FiniteAction T.nGen) (z : Fin σ.N → Challenge b)
    (c : Fin σ.N → Paint T) (i : Fin σ.N) (g : Fin T.nGen) :
    portLabel (table (honest σ z c i)) (g,false) =
      portLabel (table (honest σ z c (σ.σ g i))) (g,true) := by
  simp only [table, honest, Equiv.symm_apply_apply, portLabel, Bool.false_eq_true,
    ↓reduceIte, Prod.mk.injEq, true_and]
  constructor
  · funext w
    simp [path, step]
  · funext w
    rfl

/-- For any action, the truthful registry disagrees exactly on the ports
incident to a failing root, simultaneously for every width and word. -/
theorem honest_fixed_coloring (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    ∃ c : Fin σ.N → Paint T,
      (∀ w ∈ W T, ∀ i, σ.wordPerm w i ≠ i → c (σ.wordPerm w i) ≠ c i) ∧
      ∀ b, ∀ z : Fin σ.N → Challenge b, ∀ p,
        labels z (honest σ z c) false p = labels z (honest σ z c) true (modelMatching σ p) ↔
          p ∉ incidentPorts T σ := by
  obtain ⟨c,hc⟩ := greedy_coloring (W T) σ.wordPerm
  refine ⟨c,hc,fun b z => ?_⟩
  rintro ⟨i,g⟩
  simp [labels, label_eq_iff, honest_valid_iff σ z c hc, incidentPorts,
    mem_image, Equiv.symm_apply_eq, not_or]
  exact fun _ _ => honest_ports σ z c i g

/-- Both the coloring and the matching are fixed before the challenge word,
even before its alphabet size is chosen. -/
theorem yes_fixed_coloring (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ) :
    ∃ c : Fin σ.N → Paint T,
      (∀ w ∈ W T, ∀ i, σ.wordPerm w i ≠ i → c (σ.wordPerm w i) ≠ c i) ∧
      ∀ b, ∀ z : Fin σ.N → Challenge b, ∀ p,
        labels z (honest σ z c) false p = labels z (honest σ z c) true (modelMatching σ p) := by
  obtain ⟨c,hc,he⟩ := honest_fixed_coloring T σ
  refine ⟨c,hc,fun b z p => (he b z p).mpr ?_⟩
  simp [incidentPorts, (failingRoots_eq_empty_iff T σ).mpr hy]

theorem yes_model (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ)
    (b : ℕ) (z : Fin σ.N → Challenge b) :
    ∃ r : Fin σ.N → R T b, ∀ p, labels z r false p = labels z r true (modelMatching σ p) := by
  obtain ⟨c,_,hc⟩ := yes_fixed_coloring σ hy
  exact ⟨honest σ z c, hc b z⟩

theorem yes_all_agree (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ) (b : ℕ) :
    ∃ M : Equiv.Perm (Port T σ.N), ∀ z : Fin σ.N → Challenge b, ∃ r : Fin σ.N → R T b,
      ∀ p, labels z r false p = labels z r true (M p) :=
  ⟨modelMatching σ, yes_model σ hy b⟩

end Completeness

section Routing

theorem err_le_of_eq {X Y : Type} {a a' : X} {b b' : Y} (h : b = b' → a = a') :
    err a a' ≤ err b b' := by
  by_cases e : b = b'
  · simp [err, e, h e]
  · unfold err; split_ifs <;> simp_all

theorem err_triangle {X : Type} (a b c : X) : err a c ≤ err a b + err b c := by
  by_cases h : a = b
  · simp [err, h]
  by_cases h' : b = c
  · simp [err, h']
  simp only [err, h, h', ite_false]
  split <;> norm_num

/-- The completion uses only the original permutation. In particular it works
simultaneously for all block inputs, all registries, and all challenge widths. -/
theorem repair_matching (M : Equiv.Perm (Port T n)) :
    ∃ P : Fin T.nGen → Equiv.Perm (Fin n),
      (∀ i g, (M (i,g)).2 = g → M (i,g) = (P g i,g)) ∧
      ∀ (b : ℕ) (z : Fin n → Challenge b) (r : Fin n → R T b),
        mismatch (links P) z r ≤ mismatch M z r := by
  have complete (g : Fin T.nGen) : ∃ π : Equiv.Perm (Fin n),
      ∀ i, (M (i,g)).2 = g → M (i,g) = (π i,g) := by
    let S := {i : Fin n // (M (i,g)).2 = g}
    have inj : Function.Injective (fun i : S => (M (i.val,g)).1) := by
      intro i j e
      have he : M (i.val,g) = M (j.val,g) := Prod.ext e (i.prop.trans j.prop.symm)
      exact Subtype.ext (congrArg Prod.fst (M.injective he))
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
      (fun i => (M (i.val,g)).1) Subtype.val_injective inj
    exact ⟨π,fun i hi => Prod.ext (hπ ⟨i,hi⟩).symm hi⟩
  choose P hP using complete
  refine ⟨P,fun i g => hP g i,fun b z r => sum_le_sum ?_⟩
  rintro ⟨i,g⟩ _
  apply err_le_of_eq
  intro h
  have hg : (M (i,g)).2 = g := ((label_eq_iff_suffixes _ _ _ _ _ _).mp h).2.2.1.symm
  rw [hP g i hg] at h
  exact h

variable (P : Fin T.nGen → Equiv.Perm (Fin n)) (z : Fin n → Challenge b) (r : Fin n → R T b)

def edgeError (g : Fin T.nGen) (i : Fin n) : ℝ :=
  err (label (z i) (r i) g false) (label (z (P g i)) (r (P g i)) g true)

theorem edgeError_bound (g : Fin T.nGen) :
    ∑ i, edgeError P z r g i ≤ mismatch (links P) z r := by
  rw [mismatch, Fintype.sum_prod_type_right]
  exact single_le_sum (f := fun a => ∑ i, edgeError P z r a i)
    (fun a _ => sum_nonneg fun i _ => err_nonneg _ _) (mem_univ g)

def failed (i : Fin n) : ℝ := if valid (z i) (r i) then 0 else 1

theorem failed_nonneg (i : Fin n) : 0 ≤ failed z r i := by
  unfold failed; split <;> norm_num

theorem failed_bound (hg : 0 < T.nGen) : ∑ i, failed z r i ≤ mismatch (links P) z r := by
  refine le_trans (sum_le_sum ?_) (edgeError_bound P z r ⟨0,hg⟩)
  intro i _
  by_cases hv : valid (z i) (r i)
  · rw [failed, ite_eq_left hv]; exact err_nonneg _ _
  · simp [failed, hv, edgeError, err, label_eq_iff]

/-- The same comparison transports a forward suffix and an inverse suffix
in opposite directions. -/
theorem transports {g : Fin T.nGen} {i : Fin n}
    (he : label (z i) (r i) g false = label (z (P g i)) (r (P g i)) g true)
    {w : Word (Fin T.nGen)} (hw : w.length < depth T) :
    atWord (table (r i)) ((g,false) :: w) = atWord (table (r (P g i))) w ∧
    atWord (table (r (P g i))) ((g,true) :: w) = atWord (table (r i)) w :=
  ((label_eq_iff_suffixes _ _ _ _ _ _).mp he).2.2.2 w hw

theorem step_bound (a : Letter (Fin T.nGen)) {w : Word (Fin T.nGen)}
    (hw : w.length < depth T) :
    ∑ i, err (atWord (table (r i)) (a :: w)) (atWord (table (r (step P a i))) w)
      ≤ mismatch (links P) z r := by
  rcases a with ⟨g,d⟩
  refine le_trans ?_ (edgeError_bound P z r g)
  cases d with
  | false =>
    exact sum_le_sum fun i _ => err_le_of_eq fun e => (transports P z r e hw).1
  | true =>
    rw [← Equiv.sum_comp (P g).symm (edgeError P z r g)]
    refine sum_le_sum fun i _ => err_le_of_eq fun e => ?_
    have h := (transports P z r (g := g) (i := (P g).symm i) e hw).2
    rw [Equiv.apply_symm_apply] at h
    exact h

def pathError (w : Word (Fin T.nGen)) (i : Fin n) : ℝ :=
  err (atWord (table (r i)) w) (atWord (table (r (path P w i))) [])

/-- Summing after the prefix permutation charges at most one copy of the
total mismatch count per step, irrespective of the action size. -/
theorem path_bound (w : Word (Fin T.nGen)) (hw : w.length ≤ depth T) :
    ∑ i, pathError P r w i ≤ w.length * mismatch (links P) z r := by
  induction w with
  | nil => simp [pathError, path, err]
  | cons a w ih =>
    have he : w.length < depth T := hw
    calc
      _ ≤ ∑ i, (err (atWord (table (r i)) (a :: w)) (atWord (table (r (step P a i))) w) +
            pathError P r w (step P a i)) := sum_le_sum fun _ _ => err_triangle _ _ _
      _ = (∑ i, err (atWord (table (r i)) (a :: w)) (atWord (table (r (step P a i))) w)) +
            ∑ j, pathError P r w j := by
        rw [sum_add_distrib, Equiv.sum_comp (step P a) (pathError P r w)]
      _ ≤ mismatch (links P) z r + w.length * mismatch (links P) z r :=
        add_le_add (step_bound P z r a he) (ih he.le)
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

end Routing

section BadRoots

abbrev Query (T : SubgroupTestData) := Fin (W T).length

def route (T : SubgroupTestData) (k : Query T) :=
  traversal T.nGen ((W T).get k)

private theorem length_sum (T : SubgroupTestData) :
    (∑ k : Query T, ((W T).get k).length) = ((W T).map List.length).sum := by
  have h := congrArg (fun L : List SubgroupTestValue.Word => (L.map List.length).sum)
    (List.ofFn_get (W T))
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using h

private theorem accepts_of_flags {f g : ↥(words (Fin T.nGen) (depth T)) → Prop}
    (hf : accepts T f)
    (h : ∀ w ∈ W T, ∀ hw, f ⟨traversal T.nGen w,hw⟩ ↔ g ⟨traversal T.nGen w,hw⟩) :
    accepts T g := by
  intro c hc hp
  obtain ⟨d,hd,hl⟩ := hf c hc hp
  refine ⟨d,hd,fun l hld => ?_⟩
  obtain ⟨hi,he⟩ := hl l hld
  have hm : c.2.1[l.1] ∈ W T := List.mem_flatMap.mpr ⟨c,hc,List.getElem_mem hi⟩
  exact ⟨hi,he.trans (exists_congr (h _ hm))⟩

variable (P : Fin T.nGen → Equiv.Perm (Fin n)) (z : Fin n → Challenge b) (r : Fin n → R T b)

def queryCost (u : Word (Fin T.nGen)) (i : Fin n) : ℝ :=
  failed z r (path P u i) + pathError P r u i + collision (path P u) z i

theorem queryCost_nonneg (u : Word (Fin T.nGen)) (i : Fin n) :
    0 ≤ queryCost P z r u i :=
  add_nonneg (add_nonneg (failed_nonneg _ _ _) (err_nonneg _ _)) (collision_nonneg _ _ _)

private theorem valid_of_failed_lt_one (i : Fin n) (h : failed z r i < 1) : valid (z i) (r i) := by
  by_contra hv
  simp [failed, hv] at h

/-- A genuine loop has the root paint. A moved endpoint can give a false
fixation only by copying the root challenge. -/
theorem truthful_at (i : Fin n) (hv : valid (z i) (r i)) (w : SubgroupTestValue.Word)
    (hw : w ∈ W T) (h : queryCost P z r (traversal T.nGen w) i < 1) :
    atWord (flags (r i)) (traversal T.nGen w) = 0 ↔ path P (traversal T.nGen w) i = i := by
  let u := traversal T.nGen w
  let j := path P u i
  change failed z r j + pathError P r u i + collision (path P u) z i < 1 at h
  have hf := failed_nonneg z r j
  have he : 0 ≤ pathError P r u i := err_nonneg _ _
  have hc := collision_nonneg (path P u) z i
  have hj := valid_of_failed_lt_one z r j (by linarith)
  have hpath : atWord (table (r i)) u = atWord (table (r j)) [] := by
    by_contra hne
    have : pathError P r u i = 1 := ite_eq_right hne
    linarith
  change atWord (flags (r i)) u = 0 ↔ j = i
  rcases hv.2.2 w hw with ⟨hfix,hz⟩ | ⟨hmove,hpaint⟩
  · refine iff_of_true hfix ?_
    by_contra hne
    have hz' : z j = z i := Fin.ext (hj.2.1.symm.trans
      ((congrArg (fun x => x.val / paints T) hpath.symm).trans hz))
    have : collision (path P u) z i = 1 := by
      simp [collision, show path P u i ≠ i from hne, show z (path P u i) = z i from hz']
    linarith
  · refine iff_of_false hmove fun e => hpaint ?_
    rw [e] at hpath
    exact congrArg (fun x => x.val % paints T) hpath

theorem reject_covered (i : Fin n) :
    (if accepts T (fun w => path P w.val i = i) then (0 : ℝ) else 1) ≤
      failed z r i + ∑ k, queryCost P z r (route T k) i := by
  have hn (k : Query T) : 0 ≤ queryCost P z r (route T k) i := queryCost_nonneg _ _ _ _ _
  have hf := failed_nonneg z r i
  have hs := sum_nonneg (s := univ) fun k _ => hn k
  split
  · exact add_nonneg hf hs
  · rename_i hbad
    by_contra! h
    have hv := valid_of_failed_lt_one z r i (by linarith)
    apply hbad
    refine accepts_of_flags hv.1.2 ?_
    intro w hw hm
    have hlt : queryCost P z r (traversal T.nGen w) i < 1 := by
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hw
      have hk := single_le_sum (f := fun k => queryCost P z r (route T k) i)
        (fun k _ => hn k) (mem_univ k)
      exact lt_of_le_of_lt hk (by linarith)
    have ht := truthful_at P z r i hv w hw hlt
    rw [atWord_eq _ hm] at ht
    exact ht

theorem mismatch_nonneg (M : Equiv.Perm (Port T n)) : 0 ≤ mismatch M z r :=
  sum_nonneg fun _ _ => err_nonneg _ _

private theorem queryCost_bound_on (hg : 0 < T.nGen) (k : Query T) (S : Finset (Fin n)) :
    ∑ i ∈ S, queryCost P z r (route T k) i ≤
      mismatch (links P) z r + ((W T).get k).length * mismatch (links P) z r +
        movedCountOn (path P (route T k)) S z := by
  unfold queryCost
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
    add_nonneg (failed_nonneg _ _ _) (err_nonneg _ _)).trans ?_
  rw [sum_add_distrib, Equiv.sum_comp (path P (route T k)) (failed z r)]
  exact add_le_add (failed_bound P z r hg)
    ((path_bound P z r (route T k) ((mem_words _).mp (mem_chart (List.get_mem (W T) k)))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (traversal_length _ _))
        (mismatch_nonneg z r _)))

theorem queryCost_bound (hg : 0 < T.nGen) (k : Query T) :
    ∑ i, queryCost P z r (route T k) i ≤
      mismatch (links P) z r + ((W T).get k).length * mismatch (links P) z r +
        movedCount (path P (route T k)) z :=
  queryCost_bound_on P z r hg k univ

/-- Only collisions at rejected roots need to be counted. The `1 + |W|`
terms in `s` charge local failures at roots and endpoints respectively. -/
theorem rejected_bound_on (hg : 0 < T.nGen) (S : Finset (Fin n))
    (hS : rejected P (accepts T) ⊆ S) :
    ((rejected P (accepts T)).card : ℝ) ≤
      s T * mismatch (links P) z r + ∑ k, movedCountOn (path P (route T k)) S z := by
  have he : (S.filter fun i => ¬accepts T (fun w => path P w.val i = i)) =
      rejected P (accepts T) := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
      fun hi => mem_filter.mpr ⟨hS hi,(mem_filter.mp hi).2⟩⟩
  have hf : ∑ i ∈ S, failed z r i ≤ mismatch (links P) z r :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => failed_nonneg z r i).trans
      (failed_bound P z r hg)
  calc
    _ = ∑ i ∈ S, if accepts T (fun w => path P w.val i = i) then (0 : ℝ) else 1 := by
      rw [← he]
      simp [card_filter, ite_not]
    _ ≤ ∑ i ∈ S, (failed z r i + ∑ k, queryCost P z r (route T k) i) :=
      sum_le_sum fun i _ => reject_covered P z r i
    _ = (∑ i ∈ S, failed z r i) + ∑ k, ∑ i ∈ S, queryCost P z r (route T k) i := by
      rw [sum_add_distrib, sum_comm (f := fun i k => queryCost P z r (route T k) i)]
    _ ≤ mismatch (links P) z r + ∑ k : Query T,
          (mismatch (links P) z r + ((W T).get k).length * mismatch (links P) z r +
            movedCountOn (path P (route T k)) S z) :=
      add_le_add hf (sum_le_sum fun k _ => queryCost_bound_on P z r hg k S)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← sum_mul, ← Nat.cast_sum, length_sum, s_eq]
      push_cast
      ring

theorem rejected_bound (hg : 0 < T.nGen) :
    ((rejected P (accepts T)).card : ℝ) ≤
      s T * mismatch (links P) z r + ∑ k, movedCount (path P (route T k)) z :=
  rejected_bound_on P z r hg univ (subset_univ _)

end BadRoots

/-- Agreement for every word characterizes the matching itself. One word
forces generator preservation; one bit then suffices to mark each root in turn
and test the same action at every root. -/
theorem all_agree_iff_links (hg : 0 < T.nGen) (hn : 0 < n) (hb : 0 < b)
    (M : Equiv.Perm (Port T n)) :
    (∀ z : Fin n → Challenge b, ∃ r : Fin n → R T b,
      ∀ p, labels z r false p = labels z r true (M p)) ↔
    ∃ P : Fin T.nGen → Equiv.Perm (Fin n), M = links P ∧ K2.FA.Perfect T ⟨n,hn,P⟩ := by
  constructor
  · intro hM
    obtain ⟨P,hkeep,_⟩ := repair_matching M
    have he : M = links P := by
      obtain ⟨r,hr⟩ := hM (fun _ => ⟨0,by positivity⟩)
      apply Equiv.ext
      rintro ⟨i,g⟩
      exact hkeep i g ((label_eq_iff_suffixes _ _ _ _ _ _).mp (hr (i,g))).2.2.1.symm
    subst M
    let σ : FiniteAction T.nGen := ⟨n,hn,P⟩
    refine ⟨P,rfl,fun c hc hp i => (accepts_iff T σ i).mp ?_ c hc hp⟩
    let z : Fin n → Challenge b := fun j =>
      if j = i then ⟨1, Nat.lt_of_le_of_lt hb Nat.lt_two_pow_self⟩ else ⟨0, by positivity⟩
    obtain ⟨r,hr⟩ := hM z
    have hm : mismatch (links P) z r ≤ 0 := by simp [mismatch, hr, err]
    have hv (j : Fin n) : valid (z j) (r j) :=
      ((label_eq_iff _ _ _ _ _ _).mp (hr (j,⟨0,hg⟩))).1
    refine accepts_of_flags (hv i).1.2 ?_
    intro w hw hu
    let u := traversal T.nGen w
    have hcol : collision (path P u) z i = 0 := by
      by_cases h : path P u i = i <;> simp [collision, z, h]
    have ht : queryCost P z r u i < 1 := by
      rw [queryCost, failed, ite_eq_left (hv _), hcol, zero_add, add_zero]
      have he := single_le_sum (f := pathError P r u) (fun _ _ => err_nonneg _ _) (mem_univ i)
      exact lt_of_le_of_lt (he.trans ((path_bound P z r u ((mem_words _).mp hu)).trans
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hm))) zero_lt_one
    simpa only [atWord_eq _ hu] using truthful_at P z r i (hv i) w hw ht
  · rintro ⟨P,rfl,hy⟩
    exact yes_model ⟨n,hn,P⟩ hy b

theorem all_agree_iff_perfect (hg : 0 < T.nGen) (hn : 0 < n) (hb : 0 < b) :
    (∃ M : Equiv.Perm (Port T n), ∀ z : Fin n → Challenge b, ∃ r : Fin n → R T b,
      ∀ p, labels z r false p = labels z r true (M p)) ↔
    ∃ σ : FiniteAction T.nGen, σ.N = n ∧ K2.FA.Perfect T σ := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨P,_,hy⟩ := (all_agree_iff_links hg hn hb M).mp hM
    exact ⟨⟨n,hn,P⟩,rfl,hy⟩
  · rintro ⟨σ,rfl,hy⟩
    exact yes_all_agree σ hy b

section Soundness

variable {η ε : ℝ} {Ω : Type} [Fintype Ω]

theorem failingRoots_gap {σ : FiniteAction T.nGen} (hw : 0 < T.totalWeight)
    (hgap : η ≤ 1 - T.value σ) : η * σ.N ≤ ((failingRoots T σ).card : ℝ) := by
  rw [failingRoots_eq_rejected, ← le_div_iff₀ (Nat.cast_pos.mpr σ.N_pos)]
  linarith only [accepted_mass T σ hw, hgap]

private theorem repaired_rejected_bound (hg : 0 < T.nGen) (M : Equiv.Perm (Port T n)) :
    ∃ P : Fin T.nGen → Equiv.Perm (Fin n),
      ∀ S : Finset (Fin n), rejected P (accepts T) ⊆ S →
      ∀ (b : ℕ) (z : Fin n → Challenge b) (r : Fin n → R T b),
        ((rejected P (accepts T)).card : ℝ) ≤
          s T * mismatch M z r + ∑ k, movedCountOn (path P (route T k)) S z := by
  obtain ⟨P,_,hP⟩ := repair_matching M
  refine ⟨P,fun S hS b z r => (rejected_bound_on P z r hg S hS).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hP b z r) (Nat.cast_nonneg _)) le_rfl

theorem pointwise_gap_at_size (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ)
    (M : Equiv.Perm (Port T n)) :
    ∃ P : Fin T.nGen → Equiv.Perm (Fin n),
      ∀ (b : ℕ) (z : Fin n → Challenge b) (r : Fin n → R T b),
        η * n ≤ s T * mismatch M z r + ∑ k, movedCount (path P (route T k)) z := by
  obtain ⟨P,hP⟩ := repaired_rejected_bound hg M
  have hlow := failingRoots_gap hw (hgap ⟨n,hn,P⟩ rfl)
  rw [failingRoots_eq_rejected] at hlow
  exact ⟨P,fun b z r => hlow.trans (hP univ (subset_univ _) b z r)⟩

theorem pointwise_gap (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ, η ≤ 1 - T.value σ) (M : Equiv.Perm (Port T n)) :
    ∃ P : Fin T.nGen → Equiv.Perm (Fin n),
      ∀ (b : ℕ) (z : Fin n → Challenge b) (r : Fin n → R T b),
        η * n ≤ s T * mismatch M z r + ∑ k, movedCount (path P (route T k)) z :=
  pointwise_gap_at_size hg hw hn (fun σ _ => hgap σ) M

theorem expected_collisions_on (P : Fin T.nGen → Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) {a : ℝ} (hZ : n * (b : ℝ) - a ≤ entropy (law p Z)) :
    ∑ k, ∑ ω, p ω * movedCountOn (path P (route T k)) S (Z ω) ≤
      ((W T).length : ℝ) * (S.card * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt (S.card * a)) := by
  have hlog : Real.logb 2 (Fintype.card (Challenge b)) = b := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hbound (π : Equiv.Perm (Fin n)) :
      ∑ ω, p ω * movedCountOn π S (Z ω) ≤
        S.card * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt (S.card * a) := by
    rw [← law_expect p Z (movedCountOn π S)]
    have h := expected_movedCount_on π S (law p Z) (law_nonneg hp Z) (law_sum hp1 Z)
      (a := a) (by rwa [hlog])
    simpa only [Challenge, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _ : Query T, (S.card * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt (S.card * a)) :=
      sum_le_sum fun _ _ => hbound _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem full_collision_cost (n b : ℕ) (ε : ℝ) :
    n * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ((n : ℝ) * (n * ε)) =
      n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε) := by
  rw [← mul_assoc (n : ℝ), ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

theorem expected_collisions_le (P : Fin T.nGen → Equiv.Perm (Fin n))
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) :
    ∑ k, ∑ ω, p ω * movedCount (path P (route T k)) (Z ω) ≤
      ((W T).length : ℝ) * (n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε)) := by
  simpa only [card_univ, Fintype.card_fin, full_collision_cost, movedCount, movedCountOn] using
    expected_collisions_on P univ p hp hp1 Z hZ

private theorem collision_allowance (n : ℕ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8) :
    ((W T).length : ℝ) * (n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε)) ≤ η * n / 4 := by
  have hs : ((W T).length : ℝ) ≤ s T := Nat.cast_le.mpr (Nat.le_add_right _ _)
  calc
    _ ≤ (s T : ℝ) * (n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (n : ℝ) * ((s T : ℝ) / 2^b + 2 * s T * Real.sqrt ε) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (add_le_add hb he) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem expected_collisions (P : Fin T.nGen → Equiv.Perm (Fin n))
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) :
    ∑ k, ∑ ω, p ω * movedCount (path P (route T k)) (Z ω) ≤ η * n / 4 :=
  (expected_collisions_le P p hp hp1 Z hZ).trans (collision_allowance n hb he)

/-- The matching fixes an action before any challenges are drawn. Taking
`S = failingRoots T σ` charges only these roots and their word endpoints. -/
theorem matching_decodes_action_on (hg : 0 < T.nGen) (hn : 0 < n) (M : Equiv.Perm (Port T n)) :
    ∃ σ : FiniteAction T.nGen, σ.N = n ∧
      ∀ S : Finset (Fin σ.N), failingRoots T σ ⊆ S →
      ∀ {b : ℕ} {a : ℝ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      ∀ (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b),
        n * (b : ℝ) - a ≤ entropy (law p Z) →
        ((failingRoots T σ).card : ℝ) ≤ (s T : ℝ) * (∑ ω, p ω * mismatch M (Z ω) (r ω)) +
          ((W T).length : ℝ) * (S.card * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt (S.card * a)) := by
  obtain ⟨P,hP⟩ := repaired_rejected_bound hg M
  refine ⟨⟨n,hn,P⟩, rfl, ?_⟩
  intro S hS b a Ω inst p hp hp1 Z r hZ
  rw [failingRoots_eq_rejected] at hS ⊢
  calc
    _ = ∑ ω, p ω * ((rejected P (accepts T)).card : ℝ) := by rw [← sum_mul, hp1, one_mul]
    _ ≤ ∑ ω, p ω * ((s T : ℝ) * mismatch M (Z ω) (r ω) +
          ∑ k, movedCountOn (path P (route T k)) S (Z ω)) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hP S hS b (Z ω) (r ω)) (hp ω)
    _ = (s T : ℝ) * (∑ ω, p ω * mismatch M (Z ω) (r ω)) +
          ∑ k, ∑ ω, p ω * movedCountOn (path P (route T k)) S (Z ω) := by
      simp only [mul_add, mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun ω k => p ω * movedCountOn (path P (route T k)) S (Z ω))]
      exact congrArg (· + _) (sum_congr rfl fun ω _ => mul_left_comm _ _ _)
    _ ≤ _ := add_le_add le_rfl (expected_collisions_on P S p hp hp1 Z hZ)

/-- The whole-block estimate, without any gap promise. -/
theorem matching_decodes_action (hg : 0 < T.nGen) (hn : 0 < n) (M : Equiv.Perm (Port T n)) :
    ∃ σ : FiniteAction T.nGen, σ.N = n ∧
      ∀ {b : ℕ} {ε : ℝ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      ∀ (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b),
        n * (b : ℝ) - n * ε ≤ entropy (law p Z) →
        ((failingRoots T σ).card : ℝ) ≤ (s T : ℝ) * (∑ ω, p ω * mismatch M (Z ω) (r ω)) +
          ((W T).length : ℝ) * (n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε)) := by
  obtain ⟨σ,hσ,hbound⟩ := matching_decodes_action_on hg hn M
  refine ⟨σ,hσ,?_⟩
  intro b ε Ω inst p hp hp1 Z r hZ
  simpa only [card_univ, Fintype.card_fin, hσ, full_collision_cost] using
    hbound univ (subset_univ _) p hp hp1 Z r hZ

private theorem collision_allowance_on {f : ℕ} (hf : η * n ≤ (f : ℝ))
    (hb : (s T : ℝ) / 2^b ≤ 1 / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ Real.sqrt η / 8) :
    ((W T).length : ℝ) * (f * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ((f : ℝ) * (n * ε))) ≤
      (f : ℝ) / 4 := by
  have hs : ((W T).length : ℝ) ≤ s T := Nat.cast_le.mpr (Nat.le_add_right _ _)
  refine (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ f * ((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ((f : ℝ) * (n * ε)))).trans ?_
  have hr := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_mul' _ (Nat.cast_nonneg _)] at hr
  have hfr := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (f : ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hfr
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [div_eq_mul_inv (s T : ℝ)] at hb
  linarith only [hfr, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg f),
    mul_le_mul_of_nonneg_left he (mul_nonneg (Real.sqrt_nonneg (f : ℝ)) (Real.sqrt_nonneg (n : ℝ)))]

/-- Counting collisions only at the failing roots permits a challenge width
independent of the gap, and an entropy loss linear rather than quadratic in it. -/
theorem no_mismatch_local (hg : 0 < T.nGen) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s T : ℝ) / 2^b ≤ 1 / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ Real.sqrt η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n)) :
    24 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch M (Z ω) (r ω) := by
  obtain ⟨σ,hσ,hbound⟩ := matching_decodes_action_on hg hn M
  have hf := hgap σ hσ
  conv_lhs at hf => rw [hσ]
  have htotal := hbound (failingRoots T σ) Subset.rfl p hp hp1 Z r hZ
  have hc := collision_allowance_on hf hb he
  have hs : 0 < (s T : ℝ) := Nat.cast_pos.mpr (s_pos T)
  have hfee : (s T : ℝ) * (24 * alpha T η * ((T.nGen : ℝ) * n)) = 3 * η * n / 4 := by
    unfold alpha
    have hg' : 0 < (T.nGen : ℝ) := Nat.cast_pos.mpr hg
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hs
  rw [hfee]
  linarith only [hf, htotal, hc]

/-- The manuscript's unweighted NO promise suffices at this blocklength.
The collision charge leaves three quarters of the rejection budget. -/
theorem no_mismatch_of_failingRoots (hg : 0 < T.nGen) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n)) :
    24 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch M (Z ω) (r ω) := by
  have hη : η ≤ 1 := by
    let σ : FiniteAction T.nGen := ⟨n,hn,fun _ => Equiv.refl _⟩
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    rw [one_mul]
    exact (hgap σ rfl).trans (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  have h0 : 0 ≤ η := by linarith only [hb, show 0 ≤ (s T : ℝ) / 2^b by positivity]
  have hroot : η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le (by nlinarith only [h0,hη])
  exact no_mismatch_local hg hn hgap (hb.trans (by gcongr)) (he.trans (by gcongr))
    p hp hp1 Z r hZ M

theorem no_mismatch_at_size (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n)) :
    24 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch M (Z ω) (r ω) :=
  no_mismatch_of_failingRoots hg hn (fun σ h => failingRoots_gap hw (hgap σ h))
    hb he p hp hp1 Z r hZ M

private theorem weaken_mismatch_bound (n : ℕ) (hb : (s T : ℝ) / 2^b ≤ η / 8) :
    16 * alpha T η * ((T.nGen : ℝ) * n) ≤ 24 * alpha T η * ((T.nGen : ℝ) * n) := by
  have hη : 0 ≤ η := by linarith only [hb, show 0 ≤ (s T : ℝ) / 2^b by positivity]
  unfold alpha
  gcongr
  norm_num

/-- Section 2, inequality (2). The arbitrary sample space allows the tables
and flags to depend on the entire challenge vector and any auxiliary data.
There is a single matching outside the expectation. -/
theorem no_mismatch (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ, η ≤ 1 - T.value σ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n)) :
    16 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch M (Z ω) (r ω) :=
  (weaken_mismatch_bound n hb).trans
    (no_mismatch_at_size hg hw hn (fun σ _ => hgap σ) hb he p hp hp1 Z r hZ M)

/-- Fix the matching without increasing the expected loss. First minimize over
registries at each pair `(m,z)`; the original registry need not be independent
of either variable. Only then can the product law be used. -/
theorem exists_fixed_matching_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b) (M : Ω → Equiv.Perm (Port T n))
    (hind : ∀ m z, law p (fun ω => (M ω, Z ω)) (m,z) = law p M m * law p Z z) :
    ∃ (m : Equiv.Perm (Port T n)) (f : (Fin n → Challenge b) → Fin n → R T b),
      ∑ ω, p ω * mismatch m (Z ω) (f (Z ω)) ≤ ∑ ω, p ω * mismatch (M ω) (Z ω) (r ω) := by
  have : Nonempty (R T b) := ⟨⟨0, cardR_pos T b⟩⟩
  choose best _ hbest using fun (m : Equiv.Perm (Port T n)) (z : Fin n → Challenge b) =>
    exists_min_image univ (mismatch m z) univ_nonempty
  let f m z := mismatch m z (best m z)
  obtain ⟨m,_,hm⟩ := exists_min_image univ (fun m => ∑ z, law p Z z * f m z) univ_nonempty
  refine ⟨m, best m, ?_⟩
  calc
    _ = ∑ z, law p Z z * f m z := (law_expect p Z (f m)).symm
    _ = (∑ k, law p M k) * (∑ z, law p Z z * f m z) := by rw [law_sum hp1 M, one_mul]
    _ ≤ ∑ k, law p M k * (∑ z, law p Z z * f k z) := by
      rw [sum_mul]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (law_nonneg hp M k)
    _ = ∑ x, law p (fun ω => (M ω, Z ω)) x * f x.1 x.2 := by
      rw [Fintype.sum_prod_type]
      simp only [hind, mul_sum, mul_assoc]
    _ = ∑ ω, p ω * f (M ω) (Z ω) := law_expect p (fun ω => (M ω, Z ω)) (fun x => f x.1 x.2)
    _ ≤ _ := sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (hbest (M ω) (Z ω) (r ω) (mem_univ _)) (hp ω)

/-- The full size-`n` bound survives randomizing the matching independently
of the challenge word. The registry may still depend on both. -/
theorem no_mismatch_independent_of_failingRoots (hg : 0 < T.nGen) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Ω → Equiv.Perm (Port T n))
    (hind : ∀ m z, law p (fun ω => (M ω, Z ω)) (m,z) = law p M m * law p Z z) :
    24 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch (M ω) (Z ω) (r ω) := by
  obtain ⟨m,f,h⟩ := exists_fixed_matching_le p hp hp1 Z r M hind
  exact (no_mismatch_of_failingRoots hg hn hgap hb he p hp hp1 Z (f ∘ Z) hZ m).trans h

theorem no_mismatch_independent (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ, η ≤ 1 - T.value σ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Ω → Equiv.Perm (Port T n))
    (hind : ∀ m z, law p (fun ω => (M ω, Z ω)) (m,z) = law p M m * law p Z z) :
    16 * alpha T η * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch (M ω) (Z ω) (r ω) :=
  (weaken_mismatch_bound n hb).trans (no_mismatch_independent_of_failingRoots hg hn
    (fun σ _ => failingRoots_gap hw (hgap σ)) hb he p hp hp1 Z r hZ M hind)

end Soundness

/-- A concrete effective choice for the K2 half-gap; no logarithm needs
to be computed by the channel printer. -/
def challengeWidth (T : SubgroupTestData) := 16 * s T

theorem primrec_challengeWidth : Primrec challengeWidth :=
  Primrec.nat_mul.comp (Primrec.const 16) primrec_s

theorem challengeWidth_pos (T : SubgroupTestData) : 0 < challengeWidth T :=
  Nat.mul_pos (by decide) (s_pos T)

theorem challengeWidth_bound (T : SubgroupTestData) :
    (s T : ℝ) / 2 ^ challengeWidth T ≤ (1 / 2 : ℝ) / 8 := by
  have h : (16 : ℝ) * s T ≤ 2 ^ challengeWidth T := by
    exact_mod_cast (Nat.lt_two_pow_self (n := challengeWidth T)).le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The computable K2 input reduction, now with local label guarantees. The
YES matching does not depend even on the choice of challenge width. -/
theorem halting_registry_reduction :
    ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧ ∀ c,
      let T := f c
      0 < T.nGen ∧ 0 < T.totalWeight ∧
      ((c.eval 0).Dom → ∃ n, 0 < n ∧ ∃ M : Equiv.Perm (Port T n),
        ∀ b, ∀ z : Fin n → Challenge b, ∃ r : Fin n → R T b,
          ∀ i, labels z r false i = labels z r true (M i)) ∧
      (¬(c.eval 0).Dom → ∀ n, 0 < n → ∀ ε : ℝ, 2 * s T * Real.sqrt ε ≤ (1/2 : ℝ) / 8 →
        ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
        ∀ (Z : Ω → Fin n → Challenge (challengeWidth T)) (r : Ω → Fin n → R T (challengeWidth T)),
          n * (challengeWidth T : ℝ) - n * ε ≤ entropy (law p Z) →
          ∀ M : Equiv.Perm (Port T n),
            16 * alpha T (1/2) * ((T.nGen : ℝ) * n) ≤ ∑ ω, p ω * mismatch M (Z ω) (r ω)) := by
  obtain ⟨f,hf,hr⟩ := K2.FA.halting_reduction
  refine ⟨f,hf,fun c => ?_⟩
  obtain ⟨hg,hw,hy,hn⟩ := hr c
  refine ⟨hg,hw,?_,?_⟩
  · intro hh
    obtain ⟨σ,hσ⟩ := hy hh
    exact ⟨σ.N,σ.N_pos,modelMatching σ,yes_model σ hσ⟩
  · intro hh n hn' ε he Ω inst p hp hp1 Z r hZ M
    exact no_mismatch hg hw hn' (hn hh) (challengeWidth_bound _) he p hp hp1 Z r hZ M

#print axioms K2.FA.halting_reduction
#print axioms primrec_s
#print axioms primrec_cardR
#print axioms primrec_cardLabel
#print axioms primrec_rawLabel
#print axioms label_eq_iff_suffixes
#print axioms permutationGraph_degree_le
#print axioms greedy_coloring
#print axioms failingRoots_eq_empty_iff
#print axioms incidentPorts_card_le
#print axioms honest_valid_iff
#print axioms honest_fixed_coloring
#print axioms yes_fixed_coloring
#print axioms yes_model
#print axioms yes_all_agree
#print axioms repair_matching
#print axioms mismatch_eq_card
#print axioms mismatch_indexed
#print axioms rejected_bound_on
#print axioms rejected_bound
#print axioms all_agree_iff_links
#print axioms all_agree_iff_perfect
#print axioms failingRoots_eq_rejected
#print axioms failingRoots_gap
#print axioms pointwise_gap_at_size
#print axioms expected_collisions_on
#print axioms expected_collisions_le
#print axioms expected_collisions
#print axioms matching_decodes_action_on
#print axioms matching_decodes_action
#print axioms no_mismatch_local
#print axioms no_mismatch_of_failingRoots
#print axioms no_mismatch_at_size
#print axioms no_mismatch
#print axioms exists_fixed_matching_le
#print axioms no_mismatch_independent_of_failingRoots

/-- info: 'IC.Registry.no_mismatch_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_mismatch_independent

/-- info: 'IC.Registry.halting_registry_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halting_registry_reduction

end IC.Registry
