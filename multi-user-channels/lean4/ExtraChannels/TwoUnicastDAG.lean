module

public import NetworkCoding.IndexToDAG
public import ExtraChannels.TwoUnicastPadding

/-!
# Two unicast sessions with a growing cut

The two independent messages are striped over `v` tracks each. The central
encoder has `k` unit outputs. A mixer for `i` sees only those outputs, the
side tracks of `i`, and the second source's track `i`. Its single output is
split before the two final relays. Every splitter may recode arbitrarily.

`TwoUnicast.routeWithError` preserves the joint error of any index code.
In reverse, `TwoUnicast.extract` gives an index code whose success at the
full cut is at least the square of network success.
This gives exact finite zero-error equivalence and the sharp asymptotic
quarter-gap, attained by `TwoUnicast.Sharp.tight`. Above the converse bound
by `δ`, joint success is at most `2^(-2δn)` at edge width `n`.
`TwoUnicast.Padded.five_capacity` and `TwoUnicast.Padded.ordered_capacity`
give the exact common rate for two acyclic paddings of an arbitrary instance.
The same rates hold on `TwoUnicast.DepthFive.network`, where the first
source supplies the panel directly and need not encode it through the tracks.
`TwoUnicast.threshold_compiler` prints the rational unit-edge table and its
growing target from a rank table. `TwoUnicast.threshold_verifier` reads that
table back and tests an integer witness at a specified precision. Saturation
requires a witness at every precision, not perfection at one finite width.
-/

@[expose] public section

namespace NetworkCoding

open IndexCoding

variable {v k t n b : ℕ} {I : IndexInstance v}

namespace TwoUnicast

inductive Node (v k : ℕ) where
  | src (s : Fin 2)
  | split (s : Fin 2) (i : Fin v)
  | encoder
  | lane (l : Fin k)
  | mix (i : Fin v)
  | fan (i : Fin v)
  | last (s : Fin 2) (i : Fin v)
  | sink (s : Fin 2)
  deriving DecidableEq, Fintype

def level : Node v k → ℕ
  | .src _ => 0
  | .split _ _ => 1
  | .encoder => 2
  | .lane _ => 3
  | .mix _ => 4
  | .fan _ => 5
  | .last _ _ => 6
  | .sink _ => 7

inductive Link (I : IndexInstance v) (k : ℕ) : Node v k → Node v k → Prop
  | start (s i) : Link I k (.src s) (.split s i)
  | collect (i) : Link I k (.split 0 i) .encoder
  | send (l) : Link I k .encoder (.lane l)
  | copy (l i) : Link I k (.lane l) (.mix i)
  | side (i j) (h : j ∈ I.side i) : Link I k (.split 0 j) (.mix i)
  | key (i) : Link I k (.split 1 i) (.mix i)
  | write (i) : Link I k (.mix i) (.fan i)
  | read (s i) : Link I k (.fan i) (.last s i)
  | bypassX (i) : Link I k (.split 0 i) (.last 1 i)
  | bypassY (i) : Link I k (.split 1 i) (.last 0 i)
  | finish (s i) : Link I k (.last s i) (.sink s)

end TwoUnicast

/-- Sessions 0 and 1 are A and B. The `v` tracks are not additional sessions. -/
def twoUnicastOfIndex (I : IndexInstance v) (k : ℕ) : DAGNetwork 2 where
  V := TwoUnicast.Node v k
  src := TwoUnicast.Node.src
  sink := TwoUnicast.Node.sink
  src_injective := fun _ _ h => TwoUnicast.Node.src.inj h
  sink_injective := fun _ _ h => TwoUnicast.Node.sink.inj h
  src_ne_sink := by intros _ _ h; cases h
  Edge := TwoUnicast.Link I k
  level := TwoUnicast.level
  acyclic := by intros _ _ h; cases h <;> simp [TwoUnicast.level]
  no_in_src := by intros _ _ h; cases h
  no_out_sink := by intros _ _ h; cases h

namespace TwoUnicast

open IndexDAG (pad pad_injective stripes)

/-- Common rate of the two sessions, with joint vanishing or zero error. -/
noncomputable def C₂ (z : Bool) (G : DAGNetwork 2) : ℝ :=
  sSup {R : ℝ | NetAchievableWithError G z R}

open scoped Classical in
theorem source_cut (I : IndexInstance v) (k : ℕ) (s : Fin 2) :
    Fintype.card {a // (twoUnicastOfIndex I k).Edge ((twoUnicastOfIndex I k).src s) a} = v := by
  classical
  let f (i : Fin v) : {a // Link I k (.src s) a} := ⟨.split s i, .start s i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact (Node.split.inj (congrArg Subtype.val h)).2
    · rintro ⟨a, ha⟩
      cases ha with
      | start _ i => exact ⟨i, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf).symm).trans (Fintype.card_fin _)

section Routing

variable (D : IndexCode I t b) (ht : t ≤ n) (hb : b ≤ k * n)

def estimate (a : NetMsgs 2 (v * t)) (i : Fin v) : Bits t :=
  let x := stripes v t (a 0)
  D.dec i (D.enc x) (fun j => x j.val)

def masked (a : NetMsgs 2 (v * t)) (i : Fin v) : Bits t :=
  estimate D a i + stripes v t (a 1) i

def recovered (s : Fin 2) (a : NetMsgs 2 (v * t)) : Tuples v t :=
  fun i => if s = 0 then estimate D a i else masked D a i - stripes v t (a 0) i

def packet : Node v k → Node v k → NetMsgs 2 (v * t) → Bits n
  | .src s, .split _ i, a | .split s i, _, a =>
      pad ht (stripes v t (a s) i)
  | .encoder, .lane l, a | .lane l, _, a =>
      stripes k n (pad hb (D.enc (stripes v t (a 0)))) l
  | .mix i, _, a | .fan i, _, a => pad ht (masked D a i)
  | .last s i, _, a => pad ht (recovered D s a i)
  | _, _, _ => 0

/-- The mixer sends the decoder's estimate plus the B track. The last
relays subtract the actual bypass words, even when the estimate is wrong. -/
def routeWithError : MultiUnicastCode (twoUnicastOfIndex I k) (v * t) n where
  edge := packet D ht hb
  out s a := (stripes v t).symm (recovered D s a)
  edge_local := by
    intro u w hu a c hs he
    cases hu with
    | start s i => exact congrArg (fun z => pad ht (stripes v t z i)) (hs s rfl)
    | collect i => exact he (.src 0) (.start 0 i)
    | send l =>
      have ha : stripes v t (a 0) = stripes v t (c 0) :=
        funext fun i => pad_injective ht (he (.split 0 i) (.collect i))
      exact congrArg (fun x => stripes k n (pad hb (D.enc x)) l) ha
    | copy l i => exact he .encoder (.send l)
    | side i j _ => exact he (.src 0) (.start 0 j)
    | key i => exact he (.src 1) (.start 1 i)
    | write i =>
      have hx : estimate D a i = estimate D c i := by
        apply congrArg₂ (D.dec i)
        · apply pad_injective hb
          apply (stripes k n).injective
          exact funext fun l => he (.lane l) (.copy l i)
        · exact funext fun j => pad_injective ht (he (.split 0 j.val) (.side i j.val j.property))
      exact congrArg (pad ht) (congrArg₂ (· + ·) hx (pad_injective ht (he _ (.key i))))
    | read s i => exact he (.mix i) (.write i)
    | bypassX i => exact he (.src 0) (.start 0 i)
    | bypassY i => exact he (.src 1) (.start 1 i)
    | finish s i =>
      have hw : masked D a i = masked D c i := pad_injective ht (he _ (.read s i))
      apply congrArg (pad ht)
      fin_cases s
      · have hy : stripes v t (a 1) i = stripes v t (c 1) i :=
          pad_injective ht (he _ (.bypassY i))
        unfold masked at hw
        rw [hy] at hw
        exact add_right_cancel hw
      · exact congrArg₂ (· - ·) hw (pad_injective ht (he _ (.bypassX i)))
  out_local := by
    intro s a c he
    apply congrArg (stripes v t).symm
    exact funext fun i => pad_injective ht (he (.last s i) (.finish s i))

theorem routeWithError_success (a : NetMsgs 2 (v * t)) :
    (routeWithError D ht hb).Success a ↔ D.Success (stripes v t (a 0)) := by
  have out (s : Fin 2) : (routeWithError D ht hb).out s a = a s ↔
      recovered D s a = stripes v t (a s) := (stripes v t).symm_apply_eq
  constructor
  · exact fun h i => congrFun ((out 0).mp (h 0)) i
  · intro h s
    apply (out s).mpr
    funext i
    have hi : estimate D a i = stripes v t (a 0) i := h i
    fin_cases s
    · exact hi
    · exact (congrArg (fun x => x + stripes v t (a 1) i - stripes v t (a 0) i) hi).trans
        (add_sub_cancel_left _ _)

/-- Every successful A tuple works with every B message, and no other
pair succeeds. Thus the finite joint error is preserved without a union bound. -/
theorem routeWithError_avgError : (routeWithError D ht hb).avgError = D.avgError := by
  have hc : (routeWithError D ht hb).successSet.card =
      (D.successSet ×ˢ (Finset.univ : Finset (Bits (v * t)))).card := by
    apply Finset.card_equiv ((finTwoArrowEquiv (Bits (v * t))).trans
      ((stripes v t).prodCongr (Equiv.refl _)))
    intro a
    simp only [MultiUnicastCode.mem_successSet, routeWithError_success, Finset.mem_product,
      IndexCode.mem_successSet, Finset.mem_univ, and_true]
    rfl
  rw [MultiUnicastCode.avgError, IndexCode.avgError, hc, Finset.card_product,
    Finset.card_univ, card_bits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_two, pow_add,
    mul_div_mul_right _ _ (by positivity), mul_comm v t]

/-- Exact specialization with identity sink responses. -/
def route (hd : ∀ x, D.Success x) : MultiUnicastCode (twoUnicastOfIndex I k) (v * t) n where
  edge := packet D ht hb
  out s a := a s
  edge_local := (routeWithError D ht hb).edge_local
  out_local := by
    intro s a c he
    have h (x) := (routeWithError_success D ht hb x).mpr (hd _) s
    exact (h a).symm.trans (((routeWithError D ht hb).out_local s a c he).trans (h c))

theorem route_zeroError (hd : ∀ x, D.Success x) : (route D ht hb hd).ZeroError :=
  fun _ _ => rfl

end Routing

/-- Route the index block directly on the two sessions. One extra use per
excess broadcast bit suffices, even when no finite block attains `k`. -/
theorem achievable (I : IndexInstance v) (k : ℕ) (z : Bool) (h : BroadcastRate I ≤ k) :
    NetAchievableWithError (twoUnicastOfIndex I k) z v := by
  rcases eq_zero_or_pos v with rfl | hv
  · simpa using zero_netAchievable (twoUnicastOfIndex I k) z
  have hk : 1 ≤ k := by exact_mod_cast (broadcastRate_ge_one I hv).trans h
  have hB := (broadcastAchievable_iff I z k).mpr ((broadcastRate_eq_sub_storageRate I).symm.le.trans h)
  refine ⟨Nat.cast_nonneg _, fun ε hε N => ?_⟩
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  obtain ⟨t, b, ht, hN, hr, D, he⟩ := hB _ (lt_min (div_pos hε hv') hε) N
  let d := b - k * t
  have htn := Nat.le_add_right t d
  have hb : b ≤ k * (t + d) := by
    rw [Nat.mul_add]
    exact Nat.sub_le_iff_le_add'.mp (Nat.le_mul_of_pos_left d hk)
  refine ⟨v * t, t + d, routeWithError D htn hb, ht.trans_le htn, hN.trans htn, ?_, ?_⟩
  · have hd : (d : ℝ) ≤ ε / v * t := by
      unfold d
      by_cases hbt : k * t ≤ b
      · rw [Nat.cast_sub hbt, Nat.cast_mul]
        have := (div_le_iff₀ (Nat.cast_pos.mpr ht)).mp
          (hr.trans (add_le_add le_rfl (min_le_left _ _)))
        linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hbt), Nat.cast_zero]
        positivity
    have hpad := mul_le_mul_of_nonneg_left hd hv'.le
    rw [← mul_assoc, mul_div_cancel₀ _ hv'.ne'] at hpad
    rw [le_div_iff₀ (by positivity), Nat.cast_mul, Nat.cast_add]
    linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) d)]
  · cases z
    · exact (routeWithError_avgError D htn hb).trans_le
        ((show D.avgError ≤ min (ε / v) ε from he).trans (min_le_right _ _))
    · exact fun a => (routeWithError_success D htn hb a).mpr (he _)

theorem toy_achievable (z : Bool) :
    NetAchievableWithError (twoUnicastOfIndex trivialIndex 1) z 1 := by
  simpa using achievable trivialIndex 1 z (by simp [broadcastRate_trivialIndex])

/-- Common converse interface for both graphs. We impose no factorization
on the panel words. This is important when A feeds the lanes directly. -/
structure Panel (I : IndexInstance v) (k t n : ℕ) where
  edge : Node v k → Node v k → NetMsgs 2 t → Bits n
  successSet : Finset (NetMsgs 2 t)
  edge_local : ∀ a b, Link I k a b → a ≠ .encoder → ∀ x y : NetMsgs 2 t,
    (∀ i, Node.src i = a → x i = y i) →
    (∀ u, Link I k u a → edge u a x = edge u a y) → edge a b x = edge a b y
  terminal : ∀ s, ∀ a ∈ successSet, ∀ c ∈ successSet,
    (∀ i, edge (.last s i) (.sink s) a = edge (.last s i) (.sink s) c) → a s = c s

namespace Panel

def ofCode (C : MultiUnicastCode (twoUnicastOfIndex I k) t n) : Panel I k t n where
  edge := C.edge
  successSet := C.successSet
  edge_local a b h _ := C.edge_local a b h
  terminal s a ha c hc h := by
    rw [← C.mem_successSet.mp ha s, ← C.mem_successSet.mp hc s]
    apply C.out_local
    intro u hu
    cases hu with
    | finish _ i => exact h i

variable (C : Panel I k t n)

def first (s : Fin 2) (a : NetMsgs 2 t) : Tuples v n :=
  fun i => C.edge (.src s) (.split s i) a

def cut (a : NetMsgs 2 t) : Tuples k n := fun l => C.edge .encoder (.lane l) a

def middle (a : NetMsgs 2 t) : Tuples v n := fun i => C.edge (.mix i) (.fan i) a

def finalWords (s : Fin 2) (a : NetMsgs 2 t) : Tuples v n :=
  fun i => C.edge (.last s i) (.sink s) a

variable {a c : NetMsgs 2 t}

private theorem split_eq {s : Fin 2} {i : Fin v} {u : Node v k}
    (hu : Link I k (.split s i) u) (h : first C s a i = first C s c i) :
    C.edge (.split s i) u a = C.edge (.split s i) u c := by
  apply C.edge_local _ _ hu (by simp) a c
  · intro j hj; cases hj
  · intro d hd; cases hd; exact h

private theorem middle_eq (i : Fin v) (hu : cut C a = cut C c)
    (hy : first C 1 a = first C 1 c)
    (hs : ∀ j ∈ I.side i, first C 0 a j = first C 0 c j) :
    middle C a i = middle C c i := by
  apply C.edge_local _ _ (.write i) (by simp) a c
  · intro j hj; cases hj
  · intro d hd
    cases hd with
    | side _ j hj => exact split_eq C (.side i j hj) (hs j hj)
    | key _ => exact split_eq C (.key i) (congrFun hy i)
    | copy l _ =>
      apply C.edge_local _ _ (.copy l i) (by simp) a c
      · intro j hj; cases hj
      · intro u h; cases h; exact congrFun hu l

private theorem read_eq (s : Fin 2) (i : Fin v) (hw : middle C a i = middle C c i) :
    C.edge (.fan i) (.last s i) a = C.edge (.fan i) (.last s i) c := by
  apply C.edge_local _ _ (.read s i) (by simp) a c
  · intro j hj; cases hj
  · intro u h; cases h; exact hw

private theorem q_eq (i : Fin v) (hw : middle C a i = middle C c i)
    (hx : first C 0 a i = first C 0 c i) : finalWords C 1 a i = finalWords C 1 c i := by
  apply C.edge_local _ _ (.finish 1 i) (by simp) a c
  · intro j hj; cases hj
  · intro u h
    cases h with
    | read => exact read_eq C 1 i hw
    | bypassX => exact split_eq C (.bypassX i) hx

private theorem sink_eq (s : Fin 2) (ha : a ∈ C.successSet) (hc : c ∈ C.successSet)
    (h : finalWords C s a = finalWords C s c) : a s = c s :=
  C.terminal s a ha c hc (congrFun h)

private theorem y_eq (ha : a ∈ C.successSet) (hc : c ∈ C.successSet)
    (hq : finalWords C 1 a = finalWords C 1 c) : first C 1 a = first C 1 c := by
  funext i
  apply C.edge_local _ _ (.start 1 i) (by simp) a c
  · intro j hj
    rw [Node.src.inj hj]
    exact sink_eq C 1 ha hc hq
  · intro u h; cases h

private theorem wq_inj (ha : a ∈ C.successSet) (hc : c ∈ C.successSet)
    (hw : middle C a = middle C c) (hq : finalWords C 1 a = finalWords C 1 c) : a = c := by
  have hy := y_eq C ha hc hq
  funext s
  fin_cases s
  · apply sink_eq C 0 ha hc
    funext i
    apply C.edge_local _ _ (.finish 0 i) (by simp) a c
    · intro j hj; cases hj
    · intro u h
      cases h with
      | read => exact read_eq C 0 i (congrFun hw i)
      | bypassY => exact split_eq C (.bypassY i) (congrFun hy i)
  · exact sink_eq C 1 ha hc hq

private theorem uxq_inj (ha : a ∈ C.successSet) (hc : c ∈ C.successSet) (hu : cut C a = cut C c)
    (hx : first C 0 a = first C 0 c) (hq : finalWords C 1 a = finalWords C 1 c) : a = c :=
  wq_inj C ha hc (funext fun i => middle_eq C i hu (y_eq C ha hc hq)
    fun j _ => congrFun hx j) hq

theorem cut_count : C.successSet.card ≤ 2 ^ (n * v) * 2 ^ (n * v) := by
  have h := Finset.card_le_card_of_injOn (s := C.successSet)
    (t := Finset.univ) (fun a => (middle C a, finalWords C 1 a))
    (fun _ _ => Finset.mem_univ _) (fun _ ha _ hc h =>
      wq_inj C ha hc (congrArg Prod.fst h) (congrArg Prod.snd h))
  simpa [pow_mul] using h

end Panel

section Locality

variable (C : MultiUnicastCode (twoUnicastOfIndex I k) t n)

def first := (Panel.ofCode C).first
def cut := (Panel.ofCode C).cut
def middle := (Panel.ofCode C).middle
def finalWords := (Panel.ofCode C).finalWords

private theorem cut_eq {a c : NetMsgs 2 t} (hx : first C 0 a = first C 0 c) :
    cut C a = cut C c := by
  funext l
  apply C.edge_local _ _ (.send l) a c
  · intro j hj; cases hj
  · intro d hd
    cases hd with
    | collect i => exact Panel.split_eq (.ofCode C) (.collect i) (congrFun hx i)

theorem cut_count : C.successSet.card ≤ 2 ^ (n * v) * 2 ^ (n * v) :=
  (Panel.ofCode C).cut_count

private theorem half_success (he : C.avgError ≤ 1 / 2) :
    (2 : ℝ) ^ (t * 2) ≤ 2 * C.successSet.card := by
  have h : 1 / 2 ≤ (C.successSet.card : ℝ) / 2 ^ (t * 2) := by
    unfold MultiUnicastCode.avgError at he
    linarith
  rw [le_div_iff₀ (by positivity)] at h
  linarith

theorem message_bound (he : C.avgError ≤ 1 / 2) : t ≤ n * v := by
  have h : 2 ^ (t * 2) ≤ 2 * C.successSet.card := by exact_mod_cast half_success C he
  have h' := h.trans (Nat.mul_le_mul_left _ (cut_count C))
  rw [← pow_add, ← pow_succ'] at h'
  have := (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℕ))).mp h'
  omega

end Locality

theorem le_cut (I : IndexInstance v) (k : ℕ) :
    SymmetricNetCapacity (twoUnicastOfIndex I k) ≤ v := by
  refine csSup_le ⟨0, zero_netAchievable _ _⟩ fun R hR => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, n, C, hn, _, hr, he⟩ := hR.2 _ (lt_min hε (by norm_num : (0 : ℝ) < 1/2)) 0
  have h : (t : ℝ) / n ≤ v := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast message_bound C (le_trans he (min_le_right _ _))
  linarith [min_le_left ε (1/2)]

theorem capacities (I : IndexInstance v) (k : ℕ) (h : BroadcastRate I ≤ k) :
    SymmetricNetCapacity (twoUnicastOfIndex I k) = v ∧
    ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex I k) = v := by
  have lo : (v : ℝ) ≤ ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex I k) :=
    le_csSup (netAchievable_bddAbove _ (by decide) true) (achievable I k true h)
  have hz := zeroErrorSymmetricNetCapacity_le (twoUnicastOfIndex I k) (by decide)
  exact ⟨le_antisymm (le_cut I k) (lo.trans hz), le_antisymm (hz.trans (le_cut I k)) lo⟩

/-! ## Two complementary counts on successful pairs

Write `(X,Y)` for the first words, `U` for the central cut, `W` for the
mixer outputs and `Q` for the last words at B. For each pair, `D` is the
number of possible first words obtained by independently choosing a
preimage of `Q_i` at `W_i`. Only realized local views are needed.
-/

section Counting

open Finset

namespace Panel

variable (C : Panel I k t n)

private def view (a : NetMsgs 2 t) (i : Fin v) := (middle C a i, finalWords C 1 a i)

private def preimages (i : Fin v) (p : Bits n × Bits n) : Finset (Bits n) :=
  (univ.filter fun a => view C a i = p).image fun a => first C 0 a i

private theorem mem_preimages (a : NetMsgs 2 t) (i : Fin v) :
    first C 0 a i ∈ preimages C i (view C a i) :=
  mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

private def choices (a : NetMsgs 2 t) : Finset (Tuples v n) :=
  Fintype.piFinset fun i => preimages C i (view C a i)

private theorem choices_pos (a : NetMsgs 2 t) : 0 < (choices C a).card :=
  card_pos.mpr ⟨first C 0 a, Fintype.mem_piFinset.mpr (mem_preimages C a)⟩

private theorem common_choice {a c : NetMsgs 2 t} {x : Tuples v n}
    (hw : middle C a = middle C c) (ha : x ∈ choices C a) (hc : x ∈ choices C c) :
    finalWords C 1 a = finalWords C 1 c := by
  funext i
  obtain ⟨d, hd, hdx⟩ := mem_image.mp (Fintype.mem_piFinset.mp ha i)
  obtain ⟨e, he, hex⟩ := mem_image.mp (Fintype.mem_piFinset.mp hc i)
  obtain ⟨hwd, hqd⟩ := Prod.mk.inj (mem_filter.mp hd).2
  obtain ⟨hwe, hqe⟩ := Prod.mk.inj (mem_filter.mp he).2
  exact hqd.symm.trans ((q_eq C i (hwd.trans ((congrFun hw i).trans hwe.symm))
    (hdx.trans hex.symm)).trans hqe)

/-- A successful pair and any of its choices inject into `(W, choice)`.
The latter fixes `Q`, and `(W,Q)` identifies the pair. -/
private theorem sum_choices_le :
    ∑ a ∈ C.successSet, (choices C a).card ≤ 2 ^ (n * v) * 2 ^ (n * v) := by
  let key : (Σ _ : NetMsgs 2 t, Tuples v n) → Tuples v n × Tuples v n :=
    fun p => (middle C p.1, p.2)
  have hinj : Set.InjOn key (C.successSet.sigma (choices C)) := by
    rintro ⟨a, x⟩ ha ⟨c, y⟩ hc h
    obtain ⟨ha, hx⟩ := mem_sigma.mp ha
    obtain ⟨hc, hy⟩ := mem_sigma.mp hc
    have hw : middle C a = middle C c := congrArg Prod.fst h
    have hxy : x = y := congrArg Prod.snd h
    subst y
    have hac : a = c := wq_inj C ha hc hw (common_choice C hw hx hy)
    subst c
    rfl
  simpa [pow_mul] using card_le_card_of_injOn key (fun _ _ => mem_univ _) hinj

private abbrev Table (v n : ℕ) := Fin v → Bits n × Bits n → Bits n

private def row (i : Fin v) (p : Bits n × Bits n) :=
  if (preimages C i p).Nonempty then preimages C i p else {0}

private def tables : Finset (Table v n) :=
  Fintype.piFinset fun i => Fintype.piFinset (row C i)

private theorem tables_pos : 0 < (tables C).card := by
  refine card_pos.mpr (Fintype.piFinset_nonempty.mpr fun i =>
    Fintype.piFinset_nonempty.mpr fun p => ?_)
  unfold row
  split
  · assumption
  · exact singleton_nonempty _

private abbrev Kept (f : Table v n) (a : NetMsgs 2 t) :=
  ∀ i, f i (view C a i) = first C 0 a i

/-- For each fixed message pair, exactly a fraction `1/D` of tables
recovers the first words. Count the free entries in each row separately. -/
private theorem kept_count (a : NetMsgs 2 t) :
    ((tables C).filter fun f => Kept C f a).card * (choices C a).card = (tables C).card := by
  let R (i : Fin v) := Fintype.piFinset (row C i)
  have he : ((tables C).filter fun f => Kept C f a) =
      Fintype.piFinset fun i => (R i).filter fun g => g (view C a i) = first C 0 a i := by
    ext f
    simp only [tables, Kept, R, mem_filter, Fintype.mem_piFinset, forall_and]
  rw [he, choices, tables, Fintype.card_piFinset, Fintype.card_piFinset,
    Fintype.card_piFinset, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hr : row C i (view C a i) = preimages C i (view C a i) :=
    ite_eq_left ⟨_, mem_preimages C a i⟩
  have hm : first C 0 a i ∈ row C i (view C a i) := hr.symm ▸ mem_preimages C a i
  dsimp only [R]
  rw [Fintype.card_filter_piFinset_eq_of_mem _ _ hm, ← hr, Fintype.card_piFinset]
  exact prod_erase_mul _ _ (mem_univ _)

/-- At fixed `Q`, each `U` fiber gives storage. In the original graph
these fibers can also be assembled into one broadcast cover. -/
private def FiberBound (B : ℕ) : Prop :=
  ∀ T ⊆ C.successSet, ∀ q : Tuples v n, (∀ a ∈ T, finalWords C 1 a = q) →
    (∀ u, StorageSet I ((T.filter fun a => cut C a = u).image (first C 0))) → T.card ≤ B

private theorem kept_le (f : Table v n) {B : ℕ} (hB : FiberBound C B) :
    (C.successSet.filter (Kept C f)).card ≤ 2 ^ (n * v) * B := by
  let S := C.successSet.filter (Kept C f)
  let F := finalWords C 1
  have bound (q : Tuples v n) : (S.filter fun a => F a = q).card ≤ B := by
    let T := S.filter fun a => F a = q
    have info {a} (ha : a ∈ T) :
        (a ∈ C.successSet ∧ Kept C f a) ∧ F a = q :=
      ⟨mem_filter.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    refine hB T (fun _ ha => (info ha).1.1) q (fun _ ha => (info ha).2) ?_
    intro u x hx y hy i hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    obtain ⟨hc, huc⟩ := mem_filter.mp hc
    obtain ⟨⟨ha, hfa⟩, hqa⟩ := info ha
    obtain ⟨⟨hc, hfc⟩, hqc⟩ := info hc
    have hq := hqa.trans hqc.symm
    have hw := middle_eq C i (hua.trans huc.symm) (y_eq C ha hc hq) hs
    exact (hfa i).symm.trans ((congrArg (f i) (Prod.ext hw (congrFun hq i))).trans (hfc i))
  calc
    S.card = ∑ q : Tuples v n, (S.filter fun a => F a = q).card :=
      card_eq_sum_card_fiberwise (f := F) (fun _ _ => mem_univ _)
    _ ≤ ∑ _q : Tuples v n, B := sum_le_sum fun q _ => bound q
    _ = _ := by simp [pow_mul]

private theorem sum_inverse_le {B : ℕ} (hB : FiberBound C B) :
    ∑ a ∈ C.successSet, ((choices C a).card : ℝ)⁻¹ ≤ (2 : ℝ) ^ (n * v) * B := by
  have hc : ∑ a ∈ C.successSet, ((tables C).filter fun f => Kept C f a).card ≤
      2 ^ (n * v) * B * (tables C).card := by
    calc
      _ = ∑ f ∈ tables C, (C.successSet.filter (Kept C f)).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _f ∈ tables C, 2 ^ (n * v) * B := sum_le_sum fun f _ => kept_le C f hB
      _ = _ := by simp [mul_comm]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (tables_pos C) : (0 : ℝ) < (tables C).card)
  rw [sum_mul]
  calc
    _ = ∑ a ∈ C.successSet, (((tables C).filter fun f => Kept C f a).card : ℝ) := by
      refine sum_congr rfl fun a _ => ?_
      rw [inv_mul_eq_div, div_eq_iff (Nat.cast_pos.mpr (choices_pos C a)).ne']
      exact_mod_cast (kept_count C a).symm
    _ ≤ _ := by exact_mod_cast hc

private theorem squared {B : ℕ} (hB : FiberBound C B) :
    (C.successSet.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n * (3 * v)) * B := by
  let D (a : NetMsgs 2 t) := ((choices C a).card : ℝ)
  have hp (a) : 0 < D a := Nat.cast_pos.mpr (choices_pos C a)
  have hd : ∑ a ∈ C.successSet, D a ≤ (2 : ℝ) ^ (n * v) * 2 ^ (n * v) := by
    unfold D
    exact_mod_cast sum_choices_le C
  calc
    _ = (∑ _a ∈ C.successSet, (1 : ℝ)) ^ 2 := by simp
    _ ≤ (∑ a ∈ C.successSet, D a) * ∑ a ∈ C.successSet, (D a)⁻¹ :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => (hp a).le)
        (fun a _ => inv_nonneg.mpr (hp a).le) (fun a _ => by rw [one_pow, mul_inv_cancel₀ (hp a).ne'])
    _ ≤ ((2 : ℝ) ^ (n * v) * 2 ^ (n * v)) * (2 ^ (n * v) * B) :=
      mul_le_mul hd (sum_inverse_le C hB) (sum_nonneg fun a _ => inv_nonneg.mpr (hp a).le)
        (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, ← pow_add]; ring_nf

/-- For a direct panel `X` need only be injective within each `(U,Q)`
class, not across the `U` fibers at fixed `Q`. -/
theorem success_sq :
    (C.successSet.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n * (3 * v + k)) * storageMax I n := by
  have hB : FiberBound C (2 ^ (n * k) * storageMax I n) := by
    intro T hT q hq hstore
    have bound (u : Tuples k n) : (T.filter fun a => cut C a = u).card ≤ storageMax I n := by
      have inj : Set.InjOn (first C 0) (T.filter fun a => cut C a = u) := by
        intro a ha c hc hx
        obtain ⟨ha, hua⟩ := mem_filter.mp ha
        obtain ⟨hc, huc⟩ := mem_filter.mp hc
        exact uxq_inj C (hT ha) (hT hc) (hua.trans huc.symm) hx ((hq a ha).trans (hq c hc).symm)
      rw [← card_image_of_injOn inj]
      exact (hstore u).card_le
    calc
      T.card = ∑ u : Tuples k n, (T.filter fun a => cut C a = u).card :=
        card_eq_sum_card_fiberwise (f := cut C) (fun _ _ => mem_univ _)
      _ ≤ ∑ _u : Tuples k n, storageMax I n := sum_le_sum fun u _ => bound u
      _ = _ := by simp [pow_mul]
  rw [mul_add, pow_add, mul_assoc]
  exact_mod_cast squared C hB

/-- The counting argument uses only the total number `m` of input bits.
It also applies when the sources use different subsets of the message cube. -/
theorem sum_gap_of_success (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    {m : ℕ} (hs : q * (2 : ℝ) ^ m ≤ C.successSet.card) :
    max 0 (BroadcastRate I - k) ≤
      2 * (2 * (v : ℝ) - (m : ℝ) / n) - 2 * Real.logb 2 q / n := by
  have hu : q * (2 : ℝ) ^ m ≤ 2 ^ (n * v + n * v) := by
    rw [pow_add]
    exact hs.trans (by exact_mod_cast cut_count C)
  have hc := (pow_le_pow_left₀ (by positivity) hs 2).trans (success_sq C)
  have hcut := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hu
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hc
  rw [Real.logb_mul hq.ne' (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hcut
  rw [Real.logb_pow, Real.logb_mul hq.ne' (by positivity),
    Real.logb_mul (by positivity) (Nat.cast_pos.mpr (storageMax_pos I n)).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hcut hlog
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ := (div_le_iff₀ hn').mp (storageRate_le I hn)
  rw [broadcastRate_eq_sub_storageRate, max_le_iff]
  constructor <;> field_simp <;> linarith

theorem block_gap_of_success (hn : 0 < n) {q : ℝ} (hq : 0 < q)
    (hs : q * (2 : ℝ) ^ (t * 2) ≤ C.successSet.card) :
    max 0 (BroadcastRate I - k) ≤
      4 * ((v : ℝ) - (t : ℝ) / n) - 2 * Real.logb 2 q / n := by
  convert C.sum_gap_of_success hn hq hs using 1
  push_cast
  ring

end Panel

variable (C : MultiUnicastCode (twoUnicastOfIndex I k) t n)

/-- Only here do we need `U = U(X)`: at fixed `Q` a *single* storage
cover with `k * n` bits covers all the distinct `X`'s. -/
theorem extract :
    ∃ D : IndexCode I n (k * n),
      (C.successSet.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n * (3 * v)) * D.successSet.card := by
  obtain ⟨⟨E, hE⟩, hmax⟩ := optimalSuccess_spec I n (k * n)
  have hB (F : IndexCode I n (k * n)) : F.successSet.card ≤ E.successSet.card := by
    have h : 1 - F.avgError ≤ 1 - E.avgError := (hmax ⟨F, rfl⟩).trans_eq hE.symm
    rw [IndexCode.avgError, IndexCode.avgError, sub_sub_cancel, sub_sub_cancel,
      div_le_div_iff_of_pos_right (by positivity)] at h
    exact_mod_cast h
  refine ⟨E, (Panel.ofCode C).squared ?_⟩
  intro T hT q hq hstore
  have inj : Set.InjOn (first C 0) T := by
    intro a ha c hc hx
    exact (Panel.ofCode C).uxq_inj (hT ha) (hT hc) (cut_eq C hx) hx ((hq a ha).trans (hq c hc).symm)
  let cover (u : Bits (k * n)) :=
    (T.filter fun a => cut C a = stripes k n u).image (first C 0)
  have hcover : T.image (first C 0) ⊆ univ.biUnion cover := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu⟩ := (stripes k n).surjective (cut C a)
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hu.symm⟩, rfl⟩⟩
  obtain ⟨D, hD⟩ := (exists_code_iff_storage_cover I _ _).mpr
    ⟨cover, fun u => hstore (stripes k n u), hcover⟩
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card hD).trans (hB D))

/-- The sharp finite-block count, before taking error or rate limits. -/
theorem success_sq :
    (C.successSet.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n * (3 * v + k)) * storageMax I n :=
  (Panel.ofCode C).success_sq

/-- The two counts retain the exact logarithmic penalty for any positive
joint success probability. The source cut gives the zero branch of `max`. -/
theorem block_gap_of_success (hn : 0 < n) {q : ℝ} (hq : 0 < q) (he : q ≤ 1 - C.avgError) :
    max 0 (BroadcastRate I - k) ≤
      4 * ((v : ℝ) - (t : ℝ) / n) - 2 * Real.logb 2 q / n := by
  apply (Panel.ofCode C).block_gap_of_success hn hq
  rwa [MultiUnicastCode.avgError, sub_sub_cancel, le_div_iff₀ (by positivity)] at he

/-- Exceeding the quarter-gap upper bound by `δ` costs `2δn` bits of success. -/
theorem success_le_of_gap (hn : 0 < n) {δ : ℝ}
    (hgap : (v : ℝ) - max 0 (BroadcastRate I - k) / 4 + δ ≤ (t : ℝ) / n) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(2 * δ) * n) := by
  rcases le_or_gt (1 - C.avgError) 0 with h | h
  · exact h.trans (by positivity)
  rw [← Real.logb_le_iff_le_rpow (by norm_num) h, ← div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have hb := block_gap_of_success C hn h le_rfl
  rw [mul_div_assoc] at hb
  linarith

/-- Squaring half the input count costs just two bits in the logarithm. -/
theorem block_gap (hn : 0 < n) (he : C.avgError ≤ 1 / 2) :
    BroadcastRate I - k ≤ 4 * ((v : ℝ) - (t : ℝ) / n) + 2 / n := by
  have h := block_gap_of_success C hn (q := 1 / 2) (by norm_num) (by linarith)
  rw [one_div (2 : ℝ), Real.logb_inv, Real.logb_self_eq_one (by norm_num),
    mul_neg, mul_one, neg_div, sub_neg_eq_add] at h
  exact (le_max_right _ _).trans h

end Counting

/-- At exactly `v * n` bits per source, extraction costs at most a square
in joint success probability, with no asymptotic slack. -/
theorem full_cut_extract (C : MultiUnicastCode (twoUnicastOfIndex I k) (v * n) n) :
    ∃ D : IndexCode I n (k * n), (1 - C.avgError) ^ 2 ≤ 1 - D.avgError := by
  obtain ⟨D, hD⟩ := extract C
  refine ⟨D, ?_⟩
  rw [MultiUnicastCode.avgError, IndexCode.avgError, sub_sub_cancel, sub_sub_cancel,
    div_pow, ← pow_mul, show v * n * 2 * 2 = n * (3 * v) + n * v by ring,
    pow_add, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity), mul_comm (D.successSet.card : ℝ)]
  exact hD

/-- At the exact cut, optimal index success is attainable on the network;
no network code can have squared success above that same optimum. -/
theorem full_cut_success (I : IndexInstance v) (k n : ℕ) :
    (∃ C : MultiUnicastCode (twoUnicastOfIndex I k) (v * n) n,
      1 - C.avgError = optimalSuccess I n (k * n)) ∧
    ∀ C : MultiUnicastCode (twoUnicastOfIndex I k) (v * n) n,
      (1 - C.avgError) ^ 2 ≤ optimalSuccess I n (k * n) := by
  obtain ⟨⟨D, hD⟩, hmax⟩ := optimalSuccess_spec I n (k * n)
  refine ⟨⟨routeWithError D le_rfl le_rfl, by rw [routeWithError_avgError]; exact hD⟩, fun C => ?_⟩
  obtain ⟨E, he⟩ := full_cut_extract C
  exact he.trans (hmax (Set.mem_range_self E))

/-- Finite exact recovery at the cut is stronger than equality of the
asymptotic capacities with the cut. -/
theorem zeroError_full_cut_iff (I : IndexInstance v) (k n : ℕ) :
    (∃ C : MultiUnicastCode (twoUnicastOfIndex I k) (v * n) n, C.ZeroError) ↔
      ∃ D : IndexCode I n (k * n), ∀ x, D.Success x := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨D, hD⟩ := full_cut_extract C
    rw [C.avgError_eq_zero_iff.mpr hC] at hD
    exact ⟨D, D.avgError_eq_zero_iff.mp (by linarith [D.avgError_nonneg])⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, route_zeroError D le_rfl le_rfl hD⟩

/-- The same limit argument works without an encoder at the panel. -/
theorem Panel.converse (I : IndexInstance v) (k : ℕ) (G : DAGNetwork 2)
    (realize : ∀ {t n} (C : MultiUnicastCode G t n),
      ∃ D : Panel I k t n, D.successSet = C.successSet) (z : Bool) :
    max 0 (BroadcastRate I - k) / 4 ≤ (v : ℝ) - C₂ z G := by
  apply le_sub_comm.mpr
  refine csSup_le ⟨0, zero_netAchievable G z⟩ fun R hR => ?_
  change NetAchievableWithError G z R at hR
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hδ : 0 < min (ε / 8) (1 / 2) := by positivity
  obtain ⟨t, n, C, hn, hnN, hr, he⟩ := hR.2 _ hδ N
  have hs : (2 : ℝ) / n ≤ ε / 2 := by
    have := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hnN))
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  obtain ⟨D, hD⟩ := realize C
  have herr : C.avgError ≤ 1 / 2 := by
    cases z
    · exact le_trans he (min_le_right _ _)
    · rw [C.avgError_eq_zero_iff.mpr he]; norm_num
  have hq : (1 : ℝ) / 2 ≤ 1 - C.avgError := by linarith
  rw [MultiUnicastCode.avgError, sub_sub_cancel, le_div_iff₀ (by positivity), ← hD] at hq
  have hb := D.block_gap_of_success hn (by norm_num : (0 : ℝ) < 1 / 2) hq
  rw [one_div (2 : ℝ), Real.logb_inv, Real.logb_self_eq_one (by norm_num),
    mul_neg, mul_one, neg_div, sub_neg_eq_add] at hb
  linarith [min_le_left (ε / 8) (1 / 2)]

/-- The positive-part gap is independent of the number of tracks. -/
theorem sharp_converse (I : IndexInstance v) (k : ℕ) :
    max 0 (BroadcastRate I - k) / 4 ≤ (v : ℝ) - SymmetricNetCapacity (twoUnicastOfIndex I k) :=
  Panel.converse I k (twoUnicastOfIndex I k) (fun C => ⟨.ofCode C, rfl⟩) false

theorem zeroError_sharp_converse (I : IndexInstance v) (k : ℕ) :
    max 0 (BroadcastRate I - k) / 4 ≤
      (v : ℝ) - ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex I k) :=
  (sharp_converse I k).trans
    (sub_le_sub_left (zeroErrorSymmetricNetCapacity_le _ (by decide)) _)

theorem threshold (I : IndexInstance v) (k : ℕ) :
    (SymmetricNetCapacity (twoUnicastOfIndex I k) = v ↔ BroadcastRate I ≤ k) ∧
    (ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex I k) = v ↔ BroadcastRate I ≤ k) := by
  have lower := le_max_right (0 : ℝ) (BroadcastRate I - k)
  exact ⟨⟨fun h => by linarith [sharp_converse I k], fun h => (capacities I k h).1⟩,
    ⟨fun h => by linarith [zeroError_sharp_converse I k], fun h => (capacities I k h).2⟩⟩

/-- For either error criterion the target is the growing cut, not a unit rate. -/
theorem capacity_spec (I : IndexInstance v) (k : ℕ) (z : Bool) :
    max 0 (BroadcastRate I - k) / 4 ≤ (v : ℝ) - C₂ z (twoUnicastOfIndex I k) ∧
    (C₂ z (twoUnicastOfIndex I k) = v ↔ BroadcastRate I ≤ k) := by
  cases z
  · exact ⟨sharp_converse I k, (threshold I k).1⟩
  · exact ⟨zeroError_sharp_converse I k, (threshold I k).2⟩

/-- On the circuit family a cut shortfall of at most `ε` forces the rank
profile to be within `2ε` of the entropy cone, independently of its size. -/
theorem circuit_gap {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) (z : Bool) :
    M.entropyDistance / 2 ≤ ((m + incidenceCount M : ℕ) : ℝ) -
      C₂ z (twoUnicastOfIndex (circuitGraph M) (circuitK M)) := by
  have h := (broadcastRate_two_mul_distance_lower_bound M hM).trans (le_max_right 0 _)
  linarith only [h, (capacity_spec (circuitGraph M) (circuitK M) z).1]

theorem circuit_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (SymmetricNetCapacity (twoUnicastOfIndex (circuitGraph M) (circuitK M)) =
      (↑(m + incidenceCount M) : ℝ) ↔ AlmostEntropic M) ∧
    (ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex (circuitGraph M) (circuitK M)) =
      (↑(m + incidenceCount M) : ℝ) ↔ AlmostEntropic M) := by
  have he : BroadcastRate (circuitGraph M) ≤ circuitK M ↔ AlmostEntropic M := by
    rw [← beta_eq_circuitK_iff_almostEntropic M hM]
    exact ⟨fun h => le_antisymm h (circuitK_le_broadcastRate M hM), Eq.le⟩
  obtain ⟨ha, hz⟩ := threshold (circuitGraph M) (circuitK M)
  exact ⟨ha.trans he, hz.trans he⟩

/-- With one receiver, a single central lane suffices; without it even
vanishing error cannot attain the source cut. -/
theorem toy :
    SymmetricNetCapacity (twoUnicastOfIndex trivialIndex 1) = 1 ∧
    ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex trivialIndex 1) = 1 ∧
    SymmetricNetCapacity (twoUnicastOfIndex trivialIndex 0) ≤ 3 / 4 := by
  have h := capacities trivialIndex 1 (by simp [broadcastRate_trivialIndex])
  have h₀ := sharp_converse trivialIndex 0
  norm_num [broadcastRate_trivialIndex] at h h₀
  exact ⟨h.1, h.2, by linarith⟩

/-! ## A nonzero gap attaining the factor `1/4`

The guard is track 0. Tracks 1,2 sacrifice a B bit and tracks 3,4
sacrifice an A bit. A single parity serves the guard and the first pair.
-/

namespace Sharp

def index : IndexInstance 5 where
  side := Finset.Ioi
  no_self := by simp

private theorem beta : BroadcastRate index = 5 := by
  have h (n : ℕ) : storageMax index n = 1 := by
    refine le_antisymm ?_ (storageMax_pos index n)
    obtain ⟨S, hS, hs⟩ := exists_storageMax index n
    rw [← hs]
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    funext i
    induction i using WellFoundedGT.induction with
    | ind i ih => exact hS x hx y hy i fun j hj => ih j (Finset.mem_Ioi.mp hj)
  have hγ : AsymptoticStorageRate index ≤ 0 :=
    asymptoticStorageRate_le index fun n _ => by simp [h n]
  rw [broadcastRate_eq_sub_storageRate, le_antisymm hγ (asymptoticStorageRate_nonneg index)]
  norm_num

private def bit (x : Bits 4) (j : Fin 4) : Bits 1 := fun _ => x j

private def tracks (s : Fin 2) (x : Bits 4) : Tuples 5 1 :=
  if s = 0 then ![bit x 0, bit x 1, bit x 2, bit x 3, bit x 3]
  else ![bit x 0, 0, bit x 1, bit x 2, bit x 3]

private def parity (a : NetMsgs 2 4) := bit (a 0) 0 + bit (a 0) 1
private def U (a : NetMsgs 2 4) := parity a + bit (a 0) 2
private def W (a : NetMsgs 2 4) : Tuples 5 1 :=
  ![bit (a 0) 0 + bit (a 1) 0, parity a, U a + bit (a 1) 1,
    bit (a 0) 3 + bit (a 1) 2, bit (a 1) 3]
private def P (a : NetMsgs 2 4) : Tuples 5 1 :=
  ![bit (a 0) 0, parity a, U a, bit (a 0) 3, 0]
private def Q (a : NetMsgs 2 4) : Tuples 5 1 :=
  ![bit (a 1) 0, parity a, parity a + bit (a 1) 1, bit (a 1) 2, bit (a 1) 3]

private def word : Node 5 1 → Node 5 1 → NetMsgs 2 4 → Bits 1
  | .src s, .split _ i, a | .split s i, _, a => tracks s (a s) i
  | .encoder, .lane _, a | .lane _, _, a => U a
  | .mix i, _, a | .fan i, _, a => W a i
  | .last s i, _, a => if s = 0 then P a i else Q a i
  | _, _, _ => 0

private theorem left {x y u w : Bits 1} (h : x + y = u + w) (hy : y = w) : x = u := by
  rw [hy] at h
  exact add_right_cancel h

private theorem right {x y u w : Bits 1} (h : x + y = u + w) (hx : x = u) : y = w := by
  rw [hx] at h
  exact add_left_cancel h

private theorem mix_local {a c : NetMsgs 2 4} (i : Fin 5) (hu : U a = U c)
    (hy : tracks 1 (a 1) i = tracks 1 (c 1) i)
    (hx : ∀ j, i < j → tracks 0 (a 0) j = tracks 0 (c 0) j) : W a i = W c i := by
  fin_cases i
  · have h01 : parity a = parity c := left hu (hx 2 (by decide))
    have h0 : bit (a 0) 0 = bit (c 0) 0 := left h01 (hx 1 (by decide))
    exact congrArg₂ (· + ·) h0 hy
  · exact left hu (hx 2 (by decide))
  · exact congrArg₂ (· + ·) hu hy
  · exact congrArg₂ (· + ·) (hx 4 (by decide)) hy
  · exact hy

private theorem p_local {a c : NetMsgs 2 4} (i : Fin 5) (hw : W a i = W c i)
    (hy : tracks 1 (a 1) i = tracks 1 (c 1) i) : P a i = P c i := by
  fin_cases i
  · exact left hw hy
  · exact hw
  · exact left hw hy
  · exact left hw hy
  · rfl

private theorem q_local {a c : NetMsgs 2 4} (i : Fin 5) (hw : W a i = W c i)
    (hx : tracks 0 (a 0) i = tracks 0 (c 0) i) : Q a i = Q c i := by
  fin_cases i
  · exact right hw hx
  · exact hw
  · have h (d : NetMsgs 2 4) : W d 2 = Q d 2 + bit (d 0) 2 :=
      add_right_comm (parity d) (bit (d 0) 2) (bit (d 1) 1)
    exact left ((h a).symm.trans (hw.trans (h c))) hx
  · exact right hw hx
  · exact hw

private def code : MultiUnicastCode (twoUnicastOfIndex index 1) 4 1 where
  edge := word
  out s a := a s
  edge_local := by
    intro u w h a c hs he
    cases h with
    | start s i => exact congrArg (fun x => tracks s x i) (hs s rfl)
    | collect i => exact he (.src 0) (.start 0 i)
    | send l =>
      have hx (i : Fin 5) : tracks 0 (a 0) i = tracks 0 (c 0) i := he _ (.collect i)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hx 0) (hx 1)) (hx 2)
    | copy l i => exact he .encoder (.send l)
    | side i j _ => exact he (.src 0) (.start 0 j)
    | key i => exact he (.src 1) (.start 1 i)
    | write i =>
      exact mix_local i (he _ (.copy 0 i)) (he _ (.key i)) fun j hj =>
        he _ (.side i j (Finset.mem_Ioi.mpr hj))
    | read s i => exact he (.mix i) (.write i)
    | bypassX i => exact he (.src 0) (.start 0 i)
    | bypassY i => exact he (.src 1) (.start 1 i)
    | finish s i =>
      fin_cases s
      · exact p_local i (he _ (.read 0 i)) (he _ (.bypassY i))
      · exact q_local i (he _ (.read 1 i)) (he _ (.bypassX i))
  out_local := by
    intro s a c he
    fin_cases s
    · have hp (i : Fin 5) : P a i = P c i := he _ (.finish 0 i)
      funext j
      fin_cases j
      · exact congrFun (hp 0) 0
      · exact congrFun (right (hp 1) (hp 0)) 0
      · exact congrFun (right (hp 2) (hp 1)) 0
      · exact congrFun (hp 3) 0
    · have hq (i : Fin 5) : Q a i = Q c i := he _ (.finish 1 i)
      funext j
      fin_cases j
      · exact congrFun (hq 0) 0
      · exact congrFun (right (hq 2) (hq 1)) 0
      · exact congrFun (hq 3) 0
      · exact congrFun (hq 4) 0

/-- Four bits for each session in one use, despite a four-bit index deficit. -/
theorem tight :
    BroadcastRate index = 5 ∧ SymmetricNetCapacity (twoUnicastOfIndex index 1) = 4 ∧
      ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex index 1) = 4 := by
  have lo : (4 : ℝ) ≤ ZeroErrorSymmetricNetCapacity (twoUnicastOfIndex index 1) := by
    have h := code.achievable_of_zeroError Nat.one_pos (fun _ _ => rfl)
    norm_num at h
    exact le_csSup (netAchievable_bddAbove _ (by decide) true) h
  have hi := sharp_converse index 1
  norm_num [beta] at hi
  have hz := zeroErrorSymmetricNetCapacity_le (twoUnicastOfIndex index 1) (by decide)
  exact ⟨beta, by linarith, by linarith⟩

end Sharp

/-! ## Direct panel (depth five)

Relocate the lane transmissions to A and delete the collection edges.
The old encoder is an isolated vertex. A can always simulate the original
panel, but an arbitrary direct panel need not factor through `X`. -/

namespace DepthFive

def redirect : Node v k → Node v k
  | .encoder => .src 0
  | a => a

private theorem redirect_eq {a : Node v k} (h : a ≠ .encoder) : redirect a = a := by
  cases a <;> simp_all [redirect]

inductive Wire (I : IndexInstance v) (k : ℕ) : Node v k → Node v k → Prop
  | lift {a b} (h : Link I k a b) (hb : b ≠ .encoder) : Wire I k (redirect a) b

def level : Node v k → ℕ
  | .src _ | .encoder => 0
  | .split _ _ | .lane _ => 1
  | .mix _ => 2
  | .fan _ => 3
  | .last _ _ => 4
  | .sink _ => 5

def network (I : IndexInstance v) (k : ℕ) : DAGNetwork 2 where
  V := Node v k
  src := Node.src
  sink := Node.sink
  src_injective := fun _ _ h => Node.src.inj h
  sink_injective := fun _ _ h => Node.sink.inj h
  src_ne_sink := by intros _ _ h; cases h
  Edge := Wire I k
  level := level
  acyclic := by
    rintro _ _ ⟨h, hb⟩
    cases h <;> simp_all [redirect, level]
  no_in_src := by
    intro i a h
    cases h with
    | lift h _ => cases h
  no_out_sink := by
    intro i b h
    generalize ha : Node.sink i = a at h
    cases h with
    | lift h _ => cases h <;> cases ha

theorem depth (a : (network I k).V) : (network I k).level a ≤ 5 := by
  cases a <;> simp [network, level]

def relax (C : MultiUnicastCode (network I k) t n) : Panel I k t n where
  edge a b x := if b = .encoder then 0 else C.edge (redirect a) b x
  successSet := C.successSet
  edge_local a b h ha x y hs he := by
    by_cases hb : b = .encoder
    · simp [hb]
    simp only [ite_eq_right hb]
    apply C.edge_local _ _ (.lift h hb) x y
    · rw [redirect_eq ha]; exact hs
    · rw [redirect_eq ha]
      intro u hu
      cases hu with
      | lift hu _ => simpa only [ite_eq_right ha] using he _ hu
  terminal s a ha c hc h := by
    rw [← C.mem_successSet.mp ha s, ← C.mem_successSet.mp hc s]
    apply C.out_local
    intro u hu
    cases hu with
    | lift hu _ =>
      cases hu with
      | finish _ i => exact h i

def originalTail (a : Node v k) : Node v k → Node v k
  | .lane _ => .encoder
  | _ => a

private theorem restore {a b : Node v k} (h : Link I k a b) :
    originalTail (redirect a) b = a := by cases h <;> rfl

/-- The shortcut preserves both decoders on every input, including errors. -/
def shortcut (C : MultiUnicastCode (twoUnicastOfIndex I k) t n) :
    MultiUnicastCode (network I k) t n where
  edge a b := C.edge (originalTail a b) b
  out := C.out
  edge_local a b hab x y hs he := by
    cases hab with
    | @lift a b h _ =>
      rw [restore h]
      by_cases ha : a = .encoder
      · subst a
        cases h with
        | send l =>
          have hx : first C 0 x = first C 0 y := by
            funext i
            apply C.edge_local _ _ (.start 0 i) x y
            · exact hs
            · intro u hu; cases hu
          exact congrFun (cut_eq C hx) l
      · rw [redirect_eq ha] at hs he
        apply C.edge_local _ _ h x y hs
        intro u hu
        have hh := he _ (Wire.lift hu ha)
        rw [restore hu] at hh
        exact hh
  out_local s x y he := by
    apply C.out_local
    intro u hu
    cases hu with
    | finish _ i => exact he _ (.lift (.finish s i) (by simp))

theorem achievable {z : Bool} {R : ℝ} (h : NetAchievableWithError (twoUnicastOfIndex I k) z R) :
    NetAchievableWithError (network I k) z R := by
  refine ⟨h.1, fun ε hε N => ?_⟩
  obtain ⟨t, n, C, hn, hnN, hr, he⟩ := h.2 ε hε N
  exact ⟨t, n, shortcut C, hn, hnN, hr, he⟩

theorem converse (I : IndexInstance v) (k : ℕ) (z : Bool) :
    max 0 (BroadcastRate I - k) / 4 ≤ (v : ℝ) - C₂ z (network I k) :=
  Panel.converse I k (network I k) (fun C => ⟨relax C, rfl⟩) z

end DepthFive

/-! ## Exact common capacity after acyclic padding -/

namespace Padded

variable {s p j u a c : ℕ}

/-- Zero extension embeds independent, possibly unequal messages in the
existing common-width DAG interface. No bits pass between the encoders. -/
def pack (ha : a ≤ t) (hc : c ≤ t) (w : Bits a × Bits c) : NetMsgs 2 t :=
  ![pad ha w.1, pad hc w.2]

theorem pack_injective (ha : a ≤ t) (hc : c ≤ t) : Function.Injective (pack ha hc) :=
  fun _ _ h => Prod.ext (pad_injective ha (congrFun h 0)) (pad_injective hc (congrFun h 1))

theorem pack_self (w : NetMsgs 2 t) : pack le_rfl le_rfl (w 0, w 1) = w := by
  funext i k
  fin_cases i <;> simp [pack, pad, k.isLt]

private def trim (ha : a ≤ t) (x : Bits t) : Bits a := fun i => x (i.castLE ha)

private theorem trim_pad (ha : a ≤ t) (x : Bits a) : trim ha (pad ha x) = x := by
  funext i
  simp [trim, pad, i.isLt]

/-- Pack a plan into the original unit-edge DAG. The two independent
message bijections take place at different sources. Only the panel
encoder sees the entire `X` tuple, and each fan has a single input. -/
theorem Plan.realizeAt {V : Type} {R : V → V → Prop} (C : Plan R a c n u)
    (I : IndexInstance v) (e : V ≃ Fin v) (side : ∀ i k, R i k → e k ∈ I.side (e i))
    (hu : u ≤ k * n) (ha : a ≤ t) (hc : c ≤ t) :
    ∃ D : MultiUnicastCode (twoUnicastOfIndex I k) t n, ∀ w, D.Success (pack ha hc w) := by
  let A := (Alphabet.bits a).equiv C.A rfl
  let B := (Alphabet.bits c).equiv C.B rfl
  let E := C.E.equiv (.bits n) rfl
  let F := C.F.equiv (.bits u) rfl
  let x (m : NetMsgs 2 t) := A (trim ha (m 0))
  let y (m : NetMsgs 2 t) := B (trim hc (m 1))
  let panel (a : NetMsgs 2 t) := stripes k n (pad hu (F (C.U (x a))))
  let track (r : Fin 2) (i : Fin v) (a : NetMsgs 2 t) :=
    E (if r = 0 then C.X (x a) (e.symm i) else C.Y (y a) (e.symm i))
  let wire : Node v k → Node v k → NetMsgs 2 t → Bits n
    | .src r, .split _ i, a | .split r i, _, a => track r i a
    | .encoder, .lane l, a | .lane l, _, a => panel a l
    | .mix i, _, a | .fan i, _, a => E (C.W (x a) (y a) (e.symm i))
    | .last r i, _, a =>
      E (if r = 0 then C.P (x a) (y a) (e.symm i) else C.Q (x a) (y a) (e.symm i))
    | _, _, _ => 0
  let decode (r : Fin 2) (m : NetMsgs 2 t) := pack ha hc (trim ha (m 0), trim hc (m 1)) r
  refine ⟨{ edge := wire, out := decode, edge_local := ?_, out_local := ?_ }, ?_⟩
  · intro a b hab m m' hs he
    cases hab with
    | start r i =>
      fin_cases r
      · exact congrArg (fun z => E (C.X (A (trim ha z)) (e.symm i))) (hs 0 rfl)
      · exact congrArg (fun z => E (C.Y (B (trim hc z)) (e.symm i))) (hs 1 rfl)
    | collect i => exact he _ (.start 0 i)
    | send l =>
      have hx (i : V) : C.X (x m) i = C.X (x m') i := by
        have h : C.X (x m) (e.symm (e i)) = C.X (x m') (e.symm (e i)) :=
          E.injective (he _ (.collect (e i)))
        simpa only [Equiv.symm_apply_apply] using h
      exact congrArg (fun z => stripes k n (pad hu (F z)) l) (C.panel _ _ hx)
    | copy l i => exact he _ (.send l)
    | side i k _ => exact he _ (.start 0 k)
    | key i => exact he _ (.start 1 i)
    | write i =>
      apply congrArg E
      apply C.mix
      · apply F.injective
        apply pad_injective hu
        apply (stripes k n).injective
        exact funext fun l => he _ (.copy l i)
      · exact E.injective (he _ (.key i))
      · intro w hw
        have hk : e w ∈ I.side i := by simpa using side (e.symm i) w hw
        have h : C.X (x m) (e.symm (e w)) = C.X (x m') (e.symm (e w)) :=
          E.injective (he _ (.side i (e w) hk))
        simpa only [Equiv.symm_apply_apply] using h
    | read r i => exact he _ (.write i)
    | bypassX i => exact he _ (.start 0 i)
    | bypassY i => exact he _ (.start 1 i)
    | finish r i =>
      fin_cases r
      · exact congrArg E (C.left (x m) (y m) (x m') (y m') (e.symm i)
          (E.injective (he _ (.read 0 i))) (E.injective (he _ (.bypassY i))))
      · exact congrArg E (C.right (x m) (y m) (x m') (y m') (e.symm i)
          (E.injective (he _ (.read 1 i))) (E.injective (he _ (.bypassX i))))
  · intro r m m' he
    fin_cases r
    · apply congrArg (pad ha)
      apply A.injective
      apply C.sinkA (x m) (y m) (x m') (y m')
      intro i
      obtain ⟨w, rfl⟩ := e.symm.surjective i
      exact E.injective (he _ (.finish 0 w))
    · apply congrArg (pad hc)
      apply B.injective
      apply C.sinkB (x m) (y m) (x m') (y m')
      intro i
      obtain ⟨w, rfl⟩ := e.symm.surjective i
      exact E.injective (he _ (.finish 1 w))
  · intro w r
    change pack ha hc (trim ha (pad ha w.1), trim hc (pad hc w.2)) r = pack ha hc w r
    rw [trim_pad, trim_pad]

theorem Plan.realize {V : Type} {R : V → V → Prop} (C : Plan R t t n u)
    (I : IndexInstance v) (e : V ≃ Fin v) (side : ∀ i k, R i k → e k ∈ I.side (e i))
    (hu : u ≤ k * n) :
    ∃ D : MultiUnicastCode (twoUnicastOfIndex I k) t n, D.ZeroError := by
  obtain ⟨D, hD⟩ := C.realizeAt I e side hu le_rfl le_rfl
  exact ⟨D, fun w => pack_self w ▸ hD (w 0, w 1)⟩

theorem Family.achievable (F : Family s p j) (I : IndexInstance v) (b : ℕ)
    (hp : 0 < p) (hspace : p * (v - b) ≤ 4 * j) (z : Bool) :
    NetAchievableWithError (twoUnicastOfIndex (F.index I) (b + s)) z
      (↑(v + s) - max 0 (BroadcastRate I - b) / 4) := by
  rcases eq_zero_or_pos j with rfl | hj
  · have hv : v ≤ b := by
      by_contra! h
      have : 0 < p * (v - b) := Nat.mul_pos hp (Nat.sub_pos_of_lt h)
      omega
    have hb := (broadcastRate_le_card I).trans (Nat.cast_le.mpr hv)
    rw [max_eq_left (sub_nonpos.mpr hb), zero_div, sub_zero]
    apply TwoUnicast.achievable
    rw [F.beta, Nat.cast_add]
    exact add_le_add_left hb _
  have hm : max 0 (BroadcastRate I - b) ≤ (v : ℝ) :=
    max_le (by positivity) ((sub_le_self _ (Nat.cast_nonneg _)).trans (broadcastRate_le_card I))
  refine ⟨by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) v],
    fun ε hε N => ?_⟩
  obtain ⟨m, n, u, ⟨C⟩, hu, hn, hN, hr⟩ := F.near I b hj hspace hε N
  obtain ⟨D, hD⟩ := C.realize (F.index I) (F.label v) (fun i k => (F.side I i k).mpr) hu
  refine ⟨m, n, D, hn, hN, hr, ?_⟩
  split
  · exact hD
  · exact (D.avgError_eq_zero_iff.mpr hD).le.trans hε.le

theorem Family.capacity (F : Family s p j) (I : IndexInstance v) (b : ℕ)
    (hp : 0 < p) (hspace : p * (v - b) ≤ 4 * j) (z : Bool) :
    C₂ z (twoUnicastOfIndex (F.index I) (b + s)) =
      ↑(v + s) - max 0 (BroadcastRate I - b) / 4 := by
  have hi := (capacity_spec (F.index I) (b + s) z).1
  rw [F.beta, Nat.cast_add b s, add_sub_add_right_eq_sub] at hi
  exact le_antisymm (le_sub_comm.mp hi)
    (le_csSup (netAchievable_bddAbove _ (by decide) z) (F.achievable I b hp hspace z))

theorem Family.depthFive_capacity (F : Family s p j) (I : IndexInstance v) (b : ℕ)
    (hp : 0 < p) (hspace : p * (v - b) ≤ 4 * j) (z : Bool) :
    C₂ z (DepthFive.network (F.index I) (b + s)) =
      ↑(v + s) - max 0 (BroadcastRate I - b) / 4 := by
  have hi := DepthFive.converse (F.index I) (b + s) z
  rw [F.beta, Nat.cast_add b s, add_sub_add_right_eq_sub] at hi
  exact le_antisymm (le_sub_comm.mp hi) (le_csSup (netAchievable_bddAbove _ (by decide) z)
    (DepthFive.achievable (F.achievable I b hp hspace z)))

/-- The sparse five-track padding of (12), for either error convention. -/
theorem five_capacity (I : IndexInstance v) (b j : ℕ) (hj : 1 ≤ j)
    (hspace : v ≤ b + 3 * j) (z : Bool) :
    C₂ z (twoUnicastOfIndex ((five j).index I) (b + 5 * j)) =
      ↑(v + 5 * j) - max 0 (BroadcastRate I - b) / 4 :=
  (five j).capacity I b (by decide) (by omega) z

/-- The diagonal of (14). This includes a guard with no pairs (`j = 0`). -/
theorem ordered_capacity (I : IndexInstance v) (b j : ℕ) (hspace : v - b ≤ 2 * j) (z : Bool) :
    C₂ z (twoUnicastOfIndex ((ordered j).index I) (b + (1 + 2 * j))) =
      ↑(v + (1 + 2 * j)) - max 0 (BroadcastRate I - b) / 4 :=
  (ordered j).capacity I b (by decide) (by omega) z

theorem five_depthFive_capacity (I : IndexInstance v) (b j : ℕ) (hj : 1 ≤ j)
    (hspace : v ≤ b + 3 * j) (z : Bool) :
    C₂ z (DepthFive.network ((five j).index I) (b + 5 * j)) =
      ↑(v + 5 * j) - max 0 (BroadcastRate I - b) / 4 :=
  (five j).depthFive_capacity I b (by decide) (by omega) z

theorem ordered_depthFive_capacity (I : IndexInstance v) (b j : ℕ)
    (hspace : v - b ≤ 2 * j) (z : Bool) :
    C₂ z (DepthFive.network ((ordered j).index I) (b + (1 + 2 * j))) =
      ↑(v + (1 + 2 * j)) - max 0 (BroadcastRate I - b) / 4 :=
  (ordered j).depthFive_capacity I b (by decide) (by omega) z

end Padded

/-! ## Effective compilation

The first four labels are the two sources and the two sinks. The encoder
has label 4; the remaining vertices occupy six runs of `v` positions and
one run of `k`. No choice of a vertex ordering is an input to the algorithm.
-/

def vertexCount (v k : ℕ) := 5 + 6 * v + k

private theorem card_node : Fintype.card (Node v k) = vertexCount v k := by
  rw [← Fintype.card_congr (Node.proxyTypeEquiv v k)]
  simp [Fintype.card_sigma, vertexCount]
  ring

def label : Node v k → Fin (vertexCount v k)
  | .src s => ⟨s.val, by unfold vertexCount; omega⟩
  | .sink s => ⟨2 + s.val, by unfold vertexCount; omega⟩
  | .encoder => ⟨4, by unfold vertexCount; omega⟩
  | .split s i => ⟨5 + 2 * i.val + s.val, by unfold vertexCount; omega⟩
  | .last s i => ⟨5 + 2 * v + 2 * i.val + s.val, by unfold vertexCount; omega⟩
  | .mix i => ⟨5 + 4 * v + i.val, by unfold vertexCount; omega⟩
  | .fan i => ⟨5 + 5 * v + i.val, by unfold vertexCount; omega⟩
  | .lane l => ⟨5 + 6 * v + l.val, by unfold vertexCount; omega⟩

abbrev Tag := ℕ × ℕ × ℕ

/-- Topological level, session, track. Unused fields are zero. -/
private def tag (a : Node v k) : Tag :=
  (level a, match a with
    | .src s | .sink s => (s.val, 0)
    | .split s i | .last s i => (s.val, i.val)
    | .mix i | .fan i => (0, i.val)
    | .lane l => (0, l.val)
    | .encoder => (0, 0))

def rawTag (v a : ℕ) : Tag :=
  if a < 2 then (0, a, 0)
  else if a < 4 then (7, a - 2, 0)
  else if a < 5 then (2, 0, 0)
  else if a < 5 + 2 * v then (1, (a - 5) % 2, (a - 5) / 2)
  else if a < 5 + 4 * v then (6, (a - (5 + 2 * v)) % 2, (a - (5 + 2 * v)) / 2)
  else if a < 5 + 5 * v then (4, 0, a - (5 + 4 * v))
  else if a < 5 + 6 * v then (5, 0, a - (5 + 5 * v))
  else (3, 0, a - (5 + 6 * v))

private theorem tag_label (a : Node v k) : rawTag v (label a).val = tag a := by
  cases a <;> simp only [label, tag, level] <;> unfold rawTag <;>
    split_ifs <;> first | (exfalso; omega) | (simp <;> omega)

private theorem tag_injective : Function.Injective (@tag v k) := by
  intro a d
  cases a <;> cases d <;> simp [tag, level, Fin.val_inj]

noncomputable def numbering (v k : ℕ) : Node v k ≃ Fin (vertexCount v k) :=
  Equiv.ofBijective label <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a d h
    apply tag_injective
    rw [← tag_label, ← tag_label, h], by rw [card_node, Fintype.card_fin]⟩

private theorem tag_number (a : Fin (vertexCount v k)) :
    rawTag v a.val = tag ((numbering v k).symm a) := by
  rw [← tag_label, show label ((numbering v k).symm a) = a from
    (numbering v k).apply_symm_apply a]

def rawEdge (r : RawIndex) (a d : Tag) : Bool :=
  let p := (a.1, d.1)
  let session := decide (a.2.1 = d.2.1)
  let track := decide (a.2.2 = d.2.2)
  let fromA := decide (a.2.1 = 0)
  let terminal := (decide (p = (0, 1)) || decide (p = (6, 7))) && session
  let central := (decide (p = (1, 2)) && fromA) ||
    (decide (p = (2, 3)) || decide (p = (3, 4)))
  let input := decide (p = (1, 4)) &&
    ((fromA && r.2.getD (a.2.2 + r.1 * d.2.2) false) || (decide (a.2.1 = 1) && track))
  let output := ((decide (p = (4, 5)) || decide (p = (5, 6))) ||
    (decide (p = (1, 6)) && !session)) && track
  (terminal || central) || (input || output)

private theorem raw_side (I : IndexInstance v) (i j : Fin v) :
    I.toRaw.2.getD (j.val + I.toRaw.1 * i.val) false = decide (j ∈ I.side i) := by
  change I.toRaw.2.getD (j.val + v * i.val) false = _
  rw [List.getD_eq_getElem?_getD, I.toRaw_entry]
  rfl

private theorem rawEdge_iff (I : IndexInstance v) (a d : Node v k) :
    rawEdge I.toRaw (tag a) (tag d) = true ↔ Link I k a d := by
  constructor
  · cases a <;> cases d <;> simp only [tag, level] <;>
      simp [rawEdge, raw_side, Fin.val_inj, -List.getD_eq_getElem?_getD]
    · rintro rfl; exact .start _ _
    · rintro rfl; exact .collect _
    · rename_i s j i
      fin_cases s
      · simp; exact .side _ _
      · simp; rintro rfl; exact .key _
    · rename_i s j r i
      rintro hne rfl
      fin_cases s <;> fin_cases r
      · exact (hne rfl).elim
      · exact .bypassX _
      · exact .bypassY _
      · exact (hne rfl).elim
    · exact .send _
    · exact .copy _ _
    · rintro rfl; exact .write _
    · rintro rfl; exact .read _ _
    · rintro rfl; exact .finish _ _
  · intro h
    cases h <;> simp only [tag, level] <;>
      simp [rawEdge, raw_side, -List.getD_eq_getElem?_getD, *]

end TwoUnicast

open TwoUnicast

/-- A row-major unit-edge DAG compiler on the same finite tables as `dagOfIndex`. -/
def rawTwoUnicastOfIndex (r : RawIndex) (k : ℕ) : RawDAG :=
  let m := vertexCount r.1 k
  (2, m, [(0, 2), (1, 3)], (List.range (m * m)).map fun a =>
    rawEdge r (rawTag r.1 (a / m)) (rawTag r.1 (a % m)))

theorem rawTwoUnicastOfIndex_spec (I : IndexInstance v) (k : ℕ) :
    rawTwoUnicastOfIndex I.toRaw k = (twoUnicastOfIndex I k).toRaw (numbering v k) := by
  classical
  let m := vertexCount v k
  unfold rawTwoUnicastOfIndex DAGNetwork.toRaw
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn]; rfl)
  intro j hj hj'
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, Bool.eq_iff_iff, decide_eq_true_eq]
  let a : Fin (m * m) := ⟨j, by simpa only [List.length_ofFn] using hj'⟩
  let p := (finProdFinEquiv (m := m) (n := m)).symm a
  change rawEdge I.toRaw (rawTag v p.1.val) (rawTag v p.2.val) = true ↔
    Link I k ((numbering v k).symm p.1) ((numbering v k).symm p.2)
  rw [tag_number, tag_number, rawEdge_iff]

theorem rawTwoUnicastOfIndex_valid (I : IndexInstance v) (k : ℕ) :
    IsValidRawDAG (rawTwoUnicastOfIndex I.toRaw k) := by
  rw [rawTwoUnicastOfIndex_spec]
  exact DAGNetwork.isValid_toRaw _ _

namespace TwoUnicast

open Primrec

variable {α : Type} [Primcodable α]

private theorem primrec_rawTag {v u : α → ℕ} (hv : Primrec v) (hu : Primrec u) :
    Primrec (fun a => rawTag (v a) (u a)) := by
  have bound (i : ℕ) := nat_add.comp (const 5) (nat_mul.comp (const i) hv)
  have offset (i : ℕ) := nat_sub.comp hu (bound i)
  have paired (i : ℕ) {f : α → ℕ} (hf : Primrec f) :=
    (const i).pair ((nat_mod.comp hf (const 2)).pair (nat_div.comp hf (const 2)))
  exact Primrec.ite (nat_lt.comp hu (const 2)) ((const 0).pair (hu.pair (const 0))) <|
    Primrec.ite (nat_lt.comp hu (const 4))
      ((const 7).pair ((nat_sub.comp hu (const 2)).pair (const 0))) <|
    Primrec.ite (nat_lt.comp hu (const 5)) (const (2, 0, 0)) <|
    Primrec.ite (nat_lt.comp hu (bound 2)) (paired 1 (nat_sub.comp hu (const 5))) <|
    Primrec.ite (nat_lt.comp hu (bound 4)) (paired 6 (offset 2)) <|
    Primrec.ite (nat_lt.comp hu (bound 5)) ((const 4).pair ((const 0).pair (offset 4))) <|
    Primrec.ite (nat_lt.comp hu (bound 6)) ((const 5).pair ((const 0).pair (offset 5)))
      ((const 3).pair ((const 0).pair (offset 6)))

private theorem primrec_rawEdge {r : α → RawIndex} {u w : α → Tag}
    (hr : Primrec r) (hu : Primrec u) (hw : Primrec w) :
    Primrec (fun a => rawEdge (r a) (u a) (w a)) := by
  have hp := (fst.comp hu).pair (fst.comp hw)
  have test (i j : ℕ) := (Primrec.eq.comp hp (const (i, j))).decide
  have hs := fst.comp (snd.comp hu)
  have hi := snd.comp (snd.comp hu)
  have hj := snd.comp (snd.comp hw)
  have session := (Primrec.eq.comp hs (fst.comp (snd.comp hw))).decide
  have track := (Primrec.eq.comp hi hj).decide
  have fromA := (Primrec.eq.comp hs (const 0)).decide
  have terminal := Primrec.and.comp (Primrec.or.comp (test 0 1) (test 6 7)) session
  have central := Primrec.or.comp (Primrec.and.comp (test 1 2) fromA)
    (Primrec.or.comp (test 2 3) (test 3 4))
  have side := (list_getD false).comp (snd.comp hr) (nat_add.comp hi (nat_mul.comp (fst.comp hr) hj))
  have input := Primrec.and.comp (test 1 4) (Primrec.or.comp (Primrec.and.comp fromA side)
    (Primrec.and.comp (Primrec.eq.comp hs (const 1)).decide track))
  have output := Primrec.and.comp (Primrec.or.comp (Primrec.or.comp (test 4 5) (test 5 6))
    (Primrec.and.comp (test 1 6) (Primrec.not.comp session))) track
  exact Primrec.or.comp (Primrec.or.comp terminal central) (Primrec.or.comp input output)

end TwoUnicast

theorem primrec_rawTwoUnicastOfIndex : Primrec₂ rawTwoUnicastOfIndex := by
  have hv : Primrec (fun p : RawIndex × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hm := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
    (Primrec.nat_mul.comp (Primrec.const 6) hv)) Primrec.snd
  have hf : Primrec (fun p : (RawIndex × ℕ) × ℕ => p.1) := Primrec.fst
  have he := primrec_rawEdge (Primrec.fst.comp hf)
    (primrec_rawTag (hv.comp hf) (Primrec.nat_div.comp Primrec.snd (hm.comp hf)))
    (primrec_rawTag (hv.comp hf) (Primrec.nat_mod.comp Primrec.snd (hm.comp hf)))
  have mat := Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hm hm)) he.to₂
  exact ((Primrec.const 2).pair (hm.pair ((Primrec.const [(0, 2), (1, 3)]).pair mat))).to₂

theorem computable_rawTwoUnicastOfIndex : Computable₂ rawTwoUnicastOfIndex :=
  primrec_rawTwoUnicastOfIndex.to_comp

namespace TwoUnicast

/-! ## From finite rank tables to rational network queries

`RawDAG` packs the unit capacities as bits. At the machine interface we
expand each entry to a signed rational, using the same representation as
for the threshold. There is no real-valued input or advice.
-/

abbrev UnitTable := ℕ × ℕ × List (ℕ × ℕ) × List NetworkCoding.RawEstimate
abbrev Query := UnitTable × NetworkCoding.RawEstimate

def integer (a : ℕ) : NetworkCoding.RawEstimate := (false, a, 0)

@[simp] theorem value_integer (a : ℕ) : estimateValue (integer a) = a := by
  simp [estimateValue, integer]

def unitTable (r : RawDAG) : UnitTable :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.map fun b => integer b.toNat)

theorem unitTable_injective : Function.Injective unitTable := by
  let bit (q : NetworkCoding.RawEstimate) := decide (q.2.1 = 1)
  let unpack (r : UnitTable) : RawDAG := (r.1, r.2.1, r.2.2.1, r.2.2.2.map bit)
  have hbit : bit ∘ (fun b : Bool => integer b.toNat) = id := by
    funext b; cases b <;> rfl
  have h : Function.LeftInverse unpack unitTable := by
    intro r
    simp only [unpack, unitTable, List.map_map, hbit, List.map_id]
  exact h.injective

open scoped Classical in
theorem unitTable_entry {m : ℕ} (G : DAGNetwork 2) (e : G.V ≃ Fin m) (a b : G.V) :
    ((unitTable (G.toRaw e)).2.2.2[(finProdFinEquiv (e a, e b)).val]?).map estimateValue =
      some (if G.Edge a b then 1 else 0) := by
  simp only [unitTable, List.getElem?_map, G.toRaw_edge, Option.map_some, value_integer]
  split <;> simp [*]

theorem primrec_unitTable : Primrec unitTable := by
  have ht : Primrec (fun r : RawDAG => r.2.2) := Primrec.snd.comp Primrec.snd
  have he := Primrec.dom_bool fun b => integer b.toNat
  exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp ht).pair
    (Primrec.list_map (Primrec.snd.comp ht) (he.comp Primrec.snd).to₂)))

def indexQuery (p : RawIndex × ℕ) : Query :=
  (unitTable (rawTwoUnicastOfIndex p.1 p.2), integer p.1.1)

theorem primrec_indexQuery : Primrec indexQuery :=
  (primrec_unitTable.comp (primrec_rawTwoUnicastOfIndex.comp Primrec.fst Primrec.snd)).pair
    ((Primrec.const false).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))

theorem computable_indexQuery : Computable indexQuery := primrec_indexQuery.to_comp

def matroidQuery (r : RawMatroid) : Query := indexQuery (rawMatroidToRawIndex r)

theorem primrec_matroidQuery : Primrec matroidQuery :=
  primrec_indexQuery.comp primrec_rawMatroidToRawIndex

theorem computable_matroidQuery : Computable matroidQuery := primrec_matroidQuery.to_comp

/-- Feasibility of the printed rational target, defined by actual two-session
codes. Neither a vertex labelling nor a code is supplied to the machine. -/
def Feasible (z : Bool) (q : Query) : Prop :=
  ∃ (m : ℕ) (G : DAGNetwork 2) (e : G.V ≃ Fin m),
    unitTable (G.toRaw e) = q.1 ∧ NetAchievableWithError G z (estimateValue q.2)

theorem feasible_iff {m : ℕ} (G : DAGNetwork 2) (e : G.V ≃ Fin m) (v : ℕ) (z : Bool) :
    Feasible z (unitTable (G.toRaw e), integer v) ↔ (v : ℝ) ≤ C₂ z G := by
  have hR : NetAchievableWithError G z v ↔ (v : ℝ) ≤ C₂ z G :=
    (netAchievableWithError_iff G (by decide) z v).trans (and_iff_right (Nat.cast_nonneg _))
  rw [← hR]
  simp only [Feasible, value_integer]
  constructor
  · rintro ⟨m', H, f, h, hH⟩
    have hm : m' = m := congrArg (fun r : UnitTable => r.2.1) h
    subst m'
    exact hH.of_toRaw_eq (unitTable_injective h)
  · exact fun h => ⟨m, G, e, rfl, h⟩

/-- The machine prints `v`, not `k`, as the requested rate. No promise
on the index rate is needed for this equivalence. -/
theorem indexQuery_feasible_iff (I : IndexInstance v) (k : ℕ) (z : Bool) :
    Feasible z (indexQuery (I.toRaw, k)) ↔ BroadcastRate I ≤ k := by
  change Feasible z (unitTable (rawTwoUnicastOfIndex I.toRaw k), integer v) ↔ _
  obtain ⟨hgap, hsat⟩ := capacity_spec I k z
  rw [rawTwoUnicastOfIndex_spec]
  have hu := sub_nonneg.mp (le_trans (by positivity) hgap)
  exact (feasible_iff (twoUnicastOfIndex I k) (numbering v k) v z).trans
    (Iff.trans ⟨le_antisymm hu, Eq.ge⟩ hsat)

/-! ## Integer witnesses on the printed two-session tables -/

/-- Recover the side matrix from the A-splitter to mixer edges. The query
prints `v` as the target, and the remaining vertex count determines `k`. -/
def readIndex (q : Query) : RawIndex × ℕ :=
  let v := q.2.2.1
  let m := q.1.2.1
  let side := (List.range (v * v)).map fun a =>
    decide (q.1.2.2.2[5 + 4 * v + a / v + m * (5 + 2 * (a % v))]? = some (integer 1))
  ((v, side), m - (5 + 6 * v))

theorem readIndex_indexQuery (I : IndexInstance v) (k : ℕ) :
    readIndex (indexQuery (I.toRaw, k)) = (I.toRaw, k) := by
  classical
  change readIndex (unitTable (rawTwoUnicastOfIndex I.toRaw k), integer v) = _
  rw [rawTwoUnicastOfIndex_spec]
  refine Prod.ext (Prod.ext rfl ?_) (Nat.add_sub_cancel_left _ _)
  apply List.ext_getElem (by simp only [readIndex, List.length_map, List.length_range,
    IndexInstance.toRaw, List.length_ofFn]; rfl)
  intro a ha ha'
  simp only [readIndex, List.getElem_map, List.getElem_range, IndexInstance.toRaw,
    List.getElem_ofFn]
  let p : Fin v × Fin v := finProdFinEquiv.symm ⟨a, by simpa [IndexInstance.toRaw] using ha'⟩
  let G := twoUnicastOfIndex I k
  let e := numbering v k
  change decide ((unitTable (G.toRaw e)).2.2.2[
    (finProdFinEquiv (e (.split 0 p.2), e (.mix p.1))).val]? = some (integer 1)) =
    decide (p.2 ∈ I.side p.1)
  have hs : G.Edge (.split 0 p.2) (.mix p.1) ↔ p.2 ∈ I.side p.1 := by
    refine ⟨fun h => ?_, Link.side _ _⟩
    cases h; assumption
  have he := (DAGTable.adj_toRaw G e (e (.split 0 p.2)) (e (.mix p.1))).trans
    ((iff_of_eq (congrArg₂ G.Edge (e.symm_apply_apply _) (e.symm_apply_apply _))).trans hs)
  simp only [unitTable, List.getElem?_map]
  by_cases h : p.2 ∈ I.side p.1
  · simp [integer, h]; exact he.mpr h
  · simp [integer, h]; exact mt he.mp h

open Primrec in
theorem primrec_readIndex : Primrec readIndex := by
  have hv : Primrec fun q : Query => q.2.2.1 := fst.comp (snd.comp snd)
  have hm : Primrec fun q : Query => q.1.2.1 := fst.comp (snd.comp fst)
  have hc : Primrec fun q : Query => q.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have offset (i : ℕ) := nat_add.comp (const 5) (nat_mul.comp (const i) hv)
  have row := nat_add.comp (const 5) (nat_mul.comp (const 2) (nat_mod.comp snd (hv.comp fst)))
  have col := nat_add.comp ((offset 4).comp fst) (nat_div.comp snd (hv.comp fst))
  have entry := list_getElem?.comp (hc.comp fst) (nat_add.comp col (nat_mul.comp (hm.comp fst) row))
  have bit := (Primrec.eq.comp entry (const (some (integer 1)))).decide
  exact (hv.pair (list_map (list_range.comp (nat_mul.comp hv hv)) bit.to₂)).pair
    (nat_sub.comp hm (offset 6))

def widthTest (x : AnyIndexInstance × ℕ × ℕ × ℕ) : Bool :=
  let d := x.2.2.1 + 1
  let t := x.2.2.2
  decide (0 < t ∧ 2 ^ (t * x.1.1 * d) <
    storageMax x.1.2 t ^ d * 2 ^ (t * (x.2.1 * d + 1)))

open Primrec in
private theorem primrec_widthTest : Primrec widthTest := by
  have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hv : Primrec fun x : AnyIndexInstance × ℕ × ℕ × ℕ => x.1.1 :=
    fst.comp (AnyIndexInstance.primrec_toRaw.comp fst)
  have ht : Primrec fun x : AnyIndexInstance × ℕ × ℕ × ℕ => x.2.2.2 :=
    snd.comp (snd.comp snd)
  have hd : Primrec fun x : AnyIndexInstance × ℕ × ℕ × ℕ => x.2.2.1 + 1 :=
    succ.comp (fst.comp (snd.comp snd))
  have hk := succ.comp (nat_mul.comp (fst.comp snd) hd)
  have bound := nat_lt.comp (pow.comp (const 2) (nat_mul.comp (nat_mul.comp ht hv) hd))
    (nat_mul.comp (pow.comp (primrec_storageMax.comp fst ht) hd)
      (pow.comp (const 2) (nat_mul.comp ht hk)))
  exact ((nat_lt.comp (const 0) ht).and bound).decide

def canonicalQuery (q : Query) : Bool :=
  decide (Encodable.encode (indexQuery (readIndex q)) = Encodable.encode q)

private theorem primrec_canonicalQuery : Primrec canonicalQuery :=
  (Primrec.eq.comp (Primrec.encode.comp (primrec_indexQuery.comp primrec_readIndex))
    Primrec.encode).decide

/-- The trial width `t` witnesses `β < k + 1/(p+1)` by integer storage
counts. Check the entire query by re-encoding before accepting a witness. -/
def verifyWidth (a : Query × ℕ × ℕ) : Bool :=
  let r := readIndex a.1
  let J := Encodable.decode (α := AnyIndexInstance) (Encodable.encode r.1)
  canonicalQuery a.1 && (J.map fun I => widthTest (I, r.2, a.2)).getD false

open Primrec in
theorem primrec_verifyWidth : Primrec verifyWidth := by
  have hr : Primrec fun a : Query × ℕ × ℕ => readIndex a.1 := primrec_readIndex.comp fst
  have hJ := (Primrec.decode (α := AnyIndexInstance)).comp (Primrec.encode.comp (fst.comp hr))
  have test : Primrec₂ fun (a : Query × ℕ × ℕ) I => widthTest (I, (readIndex a.1).2, a.2) :=
    (primrec_widthTest.comp (snd.pair (((snd.comp hr).pair snd).comp fst))).to₂
  exact Primrec.and.comp (primrec_canonicalQuery.comp fst)
    (option_getD.comp (hJ.option_map test) (const false))

theorem verifyWidth_iff (I : IndexInstance v) (k p : ℕ) :
    (∃ t, verifyWidth (indexQuery (I.toRaw, k), p, t) = true) ↔
      BroadcastRate I < k + 1 / ((p : ℝ) + 1) := by
  have hd : Encodable.decode (α := AnyIndexInstance) (Encodable.encode I.toRaw) =
      some ⟨v, I⟩ := Encodable.encodek (⟨v, I⟩ : AnyIndexInstance)
  simp only [verifyWidth, canonicalQuery, widthTest, readIndex_indexQuery, hd,
    Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
  rw [broadcastRate_eq_sub_storageRate, add_div' _ _ _ (by positivity)]
  simpa using
    (sub_asymptoticStorageRate_lt_iff I (k * (p + 1) + 1) (p + 1) (Nat.succ_pos _)).symm

/-- One total finite test, with the rational query as its only network input.
The unbounded `∀ p, ∃ t` is essential: this is not an equality decider. -/
theorem threshold_verifier :
    ∃ c : Nat.Partrec.Code,
      (∀ a : Query × ℕ × ℕ, c.eval (Encodable.encode a) =
        Part.some (Encodable.encode (verifyWidth a))) ∧
      ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ) (z : Bool),
        C₂ z (twoUnicastOfIndex I k) = v ↔ ∀ p : ℕ, ∃ t : ℕ,
          c.eval (Encodable.encode (indexQuery (I.toRaw, k), p, t)) =
            Part.some (Encodable.encode true) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp primrec_verifyWidth.to_comp
  have run (a : Query × ℕ × ℕ) : c.eval (Encodable.encode a) =
      Part.some (Encodable.encode (verifyWidth a)) := by
    simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some]
  refine ⟨c, run, fun {v} I k z => ?_⟩
  simp only [run, Part.some_inj, Encodable.encode_injective.eq_iff, verifyWidth_iff,
    (capacity_spec I k z).2]
  refine ⟨fun h p => h.trans_lt (lt_add_of_pos_right _ (by positivity)), fun h => ?_⟩
  exact le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    exact (h p).le.trans (add_le_add le_rfl hp.le)

/-- The same computable query works for both conventions and all matroids,
including an empty core. The promised upper bound is the growing cut `v`. -/
theorem matroid_reduction {m : ℕ} (M : FiniteMatroid m) :
    ∃ (v k : ℕ) (I : IndexInstance v), 0 < v ∧ 0 < k ∧
      matroidQuery M.toRaw =
        (unitTable ((twoUnicastOfIndex I k).toRaw (numbering v k)), integer v) ∧
      ∀ z, C₂ z (twoUnicastOfIndex I k) ≤ v ∧
        (C₂ z (twoUnicastOfIndex I k) = v ↔ AlmostEntropic M) := by
  obtain ⟨v, I, hv, hk, hi, hlo, _, hiff, _⟩ := rawMatroidToRawIndex_spec M
  let k := (rawMatroidToRawIndex M.toRaw).2
  refine ⟨v, k, I, hv, hk, ?_, fun z => ?_⟩
  · simp only [matroidQuery, indexQuery, hi, rawTwoUnicastOfIndex_spec]
    rfl
  · have he : BroadcastRate I ≤ k ↔ AlmostEntropic M :=
      Iff.trans ⟨fun h => le_antisymm h hlo, Eq.le⟩ hiff
    obtain ⟨hgap, hsat⟩ := capacity_spec I k z
    exact ⟨sub_nonneg.mp (le_trans (by positivity) hgap), hsat.trans he⟩

/-- The effective reduction as a predicate on finite tables, without
quantifying over a threshold solver or assuming a recognition result. -/
theorem matroidQuery_feasible_iff {m : ℕ} (M : FiniteMatroid m) (z : Bool) :
    Feasible z (matroidQuery M.toRaw) ↔ AlmostEntropic M := by
  obtain ⟨v, k, I, _, _, hq, hs⟩ := matroid_reduction M
  rw [hq]
  exact (feasible_iff (twoUnicastOfIndex I k) (numbering v k) v z).trans
    (Iff.trans ⟨fun h => le_antisymm (hs z).1 h, Eq.ge⟩ (hs z).2)

theorem threshold_manyOne (z : Bool) :
    (fun M : AnyFiniteMatroid => AlmostEntropic M.2) ≤₀ Feasible z :=
  ⟨_, computable_matroidQuery.comp AnyFiniteMatroid.primrec_toRaw.to_comp,
    fun M => (matroidQuery_feasible_iff M.2 z).symm⟩

private theorem query_program :
    ∃ p : Nat.Partrec.Code, ∀ r : RawMatroid,
      p.eval (Encodable.encode r) = Part.some (Encodable.encode (matroidQuery r)) := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.mp computable_matroidQuery
  refine ⟨p, fun r => ?_⟩
  simp only [hp, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some]

/-- One total compiler on finite rank tables, independent of the error
convention. The program prints a query, not a decision about its capacity. -/
theorem threshold_compiler :
    ∃ p : Nat.Partrec.Code, ∀ {m : ℕ} (M : FiniteMatroid m),
      ∃ (v k : ℕ) (I : IndexInstance v), 0 < v ∧ 0 < k ∧
        p.eval (Encodable.encode M.toRaw) = Part.some (Encodable.encode
          (unitTable ((twoUnicastOfIndex I k).toRaw (numbering v k)), integer v)) ∧
        ∀ z, max 0 (BroadcastRate I - k) / 4 ≤ (v : ℝ) - C₂ z (twoUnicastOfIndex I k) ∧
          (C₂ z (twoUnicastOfIndex I k) = v ↔ BroadcastRate I ≤ k) ∧
          (C₂ z (twoUnicastOfIndex I k) = v ↔ AlmostEntropic M) := by
  obtain ⟨p, hp⟩ := query_program
  refine ⟨p, fun {m} M => ?_⟩
  obtain ⟨v, k, I, hv, hk, hq, hs⟩ := matroid_reduction M
  exact ⟨v, k, I, hv, hk, by rw [hp, hq], fun z =>
    ⟨(capacity_spec I k z).1, (capacity_spec I k z).2, (hs z).2⟩⟩

/-- A partial solver is only required to answer at valid positive integer
upper bounds. Both the table and this bound are supplied as finite data. -/
def SolvesThreshold (z : Bool) (d : Query →. ℕ) : Prop :=
  ∀ {m : ℕ} (G : DAGNetwork 2) (e : G.V ≃ Fin m) (v : ℕ), 0 < v → C₂ z G ≤ v →
    ∃ y : Bool, Encodable.encode y ∈ d (unitTable (G.toRaw e), integer v) ∧
      (y = true ↔ C₂ z G = v)

theorem SolvesThreshold.matroid {z : Bool} {d : Query →. ℕ} (hd : SolvesThreshold z d)
    {m : ℕ} (M : FiniteMatroid m) :
    ∃ y : Bool, Encodable.encode y ∈ d (matroidQuery M.toRaw) ∧ (y = true ↔ AlmostEntropic M) := by
  obtain ⟨v, k, I, hv, _, hq, hs⟩ := matroid_reduction M
  obtain ⟨y, hy, he⟩ := hd _ (numbering v k) v hv (hs z).1
  rw [hq]
  exact ⟨y, hy, he.trans (hs z).2⟩

/-- Prepending the table compiler is a primitive-recursive operation on
Mathlib machine codes; the number of sessions never depends on `m`. -/
theorem program_reduction :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (z : Bool) (c : Nat.Partrec.Code),
        SolvesThreshold z (fun q => c.eval (Encodable.encode q)) →
        ∀ {m : ℕ} (M : FiniteMatroid m), ∃ y : Bool,
          Encodable.encode y ∈ (F c).eval (Encodable.encode M.toRaw) ∧
          (y = true ↔ AlmostEntropic M) := by
  obtain ⟨p, hp⟩ := query_program
  refine ⟨fun c => c.comp p, Nat.Partrec.Code.primrec₂_comp.comp Primrec.id (Primrec.const p),
    fun z c hc _ M => ?_⟩
  have he : (c.comp p).eval (Encodable.encode M.toRaw) =
      c.eval (Encodable.encode (matroidQuery M.toRaw)) := by
    change (p.eval (Encodable.encode M.toRaw)).bind c.eval = _
    rw [hp]
    exact Part.bind_some _ _
  rw [he]
  exact hc.matroid M

/-- Only this undecidability corollary needs the recognition hypothesis. -/
theorem no_partrec_of_almostEntropicUndecidable (h : AlmostEntropicUndecidable) (z : Bool) :
    ¬ ∃ d : Query →. ℕ, Partrec d ∧ SolvesThreshold z d := by
  rintro ⟨d, hd, hs⟩
  apply h.not_partrec
  have decode : Partrec₂ fun (_ : RawMatroid) (n : ℕ) =>
      (Encodable.decode (α := Bool) n : Part Bool) :=
    (Computable.decode.comp Computable.snd).ofOption.to₂
  refine ⟨_, (hd.comp computable_matroidQuery).bind decode, fun M => ?_⟩
  obtain ⟨y, hy, he⟩ := hs.matroid M
  exact ⟨y, Part.mem_bind_iff.mpr ⟨_, hy, by simp⟩, he⟩

end TwoUnicast

end NetworkCoding

#print axioms NetworkCoding.twoUnicastOfIndex
#print axioms NetworkCoding.TwoUnicast.source_cut
#print axioms NetworkCoding.TwoUnicast.routeWithError_success
#print axioms NetworkCoding.TwoUnicast.routeWithError_avgError
#print axioms NetworkCoding.TwoUnicast.route_zeroError
#print axioms NetworkCoding.TwoUnicast.achievable
#print axioms NetworkCoding.TwoUnicast.capacities
#print axioms NetworkCoding.TwoUnicast.Panel.ofCode
#print axioms NetworkCoding.TwoUnicast.Panel.split_eq
#print axioms NetworkCoding.TwoUnicast.Panel.middle_eq
#print axioms NetworkCoding.TwoUnicast.Panel.read_eq
#print axioms NetworkCoding.TwoUnicast.Panel.q_eq
#print axioms NetworkCoding.TwoUnicast.Panel.sink_eq
#print axioms NetworkCoding.TwoUnicast.Panel.y_eq
#print axioms NetworkCoding.TwoUnicast.Panel.wq_inj
#print axioms NetworkCoding.TwoUnicast.Panel.uxq_inj
#print axioms NetworkCoding.TwoUnicast.Panel.cut_count
#print axioms NetworkCoding.TwoUnicast.cut_eq
#print axioms NetworkCoding.TwoUnicast.cut_count
#print axioms NetworkCoding.TwoUnicast.Panel.mem_preimages
#print axioms NetworkCoding.TwoUnicast.Panel.choices_pos
#print axioms NetworkCoding.TwoUnicast.Panel.common_choice
#print axioms NetworkCoding.TwoUnicast.Panel.sum_choices_le
#print axioms NetworkCoding.TwoUnicast.Panel.tables_pos
#print axioms NetworkCoding.TwoUnicast.Panel.kept_count
#print axioms NetworkCoding.TwoUnicast.Panel.kept_le
#print axioms NetworkCoding.TwoUnicast.Panel.sum_inverse_le
#print axioms NetworkCoding.TwoUnicast.Panel.squared
#print axioms NetworkCoding.TwoUnicast.Panel.success_sq
#print axioms NetworkCoding.TwoUnicast.Panel.sum_gap_of_success
#print axioms NetworkCoding.TwoUnicast.Panel.block_gap_of_success
#print axioms NetworkCoding.TwoUnicast.Panel.converse
#print axioms NetworkCoding.TwoUnicast.extract
#print axioms NetworkCoding.TwoUnicast.success_sq
#print axioms NetworkCoding.TwoUnicast.block_gap_of_success
#print axioms NetworkCoding.TwoUnicast.success_le_of_gap
#print axioms NetworkCoding.TwoUnicast.block_gap
#print axioms NetworkCoding.TwoUnicast.full_cut_extract
#print axioms NetworkCoding.TwoUnicast.full_cut_success
#print axioms NetworkCoding.TwoUnicast.zeroError_full_cut_iff
#print axioms NetworkCoding.TwoUnicast.sharp_converse
#print axioms NetworkCoding.TwoUnicast.zeroError_sharp_converse
#print axioms NetworkCoding.TwoUnicast.threshold
#print axioms NetworkCoding.TwoUnicast.capacity_spec
#print axioms NetworkCoding.TwoUnicast.circuit_gap
#print axioms NetworkCoding.TwoUnicast.circuit_iff_almostEntropic
#print axioms NetworkCoding.TwoUnicast.toy
#print axioms NetworkCoding.TwoUnicast.Sharp.tight
#print axioms NetworkCoding.TwoUnicast.DepthFive.redirect_eq
#print axioms NetworkCoding.TwoUnicast.DepthFive.network
#print axioms NetworkCoding.TwoUnicast.DepthFive.depth
#print axioms NetworkCoding.TwoUnicast.DepthFive.relax
#print axioms NetworkCoding.TwoUnicast.DepthFive.restore
#print axioms NetworkCoding.TwoUnicast.DepthFive.shortcut
#print axioms NetworkCoding.TwoUnicast.DepthFive.achievable
#print axioms NetworkCoding.TwoUnicast.DepthFive.converse
#print axioms NetworkCoding.TwoUnicast.Padded.pack_injective
#print axioms NetworkCoding.TwoUnicast.Padded.pack_self
#print axioms NetworkCoding.TwoUnicast.Padded.trim_pad
#print axioms NetworkCoding.TwoUnicast.Padded.Plan.realizeAt
#print axioms NetworkCoding.TwoUnicast.Padded.Plan.realize
#print axioms NetworkCoding.TwoUnicast.Padded.Family.achievable
#print axioms NetworkCoding.TwoUnicast.Padded.Family.capacity
#print axioms NetworkCoding.TwoUnicast.Padded.Family.depthFive_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.five_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.five_depthFive_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_depthFive_capacity
#print axioms NetworkCoding.rawTwoUnicastOfIndex_spec
#print axioms NetworkCoding.computable_rawTwoUnicastOfIndex
#print axioms NetworkCoding.TwoUnicast.unitTable_injective
#print axioms NetworkCoding.TwoUnicast.unitTable_entry
#print axioms NetworkCoding.TwoUnicast.computable_indexQuery
#print axioms NetworkCoding.TwoUnicast.computable_matroidQuery
#print axioms NetworkCoding.TwoUnicast.feasible_iff
#print axioms NetworkCoding.TwoUnicast.indexQuery_feasible_iff
#print axioms NetworkCoding.TwoUnicast.readIndex_indexQuery
#print axioms NetworkCoding.TwoUnicast.primrec_readIndex
#print axioms NetworkCoding.TwoUnicast.primrec_verifyWidth
#print axioms NetworkCoding.TwoUnicast.verifyWidth_iff
#print axioms NetworkCoding.TwoUnicast.threshold_verifier
#print axioms NetworkCoding.TwoUnicast.matroid_reduction
#print axioms NetworkCoding.TwoUnicast.matroidQuery_feasible_iff
#print axioms NetworkCoding.TwoUnicast.threshold_manyOne
#print axioms NetworkCoding.TwoUnicast.threshold_compiler
#print axioms NetworkCoding.TwoUnicast.program_reduction
#print axioms NetworkCoding.TwoUnicast.no_partrec_of_almostEntropicUndecidable
