module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Multiple unicast and the primitive diamond

Rates are in bits per network use. A noiseless block code transmits one bit per
edge per use. In a diamond the relays observe a joint memoryless broadcast law,
then compress their own blocks separately. Algorithms receive finite tables,
not code witnesses, real numbers or proofs of the input promises.

Exact tests ask for unit capacity under an upper bound or saturation of the
last cut. Numerical approximation is equivalent to comparing against every
pair of adjacent dyadic thresholds, allowing divergence inside the gap.
-/

@[expose] public section

namespace NetworkCoding

/-! ## Unit-edge DAGs -/

abbrev NetBits (n : ℕ) := Fin n → Fin 2
abbrev NetMsgs (v t : ℕ) := Fin v → NetBits t

@[simp] theorem card_netBits (n : ℕ) : Fintype.card (NetBits n) = 2 ^ n := by
  simp [NetBits]

@[simp] theorem card_netMsgs (v t : ℕ) : Fintype.card (NetMsgs v t) = 2 ^ (t * v) := by
  simp [NetMsgs, pow_mul]

/-- A finite simple directed graph with distinct terminals. A strictly increasing
level along each edge certifies acyclicity. Empty families are allowed as
intermediate graphs only: all nonnegative rates are then vacuously achievable,
and the real `sSup` of this unbounded set is zero by convention. -/
structure DAGNetwork (v : ℕ) where
  V : Type
  [fintype : Fintype V]
  src : Fin v → V
  sink : Fin v → V
  src_injective : Function.Injective src
  sink_injective : Function.Injective sink
  src_ne_sink : ∀ i j, src i ≠ sink j
  Edge : V → V → Prop
  level : V → ℕ
  acyclic : ∀ a b, Edge a b → level a < level b
  no_in_src : ∀ i a, ¬ Edge a (src i)
  no_out_sink : ∀ i b, ¬ Edge (sink i) b

attribute [instance] DAGNetwork.fintype

variable {v t n : ℕ}

/-- Global responses of a deterministic, not necessarily linear, block code.
An edge response factors through the source at its tail (if any) and the
incoming words there. The decoder sees only its own incoming words. Values
on nonedges are ignored. Acyclicity makes these local dependencies causal. -/
structure MultiUnicastCode (G : DAGNetwork v) (t n : ℕ) where
  edge : G.V → G.V → NetMsgs v t → NetBits n
  out : Fin v → NetMsgs v t → NetBits t
  edge_local : ∀ a b, G.Edge a b → ∀ x y : NetMsgs v t,
    (∀ i, G.src i = a → x i = y i) →
    (∀ u, G.Edge u a → edge u a x = edge u a y) → edge a b x = edge a b y
  out_local : ∀ i x y,
    (∀ u, G.Edge u (G.sink i) → edge u (G.sink i) x = edge u (G.sink i) y) →
    out i x = out i y

set_option synthInstance.maxSize 1536 in
instance MultiUnicastCode.instFintype {G : DAGNetwork v} [DecidableEq G.V] [DecidableRel G.Edge] :
    Fintype (MultiUnicastCode G t n) := derive_fintype% _

namespace MultiUnicastCode

variable {G : DAGNetwork v} (C : MultiUnicastCode G t n)

/-- The global response on an edge is realizable by a local encoding table.
The table can be extended arbitrarily on observations that never occur. -/
theorem exists_edge_encoder (a b : G.V) (hab : G.Edge a b) :
    ∃ f : ({i // G.src i = a} → NetBits t) → ({u // G.Edge u a} → NetBits n) → NetBits n,
      ∀ x, f (fun i => x i.val) (fun u => C.edge u.val a x) = C.edge a b x := by
  let obs (x : NetMsgs v t) := (fun i : {i // G.src i = a} => x i.val,
    fun u : {u // G.Edge u a} => C.edge u.val a x)
  have h : Function.FactorsThrough (C.edge a b) obs := by
    intro x y he
    exact C.edge_local a b hab x y (fun i hi => congrFun (congrArg Prod.fst he) ⟨i, hi⟩)
      (fun u hu => congrFun (congrArg Prod.snd he) ⟨u, hu⟩)
  exact ⟨Function.curry (Function.extend obs (C.edge a b) 0), h.extend_apply 0⟩

theorem exists_sink_decoder (i : Fin v) :
    ∃ f : ({u // G.Edge u (G.sink i)} → NetBits n) → NetBits t,
      ∀ x, f (fun u => C.edge u.val (G.sink i) x) = C.out i x := by
  let obs (x : NetMsgs v t) (u : {u // G.Edge u (G.sink i)}) := C.edge u.val (G.sink i) x
  have h : Function.FactorsThrough (C.out i) obs :=
    fun x y he => C.out_local i x y fun u hu => congrFun he ⟨u, hu⟩
  exact ⟨Function.extend obs (C.out i) 0, h.extend_apply 0⟩

def Success (x : NetMsgs v t) : Prop := ∀ i, C.out i x = x i

def ZeroError : Prop := ∀ x, C.Success x

instance (x : NetMsgs v t) : Decidable (C.Success x) := by
  unfold Success
  infer_instance

instance : Decidable C.ZeroError := by
  unfold ZeroError
  infer_instance

def successSet : Finset (NetMsgs v t) := Finset.univ.filter C.Success

@[simp] theorem mem_successSet {x : NetMsgs v t} : x ∈ C.successSet ↔ C.Success x := by
  simp [successSet]

/-- Joint error for independent uniform `t`-bit messages, one per source. -/
noncomputable def avgError : ℝ :=
  1 - (C.successSet.card : ℝ) / (2 : ℝ) ^ (t * v)

theorem avgError_nonneg : 0 ≤ C.avgError := by
  have h : C.successSet.card ≤ 2 ^ (t * v) := by
    rw [← card_netMsgs]
    exact C.successSet.card_le_univ
  rw [avgError, sub_nonneg, div_le_one (by positivity)]
  exact_mod_cast h

theorem avgError_le_one : C.avgError ≤ 1 :=
  sub_le_self _ (by positivity)

theorem avgError_eq_zero_iff : C.avgError = 0 ↔ C.ZeroError := by
  have h : (C.successSet.card : ℝ) = (2 : ℝ) ^ (t * v) ↔
      C.successSet.card = Fintype.card (NetMsgs v t) := by
    rw [card_netMsgs]
    norm_cast
  rw [avgError, sub_eq_zero, eq_comm, div_eq_iff (by positivity), one_mul, h,
    Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp only [mem_successSet, ZeroError]

-- On successful inputs the sink observations determine the whole tuple.
private theorem message_length_le_of_observations {A : Type} [Fintype A] {s : ℕ}
    (hv : 0 < v) (he : C.avgError < 1 / 2) (obs : NetMsgs v t → Fin v → A)
    (read : ∀ i x y, obs x i = obs y i → C.out i x = C.out i y)
    (hA : Fintype.card A = 2 ^ s) : t ≤ s := by
  let f (x : ↥C.successSet) := obs x.val
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    rw [← C.mem_successSet.mp x.property i, ← C.mem_successSet.mp y.property i]
    exact read i _ _ (congrFun h i)
  have hc : C.successSet.card ≤ 2 ^ (s * v) := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hA, pow_mul] using
      Fintype.card_le_of_injective f hf
  by_contra! h
  have hp : (2 : ℝ) ^ (s * v + 1) ≤ 2 ^ (t * v) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_pos_right h hv)
  rw [pow_succ] at hp
  have hfrac : 1 / 2 < (C.successSet.card : ℝ) / 2 ^ (t * v) := by
    unfold avgError at he
    linarith
  rw [lt_div_iff₀ (by positivity)] at hfrac
  have hc' : (C.successSet.card : ℝ) ≤ 2 ^ (s * v) := by exact_mod_cast hc
  linarith

/-- Counting a slot for every potential predecessor gives a uniform finite
bound whenever more than half the inputs succeed. -/
theorem message_length_le (hv : 0 < v) (he : C.avgError < 1 / 2) :
    t ≤ n * Fintype.card G.V := by
  classical
  exact C.message_length_le_of_observations hv he (fun x i u => C.edge u (G.sink i) x)
    (fun i x y h => C.out_local i x y fun u _ => congrFun h u) (by simp [pow_mul])

end MultiUnicastCode

/-- Arbitrarily long blocks at a common rate, with joint error tending to zero
or identically zero. The message length `t` and the edge blocklength `n` need
not coincide; `t = 0` allows the zero rate even in a disconnected network. -/
def NetAchievableWithError (G : DAGNetwork v) (zeroError : Bool) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (t n : ℕ) (C : MultiUnicastCode G t n),
      0 < n ∧ N ≤ n ∧ R - ε ≤ (t : ℝ) / n ∧
      if zeroError then C.ZeroError else C.avgError ≤ ε

def NetAchievable (G : DAGNetwork v) : ℝ → Prop := NetAchievableWithError G false

/-- Supremal common rate with vanishing average probability of any decoding error. -/
noncomputable def SymmetricNetCapacity (G : DAGNetwork v) : ℝ :=
  sSup {R : ℝ | NetAchievableWithError G false R}

/-- Supremal common rate with exact decoding on every message tuple in every block. -/
noncomputable def ZeroErrorSymmetricNetCapacity (G : DAGNetwork v) : ℝ :=
  sSup {R : ℝ | NetAchievableWithError G true R}

theorem zero_netAchievable (G : DAGNetwork v) (z : Bool) : NetAchievableWithError G z 0 := by
  refine ⟨le_rfl, fun ε hε N => ?_⟩
  let C : MultiUnicastCode G 0 (N + 1) :=
    { edge := fun _ _ _ => 0
      out := fun _ _ => 0
      edge_local := by intros; rfl
      out_local := by intros; rfl }
  have hz : C.ZeroError := fun _ _ => Subsingleton.elim _ _
  refine ⟨0, N + 1, C, Nat.succ_pos _, Nat.le_succ _, ?_, ?_⟩
  · simp [hε.le]
  · split
    · exact hz
    · exact (C.avgError_eq_zero_iff.mpr hz).le.trans hε.le

theorem symmetricNetCapacity_nonneg (G : DAGNetwork v) : 0 ≤ SymmetricNetCapacity G :=
  Real.sSup_nonneg' ⟨0, zero_netAchievable G false, le_rfl⟩

theorem zeroErrorSymmetricNetCapacity_nonneg (G : DAGNetwork v) :
    0 ≤ ZeroErrorSymmetricNetCapacity G :=
  Real.sSup_nonneg' ⟨0, zero_netAchievable G true, le_rfl⟩

private theorem rate_le_of_message_bound {G : DAGNetwork v} {z : Bool} {R : ℝ} {k : ℕ}
    (hR : NetAchievableWithError G z R)
    (bound : ∀ {t n : ℕ} (C : MultiUnicastCode G t n), C.avgError < 1 / 2 → t ≤ n * k) :
    R ≤ (k : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : (0 : ℝ) < min ε (1 / 4) := lt_min hε (by norm_num)
  obtain ⟨t, n, C, hn, _, hr, he⟩ := hR.2 _ hδ 1
  have he' : C.avgError < 1 / 2 := by
    split at he
    · rw [C.avgError_eq_zero_iff.mpr he]
      norm_num
    · exact he.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have ht : (t : ℝ) / n ≤ k := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast bound C he'
  exact sub_le_iff_le_add.mp ((sub_le_sub_left (min_le_left _ _) R).trans (hr.trans ht))

theorem netAchievable_bddAbove (G : DAGNetwork v) (hv : 0 < v) (z : Bool) :
    BddAbove {R : ℝ | NetAchievableWithError G z R} :=
  ⟨(Fintype.card G.V : ℝ), fun _ hR => rate_le_of_message_bound hR fun C => C.message_length_le hv⟩

/-- The rate slack includes the endpoint in either error convention. Achieving
the endpoint need not mean attaining it with a single finite code. -/
theorem netAchievableWithError_iff (G : DAGNetwork v) (hv : 0 < v) (z : Bool) (R : ℝ) :
    NetAchievableWithError G z R ↔ 0 ≤ R ∧ R ≤ sSup {r | NetAchievableWithError G z r} := by
  refine ⟨fun h => ⟨h.1, le_csSup (netAchievable_bddAbove G hv z) h⟩, ?_⟩
  rintro ⟨h₀, hR⟩
  refine ⟨h₀, fun ε hε N => ?_⟩
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup (s := {r | NetAchievableWithError G z r})
    ⟨0, zero_netAchievable G z⟩ ((sub_lt_self R (half_pos hε)).trans_le hR)
  obtain ⟨t, n, C, hn, hN, hrate, he⟩ := hr.2 _ (half_pos hε) N
  refine ⟨t, n, C, hn, hN, by linarith, ?_⟩
  cases z
  · exact (show C.avgError ≤ ε / 2 from he).trans (half_lt_self hε).le
  · exact he

theorem zeroErrorSymmetricNetCapacity_le (G : DAGNetwork v) (hv : 0 < v) :
    ZeroErrorSymmetricNetCapacity G ≤ SymmetricNetCapacity G := by
  refine csSup_le ⟨0, zero_netAchievable G true⟩ fun R hR =>
    le_csSup (netAchievable_bddAbove G hv false) ?_
  refine ⟨hR.1, fun ε hε N => ?_⟩
  obtain ⟨t, n, C, hn, hN, hr, he⟩ := hR.2 ε hε N
  exact ⟨t, n, C, hn, hN, hr, (C.avgError_eq_zero_iff.mpr he).le.trans hε.le⟩

/-! ### Finite witnesses for strict zero-error lower bounds -/

namespace MultiUnicastCode

variable {G : DAGNetwork v} (C : MultiUnicastCode G t n)

def blocks (k n : ℕ) : NetBits (k * n) ≃ (Fin k → NetBits n) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl (Fin 2))).trans
    (Equiv.curry (Fin k) (Fin n) (Fin 2))

/-- Repeat on the same graph, splitting each source word and each edge word
into `k` blocks. Each local table acts separately on corresponding blocks. -/
def repeatBlock (k : ℕ) : MultiUnicastCode G (k * t) (k * n) :=
  let split (x : NetMsgs v (k * t)) (j : Fin k) (i : Fin v) := blocks k t (x i) j
  { edge := fun a b x => (blocks k n).symm fun j => C.edge a b (split x j)
    out := fun i x => (blocks k t).symm fun j => C.out i (split x j)
    edge_local := by
      intro a b hab x y hs hi
      apply congrArg (blocks k n).symm
      funext j
      refine C.edge_local a b hab _ _ ?_ ?_
      · exact fun i h => congrFun (congrArg (blocks k t) (hs i h)) j
      · exact fun u hu => congrFun ((blocks k n).symm.injective (hi u hu)) j
    out_local := by
      intro i x y hi
      apply congrArg (blocks k t).symm
      funext j
      exact C.out_local _ _ _ fun u hu => congrFun ((blocks k n).symm.injective (hi u hu)) j }

theorem zeroError_repeatBlock (h : C.ZeroError) (k : ℕ) : (C.repeatBlock k).ZeroError := by
  intro x i
  apply (blocks k t).injective
  simp only [repeatBlock, Equiv.apply_symm_apply]
  exact funext fun j => h (fun l => blocks k t (x l) j) i

theorem achievable_of_zeroError (hn : 0 < n) (h : C.ZeroError) :
    NetAchievableWithError G true ((t : ℝ) / n) := by
  refine ⟨by positivity, fun ε hε N => ⟨(N + 1) * t, (N + 1) * n, C.repeatBlock (N + 1),
    by positivity, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn), ?_,
    C.zeroError_repeatBlock h _⟩⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  exact sub_le_self _ hε.le

end MultiUnicastCode

/-- Strict exceedance, unlike equality at the endpoint, has a finite witness. -/
theorem lt_zeroErrorSymmetricNetCapacity_iff (G : DAGNetwork v) (hv : 0 < v) (r : ℝ) :
    r < ZeroErrorSymmetricNetCapacity G ↔
      ∃ (t n : ℕ) (C : MultiUnicastCode G t n), 0 < n ∧ C.ZeroError ∧ r < (t : ℝ) / n := by
  constructor
  · intro hr
    have h := (netAchievableWithError_iff G hv true (ZeroErrorSymmetricNetCapacity G)).mpr
      ⟨zeroErrorSymmetricNetCapacity_nonneg G, le_rfl⟩
    obtain ⟨t, n, C, hn, _, hrate, hz⟩ := h.2 _ (half_pos (sub_pos.mpr hr)) 0
    exact ⟨t, n, C, hn, hz, by linarith⟩
  · rintro ⟨t, n, C, hn, hz, hr⟩
    exact hr.trans_le (le_csSup (netAchievable_bddAbove G hv true) (C.achievable_of_zeroError hn hz))

theorem zeroErrorSymmetricNetCapacity_eq_sSup (G : DAGNetwork v) (hv : 0 < v) :
    ZeroErrorSymmetricNetCapacity G = sSup {r : ℝ | ∃ (t n : ℕ) (C : MultiUnicastCode G t n),
      0 < n ∧ C.ZeroError ∧ r = (t : ℝ) / n} := by
  refine Eq.symm (csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_)
  · obtain ⟨t, n, C, hn, _, _, hz⟩ := (zero_netAchievable G true).2 1 one_pos 0
    exact ⟨_, t, n, C, hn, hz, rfl⟩
  · rintro _ ⟨t, n, C, hn, hz, rfl⟩
    exact le_csSup (netAchievable_bddAbove G hv true) (C.achievable_of_zeroError hn hz)
  · intro r hr
    obtain ⟨t, n, C, hn, hz, hrate⟩ := (lt_zeroErrorSymmetricNetCapacity_iff G hv r).mp hr
    exact ⟨_, ⟨t, n, C, hn, hz, rfl⟩, hrate⟩

/-! ## A single message through two separate relays -/

/-- Finite rational first hop and nonnegative rational bit budgets. The outputs
may be correlated given the input; a product of two marginals is a special case. -/
structure PrimitiveDiamondNet where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  W : Fin a → Fin b → Fin c → ℚ
  W_nonneg : ∀ x y z, 0 ≤ W x y z
  W_sum_one : ∀ x, ∑ y, ∑ z, W x y z = 1
  c1 : ℚ
  c2 : ℚ
  c1_nonneg : 0 ≤ c1
  c2_nonneg : 0 ≤ c2

namespace PrimitiveDiamondNet

variable (D : PrimitiveDiamondNet)

def blockProb (x : Fin n → Fin D.a) (y : Fin n → Fin D.b) (z : Fin n → Fin D.c) : ℝ :=
  ∏ i, (D.W (x i) (y i) (z i) : ℝ)

theorem blockProb_nonneg (x : Fin n → Fin D.a) (y : Fin n → Fin D.b)
    (z : Fin n → Fin D.c) : 0 ≤ D.blockProb x y z :=
  Finset.prod_nonneg fun i _ => Rat.cast_nonneg.mpr (D.W_nonneg (x i) (y i) (z i))

theorem sum_blockProb (x : Fin n → Fin D.a) :
    ∑ y, ∑ z, D.blockProb x y z = 1 := by
  have h (u : Fin D.a) : ∑ y, ∑ z, (D.W u y z : ℝ) = 1 := by
    exact_mod_cast D.W_sum_one u
  have hy (y : Fin n → Fin D.b) : ∑ z, D.blockProb x y z =
      ∏ i, ∑ z, (D.W (x i) (y i) z : ℝ) :=
    (Fintype.prod_sum (κ := fun _ : Fin n => Fin D.c)
      (fun i z => (D.W (x i) (y i) z : ℝ))).symm
  simp_rw [hy]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin D.b)
    (fun i y => ∑ z, (D.W (x i) y z : ℝ))]
  simp [h]

end PrimitiveDiamondNet

/-- `M` messages and two noiseless index alphabets of sizes `A` and `B`.
The destination has no access to the first hop except through these indices. -/
structure DiamondCode (D : PrimitiveDiamondNet) (n M A B : ℕ) where
  enc : Fin M → Fin n → Fin D.a
  relay1 : (Fin n → Fin D.b) → Fin A
  relay2 : (Fin n → Fin D.c) → Fin B
  dec : Fin A → Fin B → Fin M

set_option synthInstance.maxSize 512 in
instance DiamondCode.instFintype {D : PrimitiveDiamondNet} {M A B : ℕ} :
    Fintype (DiamondCode D n M A B) := derive_fintype% _

namespace DiamondCode

variable {D : PrimitiveDiamondNet} {M A B : ℕ} (C : DiamondCode D n M A B)

def successProb (m : Fin M) : ℝ :=
  ∑ y, ∑ z, if C.dec (C.relay1 y) (C.relay2 z) = m then D.blockProb (C.enc m) y z else 0

noncomputable def avgSuccess : ℝ := (M : ℝ)⁻¹ * ∑ m, C.successProb m

noncomputable def avgError : ℝ := 1 - C.avgSuccess

theorem successProb_nonneg (m : Fin M) : 0 ≤ C.successProb m := by
  refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact D.blockProb_nonneg _ _ _
  · exact le_rfl

theorem successProb_le_one (m : Fin M) : C.successProb m ≤ 1 := by
  refine le_trans ?_ (D.sum_blockProb (C.enc m)).le
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  split_ifs
  · exact le_rfl
  · exact D.blockProb_nonneg _ _ _

theorem avgSuccess_nonneg : 0 ≤ C.avgSuccess :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => C.successProb_nonneg m)

theorem avgSuccess_le_one (hM : 0 < M) : C.avgSuccess ≤ 1 := by
  rw [avgSuccess, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < M), mul_one]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => C.successProb_le_one m)

theorem avgError_nonneg (hM : 0 < M) : 0 ≤ C.avgError :=
  sub_nonneg.mpr (C.avgSuccess_le_one hM)

theorem avgError_le_one : C.avgError ≤ 1 := sub_le_self _ C.avgSuccess_nonneg

/-- At most `A * B` messages are in the image of the destination decoder. -/
theorem avgSuccess_le_volume : C.avgSuccess ≤ (A : ℝ) * B / M := by
  let S := Finset.univ.image (Function.uncurry C.dec)
  have hs : ∑ m ∈ S, C.successProb m = ∑ m, C.successProb m := by
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    have hnot (i : Fin A) (j : Fin B) : C.dec i j ≠ m :=
      fun h => hm (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, h⟩)
    simp [successProb, hnot]
  have hcard : S.card ≤ A * B := Finset.card_image_le.trans (by simp)
  rw [avgSuccess, inv_mul_eq_div, ← hs]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∑ _m ∈ S, (1 : ℝ) := Finset.sum_le_sum fun m _ => C.successProb_le_one m
    _ = (S.card : ℝ) := by simp
    _ ≤ (A : ℝ) * B := by exact_mod_cast hcard

theorem logb_le_of_avgError (hM : 0 < M) (hA : 0 < A) (hB : 0 < B)
    (he : C.avgError ≤ 1 / 2) :
    Real.logb 2 (M : ℝ) ≤ 1 + (Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)) := by
  have hs : (1 : ℝ) / 2 ≤ C.avgSuccess := by unfold avgError at he; linarith
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hvol : (M : ℝ) ≤ 2 * ((A : ℝ) * B) := by
    linarith [(le_div_iff₀ hM').mp (hs.trans C.avgSuccess_le_volume)]
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := Real.logb_le_logb_of_le h2 hM' hvol
  rwa [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one h2,
    Real.logb_mul (by positivity) (by positivity)] at h

end DiamondCode

/-- The link constraints are exact at each blocklength, even for fractional
budgets. Only the source rate and average error receive asymptotic slack. -/
def DiamondAchievable (D : PrimitiveDiamondNet) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (M A B : ℕ) (C : DiamondCode D n M A B),
        0 < M ∧ 0 < A ∧ 0 < B ∧
        Real.logb 2 (A : ℝ) ≤ n * (D.c1 : ℝ) ∧
        Real.logb 2 (B : ℝ) ≤ n * (D.c2 : ℝ) ∧
        R - ε ≤ Real.logb 2 (M : ℝ) / n ∧ C.avgError ≤ ε

/-- Supremal rate of one uniform message with vanishing average error. -/
noncomputable def DiamondCapacity (D : PrimitiveDiamondNet) : ℝ :=
  sSup {R : ℝ | DiamondAchievable D R}

theorem zero_diamondAchievable (D : PrimitiveDiamondNet) : DiamondAchievable D 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : DiamondCode D n 1 1 1 :=
    { enc := fun _ _ => ⟨0, D.a_pos⟩
      relay1 := fun _ => 0
      relay2 := fun _ => 0
      dec := fun _ _ => 0 }
  refine ⟨1, 1, 1, C, one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, Real.logb_one]
    exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr D.c1_nonneg)
  · simp only [Nat.cast_one, Real.logb_one]
    exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr D.c2_nonneg)
  · simp [hε.le]
  · have hs (m : Fin 1) : C.successProb m = 1 := by
      have hd (i j : Fin 1) : C.dec i j = m := Subsingleton.elim _ _
      simp only [DiamondCode.successProb, hd, ↓reduceIte, D.sum_blockProb]
    simp [DiamondCode.avgError, DiamondCode.avgSuccess, hs, hε.le]

theorem DiamondAchievable.le_sum {D : PrimitiveDiamondNet} {R : ℝ}
    (h : DiamondAchievable D R) : R ≤ (D.c1 : ℝ) + (D.c2 : ℝ) := by
  by_contra! hgt
  let δ := (R - ((D.c1 : ℝ) + (D.c2 : ℝ))) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgt)
  obtain ⟨N, hN⟩ := h.2 (min δ (1 / 2)) (lt_min hδ (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (1 / δ))
  obtain ⟨hNn, hlarge⟩ := max_lt_iff.mp hn
  have hNn' : N < n := by exact_mod_cast hNn
  have hn' : 0 < n := (Nat.zero_le N).trans_lt hNn'
  obtain ⟨M, A, B, C, hM, hA, hB, ha, hb, hr, he⟩ := hN n hNn'.le hn'
  have hlog := C.logb_le_of_avgError hM hA hB (he.trans (min_le_right _ _))
  have hrate := (le_div_iff₀ (Nat.cast_pos.mpr hn' : (0 : ℝ) < n)).mp
    ((sub_le_sub_left (min_le_left _ _) R).trans hr)
  rw [div_lt_iff₀ hδ] at hlarge
  dsimp [δ] at hlarge hrate
  linarith

theorem diamond_capacity_le_sum (D : PrimitiveDiamondNet) :
    DiamondCapacity D ≤ (D.c1 : ℝ) + (D.c2 : ℝ) :=
  csSup_le ⟨0, zero_diamondAchievable D⟩ fun _ h => DiamondAchievable.le_sum h

theorem DiamondAchievable.le_capacity {D : PrimitiveDiamondNet} {R : ℝ}
    (h : DiamondAchievable D R) : R ≤ DiamondCapacity D :=
  le_csSup (s := {r | DiamondAchievable D r})
    ⟨(D.c1 : ℝ) + (D.c2 : ℝ), fun _ hr => DiamondAchievable.le_sum hr⟩ h

theorem diamondCapacity_nonneg (D : PrimitiveDiamondNet) : 0 ≤ DiamondCapacity D :=
  (zero_diamondAchievable D).le_capacity

/-- Rate slack puts the supremum in the achievable set, without requiring a
finite block to attain the capacity. -/
theorem diamondCapacity_achievable (D : PrimitiveDiamondNet) :
    DiamondAchievable D (DiamondCapacity D) := by
  refine ⟨diamondCapacity_nonneg D, fun ε hε => ?_⟩
  obtain ⟨R, hR, hr⟩ := exists_lt_of_lt_csSup (s := {r | DiamondAchievable D r})
    ⟨0, zero_diamondAchievable D⟩
    (show DiamondCapacity D - ε / 2 < DiamondCapacity D from sub_lt_self _ (half_pos hε))
  obtain ⟨N, hN⟩ := hR.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨M, A, B, C, hM, hA, hB, ha, hb, hrate, he⟩ := hN n hn hn'
  exact ⟨M, A, B, C, hM, hA, hB, ha, hb, by linarith, he.trans (half_lt_self hε).le⟩

theorem diamond_saturated_iff_achievable (D : PrimitiveDiamondNet) :
    DiamondCapacity D = (D.c1 : ℝ) + (D.c2 : ℝ) ↔
      DiamondAchievable D ((D.c1 : ℝ) + (D.c2 : ℝ)) :=
  ⟨fun h => h ▸ diamondCapacity_achievable D,
    fun h => le_antisymm (diamond_capacity_le_sum D) h.le_capacity⟩

/-! ## Finite input tables -/

/-- Number of pairs, number of vertices, ordered terminal pairs, and a row-major
adjacency matrix. No topological certificate is supplied to the algorithm. -/
abbrev RawDAG := ℕ × ℕ × List (ℕ × ℕ) × List Bool

noncomputable def DAGNetwork.toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) : RawDAG := by
  classical
  exact (v, m, List.ofFn (fun i => ((e (G.src i)).val, (e (G.sink i)).val)),
    List.ofFn fun k : Fin (m * m) =>
      let ij := finProdFinEquiv.symm k
      decide (G.Edge (e.symm ij.1) (e.symm ij.2)))

theorem DAGNetwork.toRaw_terminals {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (i : Fin v) :
    (G.toRaw e).2.2.1[i.val]? = some ((e (G.src i)).val, (e (G.sink i)).val) := by
  simp [toRaw]

open scoped Classical in
theorem DAGNetwork.toRaw_edge {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (a b : G.V) :
    (G.toRaw e).2.2.2[(finProdFinEquiv (e a, e b)).val]? = some (decide (G.Edge a b)) := by
  simp only [toRaw, List.getElem?_ofFn, dite_eq_left (finProdFinEquiv (e a, e b)).isLt,
    Fin.eta, Equiv.symm_apply_apply]

theorem NetAchievableWithError.of_toRaw_eq {m : ℕ} {G H : DAGNetwork v}
    {f : G.V ≃ Fin m} {g : H.V ≃ Fin m} {z : Bool} {R : ℝ}
    (hR : NetAchievableWithError G z R) (h : G.toRaw f = H.toRaw g) :
    NetAchievableWithError H z R := by
  classical
  let e := g.trans f.symm
  have ht (i : Fin v) : e (H.src i) = G.src i ∧ e (H.sink i) = G.sink i := by
    have hi := G.toRaw_terminals f i
    rw [h, H.toRaw_terminals] at hi
    simpa [e, Equiv.symm_apply_eq, Fin.val_inj] using hi
  have he (u w : H.V) : H.Edge u w ↔ G.Edge (e u) (e w) := by
    have huv := G.toRaw_edge f (e u) (e w)
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, h, H.toRaw_edge] at huv
    exact decide_eq_decide.mp (Option.some.inj huv)
  refine ⟨hR.1, fun ε hε N => ?_⟩
  obtain ⟨t, n, C, hn, hN, hr, herr⟩ := hR.2 ε hε N
  let C' : MultiUnicastCode H t n :=
    { edge := fun a b => C.edge (e a) (e b)
      out := C.out
      edge_local := by
        intro a b hab x y hs hin
        refine C.edge_local _ _ ((he a b).mp hab) x y ?_ ?_
        · exact fun i hi => hs i (e.injective ((ht i).1.trans hi))
        · intro u hu
          obtain ⟨w, rfl⟩ := e.surjective u
          exact hin w ((he w a).mpr hu)
      out_local := by
        intro i x y hin
        apply C.out_local
        intro u hu
        obtain ⟨w, rfl⟩ := e.surjective u
        rw [← (ht i).2] at hu ⊢
        exact hin w ((he w _).mpr hu) }
  exact ⟨t, n, C', hn, hN, hr, herr⟩

/-- A table determines both rates, independently of the vertex types, their
labellings, and the topological certificates omitted from the input. -/
theorem DAGNetwork.capacities_eq_of_toRaw_eq {v' m m' : ℕ} {G : DAGNetwork v}
    {H : DAGNetwork v'} {f : G.V ≃ Fin m} {g : H.V ≃ Fin m'} (h : G.toRaw f = H.toRaw g) :
    SymmetricNetCapacity G = SymmetricNetCapacity H ∧
      ZeroErrorSymmetricNetCapacity G = ZeroErrorSymmetricNetCapacity H := by
  have hv : v = v' := congrArg Prod.fst h
  have hm : m = m' := congrArg (fun r => r.2.1) h
  subst v' m'
  have hset (z : Bool) : {R | NetAchievableWithError G z R} = {R | NetAchievableWithError H z R} :=
    Set.ext fun _ => ⟨fun hr => NetAchievableWithError.of_toRaw_eq hr h,
      fun hr => NetAchievableWithError.of_toRaw_eq hr h.symm⟩
  exact ⟨congrArg sSup (hset false), congrArg sSup (hset true)⟩

/-- Alphabet sizes and row-major joint table, then both link budgets.
Each nonnegative rational is represented by its reduced numerator and denominator. -/
abbrev RawDiamond := (ℕ × ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ)

def nonnegRatPair (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den)

theorem nonnegRatPair_div {q : ℚ} (hq : 0 ≤ q) :
    ((nonnegRatPair q).1 : ℚ) / (nonnegRatPair q).2 = q := by
  change (q.num.toNat : ℚ) / q.den = q
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), q.num_div_den]

def PrimitiveDiamondNet.toRaw (D : PrimitiveDiamondNet) : RawDiamond :=
  ((D.a, D.b, D.c, List.ofFn fun k : Fin (D.a * (D.b * D.c)) =>
    let xyz := finProdFinEquiv.symm k
    let yz := finProdFinEquiv.symm xyz.2
    nonnegRatPair (D.W xyz.1 yz.1 yz.2)), nonnegRatPair D.c1, nonnegRatPair D.c2)

theorem PrimitiveDiamondNet.toRaw_prob (D : PrimitiveDiamondNet)
    (x : Fin D.a) (y : Fin D.b) (z : Fin D.c) :
    D.toRaw.1.2.2.2[(finProdFinEquiv (x, finProdFinEquiv (y, z))).val]? =
      some (nonnegRatPair (D.W x y z)) := by
  simp only [toRaw, List.getElem?_ofFn,
    dite_eq_left (finProdFinEquiv (x, finProdFinEquiv (y, z))).isLt, Fin.eta, Equiv.symm_apply_apply]

/-! ## Effective validation and decoding of DAGs -/

namespace DAGTable

def terminal (r : RawDAG) (i : ℕ) := r.2.2.1.getD i (0, 0)

abbrev Adj (r : RawDAG) (a b : ℕ) : Prop := r.2.2.2[b + r.2.1 * a]? = some true

def levelAt (m k i : ℕ) := k / m ^ i % m

theorem terminal_toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (i : Fin v) :
    terminal (G.toRaw e) i.val = ((e (G.src i)).val, (e (G.sink i)).val) := by
  rw [terminal, List.getD_eq_getElem?_getD, G.toRaw_terminals]; rfl

theorem adj_toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (a b : Fin m) :
    Adj (G.toRaw e) a.val b.val ↔ G.Edge (e.symm a) (e.symm b) := by
  classical
  have h := G.toRaw_edge e (e.symm a) (e.symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  change (G.toRaw e).2.2.2[(finProdFinEquiv (a, b)).val]? = some true ↔ _
  rw [h, Option.some.injEq, decide_eq_true_eq]

/-- Counting vertices strictly below a given level compresses arbitrary
topological certificates to `m` base-`m` digits, even when levels tie. -/
theorem bounded_levels {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) :
    ∃ k < m ^ m, ∀ a < m, ∀ b < m, Adj (G.toRaw e) a b → levelAt m k a < levelAt m k b := by
  let lower (i : Fin m) :=
    Finset.univ.filter fun j : Fin m => G.level (e.symm j) < G.level (e.symm i)
  have self (i : Fin m) : i ∉ lower i := by simp [lower]
  let rank (i : Fin m) : Fin m :=
    ⟨(lower i).card, by simpa using Finset.card_lt_univ_of_notMem (self i)⟩
  let k := finFunctionFinEquiv rank
  have hk (i : Fin m) : levelAt m k.val i.val = (lower i).card :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply rank) i)
  refine ⟨k.val, k.isLt, fun a ha b hb hab => ?_⟩
  let i : Fin m := ⟨a, ha⟩
  let j : Fin m := ⟨b, hb⟩
  have hij := G.acyclic _ _ ((adj_toRaw G e i j).mp hab)
  change levelAt m k.val i.val < levelAt m k.val j.val
  rw [hk, hk]
  refine Finset.card_lt_card ⟨fun u hu => ?_, fun h => self i (h ?_)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans hij⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩

end DAGTable

section

open DAGTable

/-- Validate a labelled graph without requiring the input to include a
topological order. The positive-session promise is separate from validity. -/
def IsValidRawDAG (r : RawDAG) : Prop :=
  let m := r.2.1
  let p := terminal r
  r.2.2.1.length = r.1 ∧ r.2.2.2.length = m * m ∧
    (∀ i < r.1, (p i).1 < m ∧ (p i).2 < m ∧
      (∀ j < r.1, ((p i).1 = (p j).1 → i = j) ∧ ((p i).2 = (p j).2 → i = j) ∧
        (p i).1 ≠ (p j).2) ∧
      ∀ a < m, ¬ Adj r a (p i).1 ∧ ¬ Adj r (p i).2 a) ∧
    ∃ k < m ^ m, ∀ a < m, ∀ b < m, Adj r a b → levelAt m k a < levelAt m k b

instance : DecidablePred IsValidRawDAG := fun r => by
  unfold IsValidRawDAG
  infer_instance

section

open Primrec

variable {α : Type} [Primcodable α]

private theorem primrec_all_lt {n : α → ℕ} {p : ℕ → α → Prop}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun r => ∀ i < n r, p i r :=
  (hp.forall_mem_list.comp (list_range.comp hn) Primrec.id).of_eq fun _ => by simp

private theorem primrec_imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

private theorem primrec_adj {r : α → RawDAG} {a b : α → ℕ}
    (hr : Primrec r) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => Adj (r x) (a x) (b x) :=
  Primrec.eq.comp (list_getElem?.comp (snd.comp (snd.comp (snd.comp hr)))
    (nat_add.comp hb (nat_mul.comp (fst.comp (snd.comp hr)) ha))) (const (some true))

private theorem primrec_terminal : Primrec₂ terminal :=
  (list_getD (0, 0)).comp (fst.comp (snd.comp (snd.comp fst))) snd

theorem primrecPred_isValidRawDAG : PrimrecPred IsValidRawDAG := by
  have hv : Primrec fun r : RawDAG => r.1 := fst
  have hm : Primrec fun r : RawDAG => r.2.1 := fst.comp snd
  have ht : Primrec fun r : RawDAG => r.2.2.1 := fst.comp (snd.comp snd)
  have he : Primrec fun r : RawDAG => r.2.2.2 := snd.comp (snd.comp snd)
  have power : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hlevel {α : Type} [Primcodable α] {m k i : α → ℕ}
      (hm : Primrec m) (hk : Primrec k) (hi : Primrec i) :
      Primrec (fun x => levelAt (m x) (k x) (i x)) :=
    nat_mod.comp (nat_div.comp hk (power.comp hm hi)) hm
  have horder : PrimrecRel fun (k : ℕ) (r : RawDAG) => ∀ a < r.2.1, ∀ b < r.2.1,
      Adj r a b → levelAt r.2.1 k a < levelAt r.2.1 k b := by
    refine primrec_all_lt (hm.comp snd) <| primrec_all_lt (hm.comp (snd.comp snd)) ?_
    have hr : Primrec fun x : ℕ × ℕ × ℕ × RawDAG => x.2.2.2 := snd.comp (snd.comp snd)
    have hk : Primrec fun x : ℕ × ℕ × ℕ × RawDAG => x.2.2.1 := fst.comp (snd.comp snd)
    exact primrec_imp (primrec_adj hr (fst.comp snd) fst)
      (nat_lt.comp (hlevel (hm.comp hr) hk (fst.comp snd)) (hlevel (hm.comp hr) hk fst))
  refine (Primrec.eq.comp (list_length.comp ht) hv).and <|
    (Primrec.eq.comp (list_length.comp he) (nat_mul.comp hm hm)).and <|
    PrimrecPred.and (primrec_all_lt hv ?_)
      ((horder.exists_mem_list.comp (list_range.comp (power.comp hm hm)) Primrec.id).of_eq
        fun _ => by simp)
  have hi : Primrec fun x : ℕ × RawDAG => terminal x.2 x.1 := primrec_terminal.comp snd fst
  refine (nat_lt.comp (fst.comp hi) (hm.comp snd)).and <|
    (nat_lt.comp (snd.comp hi) (hm.comp snd)).and <|
    PrimrecPred.and (primrec_all_lt (hv.comp snd) ?_) (primrec_all_lt (hm.comp snd) ?_)
  · have hj : Primrec fun x : ℕ × ℕ × RawDAG => terminal x.2.2 x.1 :=
      primrec_terminal.comp (snd.comp snd) fst
    have hs := fst.comp (hi.comp (snd (α := ℕ)))
    have hd := snd.comp (hi.comp (snd (α := ℕ)))
    have hij : PrimrecPred fun x : ℕ × ℕ × RawDAG => x.2.1 = x.1 :=
      Primrec.eq.comp (fst.comp snd) fst
    exact (primrec_imp (Primrec.eq.comp hs (fst.comp hj)) hij).and <|
      (primrec_imp (Primrec.eq.comp hd (snd.comp hj)) hij).and
        (Primrec.eq.comp hs (snd.comp hj)).not
  · exact (primrec_adj (snd.comp snd) fst (fst.comp (hi.comp snd))).not.and
      (primrec_adj (snd.comp snd) (snd.comp (hi.comp snd)) fst).not

end

theorem DAGNetwork.isValid_toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) :
    IsValidRawDAG (G.toRaw e) := by
  refine ⟨List.length_ofFn, List.length_ofFn, ?_, bounded_levels G e⟩
  intro i hi
  let a : Fin v := ⟨i, hi⟩
  rw [terminal_toRaw G e a]
  refine ⟨Fin.isLt _, Fin.isLt _, ?_, ?_⟩
  · intro j hj
    let b : Fin v := ⟨j, hj⟩
    rw [terminal_toRaw G e b]
    exact ⟨fun h => congrArg Fin.val (G.src_injective (e.injective (Fin.ext h))),
      fun h => congrArg Fin.val (G.sink_injective (e.injective (Fin.ext h))),
      fun h => G.src_ne_sink a b (e.injective (Fin.ext h))⟩
  · intro u hu
    let w : Fin m := ⟨u, hu⟩
    rw [adj_toRaw G e w (e (G.src a)), adj_toRaw G e (e (G.sink a)) w,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨G.no_in_src _ _, G.no_out_sink _ _⟩

abbrev RawDAGNetwork := {r : RawDAG // IsValidRawDAG r}

instance : Primcodable RawDAGNetwork := Primcodable.subtype primrecPred_isValidRawDAG

def DAGNetwork.ofValidRaw (s : RawDAGNetwork) : DAGNetwork s.val.1 :=
  let r := s.val
  let h := s.property.2.2.1
  let hk := s.property.2.2.2
  { V := Fin r.2.1
    src := fun i => ⟨(terminal r i).1, (h i i.isLt).1⟩
    sink := fun i => ⟨(terminal r i).2, (h i i.isLt).2.1⟩
    src_injective := fun {i j} he =>
      Fin.ext (((h i i.isLt).2.2.1 j j.isLt).1 (congrArg Fin.val he))
    sink_injective := fun {i j} he =>
      Fin.ext (((h i i.isLt).2.2.1 j j.isLt).2.1 (congrArg Fin.val he))
    src_ne_sink := fun i j he => ((h i i.isLt).2.2.1 j j.isLt).2.2 (congrArg Fin.val he)
    Edge := fun a b => Adj r a b
    level := fun a => levelAt r.2.1 (Nat.find hk) a
    acyclic := fun a b => (Nat.find_spec hk).2 a a.isLt b b.isLt
    no_in_src := fun i a => ((h i i.isLt).2.2.2 a a.isLt).1
    no_out_sink := fun i b => ((h i i.isLt).2.2.2 b b.isLt).2 }

theorem DAGNetwork.toRaw_ofValidRaw (s : RawDAGNetwork) :
    (ofValidRaw s).toRaw (Equiv.refl (Fin s.val.2.1)) = s.val := by
  classical
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply List.ext_getElem (List.length_ofFn.trans s.property.1.symm)
    intro i h₁ h₂
    rw [List.getElem_ofFn]
    change terminal s.val i = _
    rw [terminal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]; rfl
  · apply List.ext_getElem (List.length_ofFn.trans s.property.2.1.symm)
    intro i h₁ h₂
    rw [List.getElem_ofFn]
    let k : Fin (s.val.2.1 * s.val.2.1) := ⟨i, h₂.trans_eq s.property.2.1⟩
    let p : Fin s.val.2.1 × Fin s.val.2.1 := finProdFinEquiv.symm k
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    change s.val.2.2.2[(finProdFinEquiv p).val]? = some true ↔ _
    rw [show finProdFinEquiv p = k from finProdFinEquiv.apply_symm_apply k]
    simp only [k, List.getElem?_eq_getElem h₂, Option.some.injEq]

theorem isValidRawDAG_iff (r : RawDAG) :
    IsValidRawDAG r ↔ ∃ (G : DAGNetwork r.1) (e : G.V ≃ Fin r.2.1), G.toRaw e = r := by
  refine ⟨fun h => ⟨_, _, DAGNetwork.toRaw_ofValidRaw ⟨r, h⟩⟩, ?_⟩
  rintro ⟨G, e, he⟩
  exact he ▸ G.isValid_toRaw e

instance (s : RawDAGNetwork) : DecidableEq (DAGNetwork.ofValidRaw s).V :=
  inferInstanceAs (DecidableEq (Fin s.val.2.1))

instance (s : RawDAGNetwork) : DecidableRel (DAGNetwork.ofValidRaw s).Edge :=
  fun a b : Fin s.val.2.1 => inferInstanceAs (Decidable (Adj s.val a b))

end

/-! ## Effective validation and decoding of rational diamonds -/

namespace DiamondTable

def Reduced (p : ℕ × ℕ) : Prop := 0 < p.2 ∧ p.1.Coprime p.2

open Primrec in
theorem primrec_reduced : PrimrecPred Reduced := by
  have bad : PrimrecRel fun (d : ℕ) (p : ℕ × ℕ) =>
      p.1 % d = 0 ∧ p.2 % d = 0 ∧ d ≠ 1 :=
    (Primrec.eq.comp (nat_mod.comp (fst.comp snd) fst) (const 0)).and <|
    (Primrec.eq.comp (nat_mod.comp (snd.comp snd) fst) (const 0)).and
      (Primrec.eq.comp fst (const 1)).not
  have den : Primrec fun p : ℕ × ℕ => p.2 := snd
  refine ((nat_lt.comp (const 0) den).and
    (bad.exists_mem_list.comp (list_range.comp (succ.comp den)) Primrec.id).not).of_eq ?_
  intro p
  simp only [Reduced, Nat.coprime_iff_gcd_eq_one, List.mem_range, Nat.lt_succ_iff,
    ← Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun hp => ⟨fun h => ?_, fun hg => ?_⟩
  · by_contra hg
    exact h ⟨_, Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_left _ _,
      Nat.gcd_dvd_right _ _, hg⟩
  · rintro ⟨d, _, h₁, h₂, hd⟩
    exact hd (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd h₁ h₂))

def value (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2

theorem reduced_pair {q : ℚ} (hq : 0 ≤ q) : Reduced (nonnegRatPair q) := by
  have he : q.num.toNat = q.num.natAbs := by
    have := Rat.num_nonneg.mpr hq
    omega
  exact ⟨q.den_pos, by simpa [nonnegRatPair, he] using q.reduced⟩

theorem pair_value {p : ℕ × ℕ} (hp : Reduced p) : nonnegRatPair (value p) = p := by
  let q : ℚ := ⟨p.1, p.2, hp.1.ne', by simpa using hp.2⟩
  have he : value p = q := by
    unfold value
    rw [← Int.cast_natCast]
    exact q.num_div_den
  rw [he]
  simp [nonnegRatPair, q]

def addPair (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 * q.2 + p.2 * q.1, p.2 * q.2)

open Primrec in
private theorem primrec_addPair : Primrec₂ addPair :=
  (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
    (nat_mul.comp (snd.comp fst) (fst.comp snd))).pair
      (nat_mul.comp (snd.comp fst) (snd.comp snd))

private theorem value_addPair {p q : ℕ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    value (addPair p q) = value p + value q := by
  simp only [value, addPair, Nat.cast_mul, Nat.cast_add]
  exact (div_add_div _ _ (by positivity) (by positivity)).symm

def total (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldr addPair (0, 1)

def UnitSum (l : List (ℕ × ℕ)) : Prop := (total l).1 = (total l).2

open Primrec in
theorem primrec_unitSum : PrimrecPred UnitSum := by
  have htotal : Primrec total := list_foldr Primrec.id (const (0, 1))
    (primrec_addPair.comp (fst.comp snd) (snd.comp snd)).to₂
  exact Primrec.eq.comp (fst.comp htotal) (snd.comp htotal)

theorem unitSum_iff {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, Reduced p) :
    UnitSum l ↔ (l.map value).sum = 1 := by
  have ht : 0 < (total l).2 ∧ value (total l) = (l.map value).sum := by
    induction l with
    | nil => simp [total, value]
    | cons p l ih =>
      have hp := (h p List.mem_cons_self).1
      obtain ⟨hd, hv⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      rw [List.map_cons, List.sum_cons, ← hv]
      change 0 < p.2 * (total l).2 ∧ value (addPair p (total l)) = _
      exact ⟨Nat.mul_pos hp hd, value_addPair hp hd⟩
  rw [← ht.2, value, div_eq_iff (Nat.cast_ne_zero.mpr ht.1.ne'), one_mul, Nat.cast_inj]
  rfl

def entry {a b c : ℕ} {l : List (ℕ × ℕ)} (hl : l.length = a * (b * c))
    (x : Fin a) (y : Fin b) (z : Fin c) : ℕ × ℕ :=
  l[(finProdFinEquiv (x, finProdFinEquiv (y, z))).val]'(by rw [hl]; exact Fin.isLt _)

theorem row_iff {a b c : ℕ} {l : List (ℕ × ℕ)} (hl : l.length = a * (b * c))
    (h : ∀ p ∈ l, Reduced p) (x : Fin a) :
    UnitSum ((l.drop ((b * c) * x.val)).take (b * c)) ↔
      ∑ y, ∑ z, value (entry hl x y z) = 1 := by
  let g (j : Fin (b * c)) :=
    l[(finProdFinEquiv (x, j)).val]'(by rw [hl]; exact Fin.isLt _)
  have he : (l.drop ((b * c) * x.val)).take (b * c) = List.ofFn g := by
    apply List.ext_getElem
    · have hx := Nat.mul_le_mul_left (b * c) x.isLt
      rw [Nat.mul_succ, Nat.mul_comm _ a] at hx
      simp only [List.length_take, List.length_drop, List.length_ofFn, hl]
      omega
    · intro j h₁ h₂
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, g]
      congr 1
      exact Nat.add_comm _ _
  rw [unitSum_iff (fun p hp => h p (List.mem_of_mem_drop (List.mem_of_mem_take hp))), he,
    List.map_ofFn, List.sum_ofFn, ← Equiv.sum_comp (finProdFinEquiv (m := b) (n := c)),
    Fintype.sum_prod_type]
  rfl

end DiamondTable

section

open DiamondTable

/-- Syntactic validity is decidable independently of any capacity computation.
Rows are normalized by exact fraction addition without a real-number oracle. -/
def IsValidRawDiamond (r : RawDiamond) : Prop :=
  let w := r.1.2.1 * r.1.2.2.1
  let l := r.1.2.2.2
  0 < r.1.1 ∧ 0 < r.1.2.1 ∧ 0 < r.1.2.2.1 ∧ l.length = r.1.1 * w ∧
    Reduced r.2.1 ∧ Reduced r.2.2 ∧ (∀ p ∈ l, Reduced p) ∧
    ∀ x ∈ List.range r.1.1, UnitSum ((l.drop (w * x)).take w)

instance : DecidablePred IsValidRawDiamond := fun r => by
  unfold IsValidRawDiamond Reduced UnitSum
  infer_instance

open Primrec in
theorem primrecPred_isValidRawDiamond : PrimrecPred IsValidRawDiamond := by
  have ha : Primrec fun r : RawDiamond => r.1.1 := fst.comp fst
  have hb : Primrec fun r : RawDiamond => r.1.2.1 := fst.comp (snd.comp fst)
  have hc : Primrec fun r : RawDiamond => r.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hl : Primrec fun r : RawDiamond => r.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hw := nat_mul.comp hb hc
  have hrow : PrimrecRel fun (x : ℕ) (r : RawDiamond) =>
      let w := r.1.2.1 * r.1.2.2.1
      UnitSum ((r.1.2.2.2.drop (w * x)).take w) :=
    primrec_unitSum.comp (list_take.comp (hw.comp snd)
      (list_drop.comp (nat_mul.comp (hw.comp snd) fst) (hl.comp snd)))
  exact (nat_lt.comp (const 0) ha).and <| (nat_lt.comp (const 0) hb).and <|
    (nat_lt.comp (const 0) hc).and <|
    (Primrec.eq.comp (list_length.comp hl) (nat_mul.comp ha hw)).and <|
    (primrec_reduced.comp (fst.comp snd)).and <| (primrec_reduced.comp (snd.comp snd)).and <|
    (primrec_reduced.forall_mem_list.comp hl).and
      (hrow.forall_mem_list.comp (list_range.comp ha) Primrec.id)

theorem PrimitiveDiamondNet.isValid_toRaw (D : PrimitiveDiamondNet) :
    IsValidRawDiamond D.toRaw := by
  have h : ∀ p ∈ D.toRaw.1.2.2.2, Reduced p := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact reduced_pair (D.W_nonneg _ _ _)
  refine ⟨D.a_pos, D.b_pos, D.c_pos, List.length_ofFn, reduced_pair D.c1_nonneg,
    reduced_pair D.c2_nonneg, h, fun i hi => ?_⟩
  let x : Fin D.a := ⟨i, List.mem_range.mp hi⟩
  refine (row_iff (b := D.b) (c := D.c) List.length_ofFn h x).mpr ?_
  simp only [entry, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  exact (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    nonnegRatPair_div (D.W_nonneg x y z)).trans (D.W_sum_one x)

def PrimitiveDiamondNet.ofValidRaw : {r : RawDiamond // IsValidRawDiamond r} → PrimitiveDiamondNet
  | ⟨((a, b, c, _), p, q), h⟩ =>
    let hl := h.2.2.2.1
    let rows := h.2.2.2.2.2.2
    { a := a
      b := b
      c := c
      a_pos := h.1
      b_pos := h.2.1
      c_pos := h.2.2.1
      W := fun x y z => value (entry hl x y z)
      W_nonneg := by intros; unfold value; positivity
      W_sum_one := fun x => (row_iff hl rows.1 x).mp (rows.2 _ (List.mem_range.mpr x.isLt))
      c1 := value p
      c2 := value q
      c1_nonneg := by unfold value; positivity
      c2_nonneg := by unfold value; positivity }

theorem PrimitiveDiamondNet.toRaw_ofValidRaw (s : {r : RawDiamond // IsValidRawDiamond r}) :
    (ofValidRaw s).toRaw = s.val := by
  rcases s with ⟨⟨⟨a, b, c, l⟩, p, q⟩, _, _, _, hl, hp, hq, h, _⟩
  simp only [ofValidRaw, toRaw, pair_value hp, pair_value hq, Prod.mk.injEq, true_and, and_true]
  apply List.ext_getElem (List.length_ofFn.trans hl.symm)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, entry, Prod.mk.eta]
  refine (pair_value (h _ (List.getElem_mem _))).trans ?_
  congr 1
  let e : (Fin a × Fin b × Fin c) ≃ Fin (a * (b * c)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  exact congrArg Fin.val (e.apply_symm_apply ⟨i, h₂.trans_eq hl⟩)

theorem isValidRawDiamond_iff (r : RawDiamond) :
    IsValidRawDiamond r ↔ ∃ D : PrimitiveDiamondNet, D.toRaw = r := by
  refine ⟨fun h => ⟨_, PrimitiveDiamondNet.toRaw_ofValidRaw ⟨r, h⟩⟩, ?_⟩
  rintro ⟨D, rfl⟩
  exact D.isValid_toRaw

def PrimitiveDiamondNet.equivValidRaw :
    PrimitiveDiamondNet ≃ {r : RawDiamond // IsValidRawDiamond r} where
  toFun D := ⟨D.toRaw, D.isValid_toRaw⟩
  invFun := ofValidRaw
  left_inv D := by
    cases D with
    | mk a b c ha hb hc W hW hs c₁ c₂ h₁ h₂ =>
      dsimp only [ofValidRaw, toRaw]
      congr 1
      · funext x y z
        simp only [entry, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
        exact nonnegRatPair_div (hW _ _ _)
      · exact nonnegRatPair_div h₁
      · exact nonnegRatPair_div h₂
  right_inv s := Subtype.ext (toRaw_ofValidRaw s)

theorem PrimitiveDiamondNet.toRaw_injective : Function.Injective PrimitiveDiamondNet.toRaw :=
  fun _ _ h => PrimitiveDiamondNet.equivValidRaw.injective (Subtype.ext h)

instance : Primcodable {r : RawDiamond // IsValidRawDiamond r} :=
  Primcodable.subtype primrecPred_isValidRawDiamond

instance : Primcodable PrimitiveDiamondNet :=
  Primcodable.ofEquiv _ PrimitiveDiamondNet.equivValidRaw

theorem PrimitiveDiamondNet.encode_eq (D : PrimitiveDiamondNet) :
    Encodable.encode D = Encodable.encode D.toRaw := rfl

theorem PrimitiveDiamondNet.primrec_toRaw : Primrec PrimitiveDiamondNet.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

theorem PrimitiveDiamondNet.computable_iff {α : Type*} [Primcodable α] (f : α → PrimitiveDiamondNet) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff, ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

end

/-! ## Uniform decision and approximation problems -/

/-- A single total algorithm must work for all positive user counts and labellings.
Only its answers on networks satisfying the unit upper bound are constrained. -/
def DAGThresholdUndecidableFor (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ¬ ∃ d : RawDAG → Bool, Computable d ∧
    ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → cap G ≤ 1 →
      (d (G.toRaw e) = true ↔ cap G = 1)

def DAGThresholdUndecidable : Prop := DAGThresholdUndecidableFor SymmetricNetCapacity

def ZeroErrorDAGThresholdUndecidable : Prop :=
  DAGThresholdUndecidableFor ZeroErrorSymmetricNetCapacity

/-- This formulation permits divergence off the promise. The unit-sink
construction below proves equivalence for both operational capacities. -/
def DAGPromiseThresholdUndecidableFor (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ¬ ∃ d : RawDAG →. Bool, Partrec d ∧
    ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → cap G ≤ 1 →
      ∃ b ∈ d (G.toRaw e), b = true ↔ cap G = 1

theorem DAGPromiseThresholdUndecidableFor.total {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (h : DAGPromiseThresholdUndecidableFor cap) : DAGThresholdUndecidableFor cap := by
  rintro ⟨d, hd, hspec⟩
  exact h ⟨_, hd.partrec, fun G e hv hp => ⟨_, Part.mem_some _, hspec G e hv hp⟩⟩

def DAGPromiseThresholdUndecidable : Prop :=
  DAGPromiseThresholdUndecidableFor SymmetricNetCapacity

def ZeroErrorDAGPromiseThresholdUndecidable : Prop :=
  DAGPromiseThresholdUndecidableFor ZeroErrorSymmetricNetCapacity

/-- Decide exact saturation of the last cut, not approximate equality. -/
def DiamondSaturationUndecidable : Prop :=
  ¬ ∃ d : RawDiamond → Bool, Computable d ∧ ∀ D : PrimitiveDiamondNet,
    d D.toRaw = true ↔ DiamondCapacity D = (D.c1 : ℝ) + (D.c2 : ℝ)

/-- A numerical algorithm returns a dyadic numerator at the requested precision.
There is no unit-capacity promise in this problem. -/
def DAGOracleFor (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) (f : RawDAG → ℕ → ℕ) : Prop :=
  Computable₂ f ∧ ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ p : ℕ,
    |(f (G.toRaw e) p : ℝ) / 2 ^ p - cap G| ≤ (1 : ℝ) / 2 ^ p

def DAGNumericalUncomputableFor (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ¬ ∃ f, DAGOracleFor cap f

def DAGNumericalUncomputable : Prop := DAGNumericalUncomputableFor SymmetricNetCapacity

def ZeroErrorDAGNumericalUncomputable : Prop :=
  DAGNumericalUncomputableFor ZeroErrorSymmetricNetCapacity

def DiamondOracle (f : RawDiamond → ℕ → ℕ) : Prop :=
  Computable₂ f ∧ ∀ (D : PrimitiveDiamondNet) (m : ℕ),
    |(f D.toRaw m : ℝ) / 2 ^ m - DiamondCapacity D| ≤ (1 : ℝ) / 2 ^ m

def DiamondNumericalUncomputable : Prop := ¬ ∃ f, DiamondOracle f

abbrev NoDiamondApproximationScheme := DiamondNumericalUncomputable

/-- Signed rational output `(negative, numerator, denominator - 1)`. -/
abbrev RawEstimate := Bool × ℕ × ℕ

noncomputable def estimateValue (q : RawEstimate) : ℝ :=
  let x := (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  if q.1 then -x else x

/-- The stronger, fixed-additive-error problem allows a different algorithm
for each tolerance, but requires uniformity over the network instances. -/
def DiamondCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RawDiamond → RawEstimate,
    Computable f ∧ ∀ D : PrimitiveDiamondNet,
      |estimateValue (f D.toRaw) - DiamondCapacity D| ≤ ε

def DAGCapacityUncomputableFor (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RawDAG → RawEstimate, Computable f ∧
    ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      |estimateValue (f (G.toRaw e)) - cap G| ≤ ε

def DAGCapacityUncomputable : Prop := DAGCapacityUncomputableFor SymmetricNetCapacity

def ZeroErrorDAGCapacityUncomputable : Prop :=
  DAGCapacityUncomputableFor ZeroErrorSymmetricNetCapacity

/-! ### Strict shortfalls versus exact equality

An oracle's upper endpoint eventually certifies every strict shortfall.
At equality the integer test never succeeds; no separation is assumed. -/

private theorem dyadic_upper_lt_iff (m p a b : ℕ) (hb : 0 < b) :
    (m + 1) * b < a * 2 ^ p ↔ (m : ℝ) / 2 ^ p + 1 / 2 ^ p < (a : ℝ) / b := by
  rw [← Nat.cast_lt (α := ℝ), ← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rfl

private theorem lt_rat_iff_of_dyadic {x : ℝ} {f : ℕ → ℕ}
    (h : ∀ p, |(f p : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p) (a b : ℕ) (hb : 0 < b) :
    x < (a : ℝ) / b ↔ ∃ p, (f p + 1) * b < a * 2 ^ p := by
  have test (p : ℕ) := dyadic_upper_lt_iff (f p) p a b hb
  constructor
  · intro hlt
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (2 / ((a : ℝ) / b - x)) (by norm_num : (1 : ℝ) < 2)
    have he : 1 / (2 : ℝ) ^ p + 1 / 2 ^ p < (a : ℝ) / b - x := by
      rw [← add_div, one_add_one_eq_two, div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp hp
    exact ⟨p, (test p).mpr (by linarith only [he, (abs_le.mp (h p)).2])⟩
  · rintro ⟨p, hp⟩
    linarith only [(test p).mp hp, (abs_le.mp (h p)).1]

theorem DAGOracleFor.lt_one_iff {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ} {f : RawDAG → ℕ → ℕ}
    (h : DAGOracleFor cap f) {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (hv : 0 < v) :
    cap G < 1 ↔ ∃ p, f (G.toRaw e) p + 1 < 2 ^ p := by
  simpa using lt_rat_iff_of_dyadic (h.2 G e hv) 1 1 one_pos

theorem DiamondOracle.lt_sum_iff {f : RawDiamond → ℕ → ℕ} (h : DiamondOracle f)
    (D : PrimitiveDiamondNet) :
    DiamondCapacity D < (D.c1 : ℝ) + (D.c2 : ℝ) ↔
      ∃ p, (f D.toRaw p + 1) * (D.c1 + D.c2).den < (D.c1 + D.c2).num.toNat * 2 ^ p := by
  have hsum := congrArg ((↑) : ℚ → ℝ) (nonnegRatPair_div (add_nonneg D.c1_nonneg D.c2_nonneg))
  push_cast at hsum
  rw [← hsum]
  exact lt_rat_iff_of_dyadic (h.2 D) _ _ (D.c1 + D.c2).den_pos

/-! ### Equivalence with rational approximation on valid inputs

The dyadic convention does not restrict the algorithms. At scale `s = 2^p`,
query a signed rational scheme at `2 * s`, then round `s` times its magnitude.
Taking the magnitude cannot increase the error at a nonnegative capacity. -/

private def roundEstimate (s : ℕ) (q : RawEstimate) : ℕ :=
  (2 * (s * q.2.1) + (q.2.2 + 1)) / (2 * (q.2.2 + 1))

open Primrec in
private theorem primrec_roundEstimate : Primrec₂ roundEstimate := by
  have ha : Primrec (fun p : ℕ × RawEstimate => p.1 * p.2.2.1) :=
    nat_mul.comp fst (fst.comp (snd.comp snd))
  have hb : Primrec (fun p : ℕ × RawEstimate => p.2.2.2 + 1) := succ.comp (snd.comp (snd.comp snd))
  exact nat_div.comp (nat_add.comp (nat_mul.comp (const 2) ha) hb) (nat_mul.comp (const 2) hb)

private theorem roundEstimate_spec {s : ℕ} {q : RawEstimate} {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (h : |estimateValue q - x| ≤ 1 / (2 * (s : ℝ))) :
    |(roundEstimate s q : ℝ) / s - x| ≤ 1 / (s : ℝ) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmag : |estimateValue q| = (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) := by
    unfold estimateValue
    split <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ q.2.1 / ((q.2.2 : ℝ) + 1))]
  have hscaled : |(s : ℝ) * |estimateValue q| - s * x| ≤ 1 / 2 := by
    have hm := (abs_abs_sub_abs_le _ _).trans h
    rw [abs_of_nonneg hx] at hm
    rw [← mul_sub, abs_mul, abs_of_pos hs']
    refine (mul_le_mul_of_nonneg_left hm hs'.le).trans_eq ?_
    field_simp
  have hr : |(s : ℝ) * |estimateValue q| - (roundEstimate s q : ℝ)| ≤ 1 / 2 := by
    have he : (s : ℝ) * |estimateValue q| + 1 / 2 =
        ((2 * (s * q.2.1) + (q.2.2 + 1) : ℕ) : ℝ) / ((2 * (q.2.2 + 1) : ℕ) : ℝ) := by
      rw [hmag]
      push_cast
      field_simp
    have hr := abs_sub_round ((s : ℝ) * |estimateValue q|)
    rw [round_eq, he, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv,
      Int.cast_natCast] at hr
    exact hr
  rw [div_sub' hs'.ne', abs_div, abs_of_pos hs', div_le_div_iff_of_pos_right hs']
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add hr hscaled).trans (by norm_num))

section

variable {α β : Type} [Primcodable α] [Primcodable β] {toRaw : α → β}

private theorem computable_two_pow : Computable (fun p : ℕ => 2 ^ p) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp (Computable.const 2) Computable.id

private theorem rational_of_dyadic (ht : Primrec toRaw) {f : β → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ g : α → ℕ → RawEstimate, Computable₂ g ∧ ∀ (a : α) (x : ℝ),
      (∀ p : ℕ, |(f (toRaw a) p : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p) →
      ∀ k : ℕ, |estimateValue (g a k) - x| ≤ 1 / ((k : ℝ) + 1) := by
  refine ⟨fun a k => (false, f (toRaw a) k, 2 ^ k - 1), ?_, fun a x h k => ?_⟩
  · have hnum := hf.comp (ht.to_comp.comp (Computable.fst (β := ℕ))) Computable.snd
    exact ((Computable.const false).pair (hnum.pair
      (Primrec.nat_sub.to_comp.comp (computable_two_pow.comp Computable.snd) (Computable.const 1)))).to₂
  · simp only [estimateValue, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_one, sub_add_cancel, Nat.cast_pow, Nat.cast_ofNat]
    exact (h k).trans (one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k)))))

private theorem dyadic_of_rational (ht : ∀ a, Encodable.encode a = Encodable.encode (toRaw a))
    {f : α → ℕ → RawEstimate} (hf : Computable₂ f) :
    ∃ g : β → ℕ → ℕ, Computable₂ g ∧ ∀ (a : α) (x : ℝ), 0 ≤ x →
      (∀ k : ℕ, |estimateValue (f a k) - x| ≤ 1 / ((k : ℝ) + 1)) →
      ∀ p : ℕ, |(g (toRaw a) p : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p := by
  have hs : Computable fun t : α × ℕ => 2 ^ t.2 := computable_two_pow.comp Computable.snd
  have hq := hf.comp Computable.fst (Primrec.nat_mul.to_comp.comp (Computable.const 2) hs)
  have hg := (primrec_roundEstimate.to_comp.comp hs hq).to₂
  have hd : Computable fun t : β × ℕ => Encodable.decode (α := α) (Encodable.encode t.1) :=
    Computable.decode.comp (Computable.encode.comp Computable.fst)
  refine ⟨_, (hd.option_casesOn (Computable.const 0)
    (hg.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂, fun a x hx h p => ?_⟩
  simp only [← ht, Encodable.encodek]
  have hq' : |estimateValue (f a (2 * 2 ^ p)) - x| ≤ 1 / (2 * ((2 ^ p : ℕ) : ℝ)) := by
    refine (h _).trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact le_add_of_nonneg_right zero_le_one
  simpa using roundEstimate_spec (Nat.two_pow_pos p) hx hq'

end

/-- For either error convention, the oracle can equivalently take validated
DAG tables and return signed rational estimates of precision `1 / (k + 1)`. -/
theorem DAGNumericalUncomputableFor.iff_no_rational_scheme
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ} (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G) :
    DAGNumericalUncomputableFor cap ↔
      ¬ ∃ f : RawDAGNetwork → ℕ → RawEstimate, Computable₂ f ∧
        ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ k : ℕ,
          |estimateValue (f ⟨G.toRaw e, G.isValid_toRaw e⟩ k) - cap G| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨g, hg, hgood⟩ := dyadic_of_rational (toRaw := fun r : RawDAGNetwork => r.val)
      (fun _ => rfl) hf
    exact h ⟨g, hg, fun G e hv => hgood ⟨_, G.isValid_toRaw e⟩ _ (hnn G) (hs G e hv)⟩
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨g, hg, hgood⟩ := rational_of_dyadic
      (Primrec.subtype_val (hp := primrecPred_isValidRawDAG)) hf
    exact h ⟨g, hg, fun G e hv => hgood ⟨_, G.isValid_toRaw e⟩ _ (hs G e hv)⟩

/-- The raw dyadic problem is equivalent to the signed rational approximation
problem with the network itself as input, without an oracle for malformed tables. -/
theorem diamondNumericalUncomputable_iff_no_rational_scheme :
    DiamondNumericalUncomputable ↔
      ¬ ∃ f : PrimitiveDiamondNet → ℕ → RawEstimate, Computable₂ f ∧
        ∀ (D : PrimitiveDiamondNet) (k : ℕ),
          |estimateValue (f D k) - DiamondCapacity D| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨g, hg, hgood⟩ := dyadic_of_rational PrimitiveDiamondNet.encode_eq hf
    exact h ⟨g, hg, fun D => hgood D _ (diamondCapacity_nonneg D) (hs D)⟩
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨g, hg, hgood⟩ := rational_of_dyadic PrimitiveDiamondNet.primrec_toRaw hf
    exact h ⟨g, hg, fun D => hgood D _ (hs D)⟩

/-! ### Enforcing the unit upper bound without deciding it -/

namespace DAGNetwork

/-- Move each demand one unit edge downstream. The former sinks are now relays. -/
def withUnitSinks (G : DAGNetwork v) : DAGNetwork v where
  V := G.V ⊕ Fin v
  src i := Sum.inl (G.src i)
  sink := Sum.inr
  src_injective := Sum.inl_injective.comp G.src_injective
  sink_injective := Sum.inr_injective
  src_ne_sink := by intros _ _ h; cases h
  Edge
    | .inl a, .inl b => G.Edge a b
    | .inl a, .inr i => a = G.sink i
    | .inr _, _ => False
  level := Sum.elim G.level fun i => G.level (G.sink i) + 1
  acyclic := by
    rintro (a|i) (b|j) h
    · exact G.acyclic a b h
    · change a = G.sink j at h
      subst a
      exact Nat.lt_succ_self _
    · cases h
    · cases h
  no_in_src := by
    rintro i (a|j) h
    · exact G.no_in_src i a h
    · cases h
  no_out_sink := by intros _ _ h; cases h

variable {G : DAGNetwork v}

private def forward (C : MultiUnicastCode G t n) {l : ℕ}
    (wire : NetBits n ↪ NetBits l) (msg : NetBits t ↪ NetBits l) :
    MultiUnicastCode G.withUnitSinks t l where
  edge
    | .inl a, .inl b, x => wire (C.edge a b x)
    | .inl _, .inr i, x => msg (C.out i x)
    | .inr _, _, _ => 0
  out := C.out
  edge_local := by
    rintro (a|i) (b|j) h x y hs hi
    · exact congrArg wire (C.edge_local a b h x y (fun i e => hs i (congrArg Sum.inl e))
        (fun u hu => wire.injective (hi (.inl u) hu)))
    · change a = G.sink j at h
      subst a
      exact congrArg msg (C.out_local j x y fun u hu => wire.injective (hi (.inl u) hu))
    · cases h
    · cases h
  out_local := fun i _ _ hi => msg.injective (hi (.inl (G.sink i)) rfl)

private theorem out_eq_of_last_edge_eq (C : MultiUnicastCode G.withUnitSinks t n) (i : Fin v)
    (x y : NetMsgs v t)
    (h : C.edge (.inl (G.sink i)) (.inr i) x = C.edge (.inl (G.sink i)) (.inr i) y) :
    C.out i x = C.out i y := by
  apply C.out_local
  rintro (u|j) hu
  · change u = G.sink i at hu
    subst u
    exact h
  · cases hu

private def contract (C : MultiUnicastCode G.withUnitSinks t n) : MultiUnicastCode G t n where
  edge a b := C.edge (.inl a) (.inl b)
  out := C.out
  edge_local := by
    intro a b h x y hs hi
    refine C.edge_local (.inl a) (.inl b) h x y (fun i e => hs i (Sum.inl.inj e)) ?_
    rintro (u|j) hu
    · exact hi u hu
    · cases hu
  out_local := by
    intro i x y hi
    apply out_eq_of_last_edge_eq C
    refine C.edge_local (.inl (G.sink i)) (.inr i) rfl x y
      (fun j hj => (G.src_ne_sink j i (Sum.inl.inj hj)).elim) ?_
    rintro (u|j) hu
    · exact hi u hu
    · cases hu

/-- The added edges cap the rate, preserving all achievable rates up to one.
Forwarding uses the longer of the message and wire lengths, without changing
the set of successful tuples. No finite code attaining the supremum is needed. -/
theorem capacity_withUnitSinks (G : DAGNetwork v) (hv : 0 < v) (z : Bool) :
    sSup {R | NetAchievableWithError G.withUnitSinks z R} =
      min 1 (sSup {R | NetAchievableWithError G z R}) := by
  have hb := netAchievable_bddAbove G hv z
  refine le_antisymm (csSup_le ⟨0, zero_netAchievable _ _⟩ ?_)
    (le_csSup (netAchievable_bddAbove _ hv z) ?_)
  · intro R hR
    refine le_min ?_ (le_csSup hb ⟨hR.1, fun ε hε N => ?_⟩)
    · rw [← Nat.cast_one (R := ℝ)]
      refine rate_le_of_message_bound hR ?_
      intro t n C he
      rw [mul_one]
      exact C.message_length_le_of_observations hv he
        (fun x i => C.edge (.inl (G.sink i)) (.inr i) x)
        (out_eq_of_last_edge_eq C) (card_netBits n)
    · obtain ⟨t, n, C, hn, hN, hr, he⟩ := hR.2 ε hε N
      exact ⟨t, n, contract C, hn, hN, hr, he⟩
  · have h := (netAchievableWithError_iff G hv z _).mpr
      ⟨le_csSup hb (zero_netAchievable G z), le_rfl⟩
    refine ⟨le_min zero_le_one h.1, fun ε hε N => ?_⟩
    obtain ⟨t, n, C, hn, hN, hr, he⟩ := h.2 ε hε N
    have emb {u : ℕ} (hu : u ≤ max n t) : Nonempty (NetBits u ↪ NetBits (max n t)) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [card_netBits, card_netBits]
      exact Nat.pow_le_pow_right (by decide) hu
    obtain ⟨wire⟩ := emb (le_max_left n t)
    obtain ⟨msg⟩ := emb (le_max_right n t)
    refine ⟨t, max n t, forward C wire msg, hn.trans_le (le_max_left _ _),
      hN.trans (le_max_left _ _), ?_, he⟩
    rcases le_total t n with htn | hnt
    · rw [max_eq_left htn]
      exact (sub_le_sub (min_le_right _ _) le_rfl).trans hr
    · rw [max_eq_right hnt, div_self (Nat.cast_ne_zero.mpr (hn.trans_le hnt).ne')]
      exact (sub_le_self _ hε.le).trans (min_le_left _ _)

end DAGNetwork

namespace DAGTable

open Primrec

def unitSinkEdge (r : RawDAG) (a b : ℕ) : Bool :=
  if a < r.2.1 then
    if b < r.2.1 then decide (Adj r a b) else decide (a = (terminal r (b - r.2.1)).2)
  else false

/-- Keep the old numbers and append the new sinks in demand order. -/
def withUnitSinks (r : RawDAG) : RawDAG :=
  let d := r.2.1 + r.1
  (r.1, d, List.ofFn (fun i : Fin r.1 => ((terminal r i).1, r.2.1 + i)),
    List.ofFn fun k : Fin (d * d) => unitSinkEdge r (k.val / d) (k.val % d))

private theorem primrec_ofFn {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun r => List.ofFn fun i : Fin (n r) => f r i.val :=
  (list_map (list_range.comp hn) hf).of_eq fun _ =>
    List.ext_getElem (by simp) (by intros; simp)

theorem primrec_withUnitSinks : Primrec withUnitSinks := by
  have hv : Primrec fun r : RawDAG => r.1 := fst
  have hm : Primrec fun r : RawDAG => r.2.1 := fst.comp snd
  have hd := nat_add.comp hm hv
  have hr : Primrec fun x : RawDAG × ℕ => x.1 := fst
  have ha := nat_div.comp snd (hd.comp hr)
  have hb := nat_mod.comp snd (hd.comp hr)
  have hs := primrec_terminal.comp hr (nat_sub.comp hb (hm.comp hr))
  have hterm := (fst.comp (primrec_terminal.comp hr snd)).pair (nat_add.comp (hm.comp hr) snd)
  have hedge := Primrec.ite (nat_lt.comp ha (hm.comp hr))
    (Primrec.ite (nat_lt.comp hb (hm.comp hr)) (primrec_adj hr ha hb).decide
      (Primrec.eq.comp ha (snd.comp hs)).decide) (const false)
  exact hv.pair (hd.pair ((primrec_ofFn hv hterm.to₂).pair
    (primrec_ofFn (nat_mul.comp hd hd) hedge.to₂)))

theorem withUnitSinks_toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) :
    withUnitSinks (G.toRaw e) =
      G.withUnitSinks.toRaw ((e.sumCongr (Equiv.refl (Fin v))).trans finSumFinEquiv) := by
  classical
  let f := (e.sumCongr (Equiv.refl (Fin v))).trans finSumFinEquiv
  have hm : (G.toRaw e).2.1 = m := rfl
  have h (a b : G.V ⊕ Fin v) :
      unitSinkEdge (G.toRaw e) (f a).val (f b).val = true ↔ G.withUnitSinks.Edge a b := by
    cases a <;> cases b <;>
      simp [unitSinkEdge, f, hm, terminal_toRaw, adj_toRaw, Fin.val_inj, DAGNetwork.withUnitSinks]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply congrArg List.ofFn
    funext i
    exact congrArg (fun p => (p.1, m + i.val)) (terminal_toRaw G e i)
  · apply congrArg List.ofFn
    funext k
    let p : Fin (m + v) × Fin (m + v) := finProdFinEquiv.symm k
    change unitSinkEdge (G.toRaw e) p.1.val p.2.val =
      decide (G.withUnitSinks.Edge (f.symm p.1) (f.symm p.2))
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ← h, f.apply_symm_apply, f.apply_symm_apply]

end DAGTable

/-! ### Exact threshold tests on validated inputs -/

/-- Unit rate in the closed achievable set, not a perfect code at one blocklength.
The test is false for an empty demand list and needs no capacity promise. -/
def DAGUnitFeasible (z : Bool) (r : RawDAGNetwork) : Prop :=
  0 < r.val.1 ∧ NetAchievableWithError (DAGNetwork.ofValidRaw r) z 1

def DiamondCutFeasible (D : PrimitiveDiamondNet) : Prop :=
  DiamondAchievable D ((D.c1 : ℝ) + (D.c2 : ℝ))

private theorem computablePred_iff_raw {α β : Type} [Primcodable α] [Primcodable β]
    {toRaw : α → β} (ht : Primrec toRaw)
    (he : ∀ a, Encodable.encode a = Encodable.encode (toRaw a)) (P : α → Prop) :
    ComputablePred P ↔ ∃ d : β → Bool, Computable d ∧ ∀ a, d (toRaw a) = true ↔ P a := by
  rw [ComputablePred.computable_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hdec : Computable fun r : β => Encodable.decode (α := α) (Encodable.encode r) :=
      Computable.decode.comp Computable.encode
    refine ⟨_, hdec.option_casesOn (Computable.const false) (hd.comp Computable.snd).to₂,
      fun a => ?_⟩
    rw [← he, Encodable.encodek]
  · rintro ⟨d, hd, hs⟩
    exact ⟨_, hd.comp ht.to_comp, funext fun a => propext (hs a).symm⟩

/-- Testing equality under the unit upper bound is equivalent to testing
unit-rate feasibility on all validated networks, for either error convention. -/
theorem dagThresholdUndecidableFor_iff (z : Bool) :
    DAGThresholdUndecidableFor (fun G => sSup {R | NetAchievableWithError G z R}) ↔
      ¬ ComputablePred (DAGUnitFeasible z) := by
  rw [DAGThresholdUndecidableFor, computablePred_iff_raw
    (Primrec.subtype_val (hp := primrecPred_isValidRawDAG)) (fun _ => rfl)]
  apply not_congr
  constructor
  · rintro ⟨d, hd, hs⟩
    have hpos : PrimrecPred fun r : RawDAG => 0 < r.1 :=
      Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst
    refine ⟨_, Primrec.and.to_comp.comp hpos.decide.to_comp
      (hd.comp DAGTable.primrec_withUnitSinks.to_comp), fun r => ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, DAGUnitFeasible]
    refine and_congr_right fun hv => ?_
    let G := DAGNetwork.ofValidRaw r
    let e : G.V ≃ Fin r.val.2.1 := Equiv.refl _
    have hcap := G.capacity_withUnitSinks hv z
    have hraw := (congrArg DAGTable.withUnitSinks (DAGNetwork.toRaw_ofValidRaw r).symm).trans
      (DAGTable.withUnitSinks_toRaw G e)
    rw [hraw, netAchievableWithError_iff _ hv, and_iff_right zero_le_one,
      ← min_eq_left_iff, ← hcap]
    exact hs _ _ hv (hcap.le.trans (min_le_left _ _))
  · rintro ⟨d, hd, hs⟩
    refine ⟨d, hd, fun G e hv hub => ?_⟩
    let r : RawDAGNetwork := ⟨G.toRaw e, G.isValid_toRaw e⟩
    have he := DAGNetwork.toRaw_ofValidRaw r
    refine (hs r).trans ?_
    rw [DAGUnitFeasible, and_iff_right (show 0 < r.val.1 from hv)]
    have hf : NetAchievableWithError (DAGNetwork.ofValidRaw r) z 1 ↔ NetAchievableWithError G z 1 :=
      ⟨fun h => h.of_toRaw_eq he, fun h => h.of_toRaw_eq he.symm⟩
    rw [hf, netAchievableWithError_iff G hv, and_iff_right zero_le_one]
    exact ⟨fun h => le_antisymm hub h, fun h => h.ge⟩

theorem diamondSaturationUndecidable_iff :
    DiamondSaturationUndecidable ↔ ¬ ComputablePred DiamondCutFeasible := by
  rw [DiamondSaturationUndecidable, computablePred_iff_raw PrimitiveDiamondNet.primrec_toRaw
    PrimitiveDiamondNet.encode_eq]
  simp only [diamond_saturated_iff_achievable, DiamondCutFeasible]

/-! ### Exact finite-block tests for the two thresholds

At precision `p` the rate and error tolerances are `1 / (p + 1)`. For a
validated input and fixed block and alphabet sizes, all codes can be
enumerated and tested without real comparisons. The limiting quantifiers
remain different: arbitrarily long DAG blocks versus all large diamond blocks. -/

namespace MultiUnicastCode

variable {G : DAGNetwork v} (C : MultiUnicastCode G t n)

def UnitWitness (z : Bool) (p : ℕ) : Prop :=
  0 < n ∧ p * n ≤ (p + 1) * t ∧
    if z then C.ZeroError else p * 2 ^ (t * v) ≤ (p + 1) * C.successSet.card

instance (z : Bool) (p : ℕ) : Decidable (C.UnitWitness z p) := by
  unfold UnitWitness
  infer_instance

theorem unitWitness_iff (z : Bool) (p : ℕ) :
    C.UnitWitness z p ↔ 0 < n ∧ 1 - 1 / ((p : ℝ) + 1) ≤ (t : ℝ) / n ∧
      if z then C.ZeroError else C.avgError ≤ 1 / ((p : ℝ) + 1) := by
  have ratio (a b : ℕ) (hb : 0 < b) :
      p * b ≤ (p + 1) * a ↔ 1 - 1 / ((p : ℝ) + 1) ≤ (a : ℝ) / b := by
    rw [show 1 - 1 / ((p : ℝ) + 1) = p / ((p : ℝ) + 1) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity), mul_comm (a : ℝ)]
    norm_cast
  refine and_congr_right fun hn => and_congr (ratio t n hn) ?_
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, avgError, sub_le_comm]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      ratio C.successSet.card (2 ^ (t * v)) (by positivity)
  · exact Iff.rfl

end MultiUnicastCode

theorem netAchievable_unit_iff (G : DAGNetwork v) (z : Bool) :
    NetAchievableWithError G z 1 ↔ ∀ p : ℕ, ∃ (t n : ℕ) (C : MultiUnicastCode G t n),
      p ≤ n ∧ C.UnitWitness z p := by
  constructor
  · intro h p
    obtain ⟨t, n, C, hn, hp, hrate, he⟩ := h.2 (1 / ((p : ℝ) + 1)) (by positivity) p
    exact ⟨t, n, C, hp, (C.unitWitness_iff z p).mpr ⟨hn, hrate, he⟩⟩
  · refine fun h => ⟨zero_le_one, fun ε hε N => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let p := max k N
    have hp : 1 / ((p : ℝ) + 1) ≤ ε := (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr (le_max_left k N)) le_rfl)).trans hk.le
    obtain ⟨t, n, C, hpn, hC⟩ := h p
    obtain ⟨hn, hrate, he⟩ := (C.unitWitness_iff z p).mp hC
    refine ⟨t, n, C, hn, (le_max_right _ _).trans hpn, (sub_le_sub_left hp _).trans hrate, ?_⟩
    cases z
    · exact (show C.avgError ≤ 1 / ((p : ℝ) + 1) from he).trans hp
    · exact he

namespace DiamondCode

variable {D : PrimitiveDiamondNet} {M A B : ℕ} (C : DiamondCode D n M A B)

def avgErrorRat : ℚ :=
  1 - (M : ℚ)⁻¹ * ∑ m, ∑ y, ∑ z, if C.dec (C.relay1 y) (C.relay2 z) = m then
    ∏ i, D.W (C.enc m i) (y i) (z i) else 0

theorem cast_avgErrorRat : (C.avgErrorRat : ℝ) = C.avgError := by
  simp [avgErrorRat, avgError, avgSuccess, successProb, PrimitiveDiamondNet.blockProb, apply_ite]

/-- Compare each alphabet size by integer powers. Clipping the required
message bits at zero is exact because `M ≥ 1`, including for zero budgets. -/
def CutWitness (p : ℕ) : Prop :=
  let a := (n : ℚ) * D.c1
  let b := (n : ℚ) * D.c2
  let δ := 1 / ((p : ℚ) + 1)
  let w := max ((D.c1 + D.c2 - δ) * n) 0
  0 < n ∧ 0 < M ∧ 0 < A ∧ 0 < B ∧
    A ^ a.den ≤ 2 ^ a.num.toNat ∧ B ^ b.den ≤ 2 ^ b.num.toNat ∧
    2 ^ w.num.toNat ≤ M ^ w.den ∧ C.avgErrorRat ≤ δ

instance (p : ℕ) : Decidable (C.CutWitness p) := by
  unfold CutWitness
  infer_instance

private theorem pow_compare_logb {m : ℕ} (hm : 0 < m) {q : ℚ} (hq : 0 ≤ q) :
    (m ^ q.den ≤ 2 ^ q.num.toNat ↔ Real.logb 2 (m : ℝ) ≤ (q : ℝ)) ∧
    (2 ^ q.num.toNat ≤ m ^ q.den ↔ (q : ℝ) ≤ Real.logb 2 (m : ℝ)) := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have cmp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      a ≤ b ↔ Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) := by
    rw [Real.logb_le_logb h₂ (by positivity) (by positivity), Nat.cast_le]
  have hd : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have he := congrArg ((↑) : ℚ → ℝ) (nonnegRatPair_div hq)
  simp only [nonnegRatPair, Rat.cast_div, Rat.cast_natCast] at he
  rw [cmp _ _ (by positivity) (by positivity), cmp _ _ (by positivity) (by positivity),
    ← he, le_div_iff₀ hd, div_le_iff₀ hd]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one h₂, mul_one, mul_comm (q.den : ℝ), iff_self, and_self]

theorem cutWitness_iff (p : ℕ) :
    C.CutWitness p ↔ 0 < n ∧ 0 < M ∧ 0 < A ∧ 0 < B ∧
      Real.logb 2 (A : ℝ) ≤ n * (D.c1 : ℝ) ∧ Real.logb 2 (B : ℝ) ≤ n * (D.c2 : ℝ) ∧
      (D.c1 : ℝ) + D.c2 - 1 / ((p : ℝ) + 1) ≤ Real.logb 2 (M : ℝ) / n ∧
      C.avgError ≤ 1 / ((p : ℝ) + 1) := by
  unfold CutWitness
  refine and_congr_right fun hn => and_congr_right fun hM =>
    and_congr_right fun hA => and_congr_right fun hB => ?_
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show 1 ≤ (M : ℝ) by exact_mod_cast hM)
  rw [(pow_compare_logb hA (mul_nonneg (Nat.cast_nonneg n) D.c1_nonneg)).1,
    (pow_compare_logb hB (mul_nonneg (Nat.cast_nonneg n) D.c2_nonneg)).1,
    (pow_compare_logb hM (le_max_right _ 0)).2, ← Rat.cast_le (K := ℝ), cast_avgErrorRat,
    le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  push_cast
  rw [max_le_iff, and_iff_left hlog]

end DiamondCode

theorem diamondCutFeasible_iff (D : PrimitiveDiamondNet) :
    DiamondCutFeasible D ↔ ∀ p : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (M A B : ℕ) (C : DiamondCode D n M A B), C.CutWitness p := by
  constructor
  · intro h p
    obtain ⟨N, hN⟩ := h.2 (1 / ((p : ℝ) + 1)) (by positivity)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn' := (Nat.succ_pos N).trans_le hn
    obtain ⟨M, A, B, C, hC⟩ := hN n (Nat.le_of_succ_le hn) hn'
    exact ⟨M, A, B, C, (C.cutWitness_iff p).mpr ⟨hn', hC⟩⟩
  · refine fun h => ⟨add_nonneg (Rat.cast_nonneg.mpr D.c1_nonneg)
      (Rat.cast_nonneg.mpr D.c2_nonneg), fun ε hε => ?_⟩
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h p
    refine ⟨N, fun n hn _ => ?_⟩
    obtain ⟨M, A, B, C, hC⟩ := hN n hn
    obtain ⟨_, hM, hA, hB, ha, hb, hr, he⟩ := (C.cutWitness_iff p).mp hC
    exact ⟨M, A, B, C, hM, hA, hB, ha, hb, (sub_le_sub_left hp.le _).trans hr, he.trans hp.le⟩

/-! ### Numerical oracles semidecide infeasibility, not equality -/

namespace DiamondTable

private def cutBudget (r : RawDiamond) := addPair r.2.1 r.2.2

open Primrec in
private theorem primrec_cutBudget : Primrec cutBudget :=
  primrec_addPair.comp (fst.comp snd) (snd.comp snd)

private theorem cutBudget_spec (D : PrimitiveDiamondNet) :
    0 < (cutBudget D.toRaw).2 ∧
      ((cutBudget D.toRaw).1 : ℝ) / (cutBudget D.toRaw).2 = (D.c1 : ℝ) + D.c2 := by
  refine ⟨Nat.mul_pos D.c1.den_pos D.c2.den_pos, ?_⟩
  have hsum : value (cutBudget D.toRaw) = D.c1 + D.c2 :=
    (value_addPair (p := nonnegRatPair D.c1) (q := nonnegRatPair D.c2)
      D.c1.den_pos D.c2.den_pos).trans
        (congrArg₂ (· + ·) (nonnegRatPair_div D.c1_nonneg) (nonnegRatPair_div D.c2_nonneg))
  simpa only [value, Rat.cast_div, Rat.cast_natCast, Rat.cast_add] using
    congrArg ((↑) : ℚ → ℝ) hsum

end DiamondTable

section

open Computable

private theorem re_some_precision {α : Type} [Primcodable α] {test : α × ℕ → Bool}
    (h : Computable test) : REPred fun a => ∃ p, test (a, p) = true := by
  let check : α → ℕ →. Bool := fun a p => Part.some (test (a, p))
  refine (Partrec.rfind (show Partrec₂ check from h.partrec)).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  simp [check]

/-- For either error convention, halt exactly when unit rate is infeasible.
On positive instances the test needs no promise that capacity is at most one. -/
theorem DAGOracleFor.re_not_unitFeasible {z : Bool} {f : RawDAG → ℕ → ℕ}
    (h : DAGOracleFor (fun G => sSup {R | NetAchievableWithError G z R}) f) :
    REPred fun r => ¬ DAGUnitFeasible z r := by
  have hr : Computable fun p : RawDAGNetwork × ℕ => p.1.val :=
    (Primrec.subtype_val (hp := primrecPred_isValidRawDAG)).to_comp.comp fst
  have empty := Primrec.eq.decide.to_comp.comp (fst.comp hr) (const 0)
  have low := Primrec.nat_lt.decide.to_comp.comp (succ.comp (h.1.comp hr snd))
    (computable_two_pow.comp snd)
  refine (re_some_precision (Primrec.or.to_comp.comp empty low)).of_eq fun r => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases hv : 0 < r.val.1
  · have hlt := h.lt_one_iff (DAGNetwork.ofValidRaw r) (Equiv.refl (Fin r.val.2.1)) hv
    rw [DAGNetwork.toRaw_ofValidRaw] at hlt
    rw [DAGUnitFeasible, and_iff_right hv, netAchievableWithError_iff _ hv,
      and_iff_right zero_le_one, not_le, hlt]
    simp [hv.ne']
  · exact iff_of_true ⟨0, Or.inl (Nat.eq_zero_of_not_pos hv)⟩ fun h => hv h.1

/-- Search for a strict shortfall from the last cut using the unreduced sum
of the two input fractions. No positive separation is supplied to the search. -/
theorem DiamondOracle.re_not_cutFeasible {f : RawDiamond → ℕ → ℕ} (h : DiamondOracle f) :
    REPred fun D => ¬ DiamondCutFeasible D := by
  have raw : Computable fun p : PrimitiveDiamondNet × ℕ => p.1.toRaw :=
    PrimitiveDiamondNet.primrec_toRaw.to_comp.comp fst
  have hq := DiamondTable.primrec_cutBudget.to_comp.comp raw
  have hl := Primrec.nat_mul.to_comp.comp (succ.comp (h.1.comp raw snd)) (snd.comp hq)
  have hr := Primrec.nat_mul.to_comp.comp (fst.comp hq) (computable_two_pow.comp snd)
  refine (re_some_precision (Primrec.nat_lt.decide.to_comp.comp hl hr)).of_eq fun D => ?_
  obtain ⟨hd, he⟩ := DiamondTable.cutBudget_spec D
  simp only [decide_eq_true_eq, DiamondCutFeasible, ← diamond_saturated_iff_achievable]
  rw [← lt_rat_iff_of_dyadic (h.2 D) _ _ hd, he]
  exact ⟨ne_of_lt, lt_of_le_of_ne (diamond_capacity_le_sum D)⟩

/-! ### Exact decisions with a supplied gap

At precision `p + 2` the oracle's upper endpoint exceeds the capacity by at
most half of `2⁻ᵖ`. Thus even a shortfall of exactly `2⁻ᵖ` is detected. -/

private theorem computable_gap_test {α : Type} [Primcodable α] {f : α → ℕ → ℕ}
    (hf : Computable₂ f) {q : α → ℕ × ℕ} (hq : Computable q) :
    ∃ d : α → ℕ → Bool, Computable₂ d ∧ ∀ r (x y : ℝ),
      0 < (q r).2 → ((q r).1 : ℝ) / (q r).2 = y →
      (∀ m, |(f r m : ℝ) / 2 ^ m - x| ≤ 1 / 2 ^ m) → ∀ p : ℕ,
      (x < y → x + 1 / 2 ^ p ≤ y) → (d r p = true ↔ y ≤ x) := by
  have hp : Computable fun z : α × ℕ => z.2 + 2 := succ.comp (succ.comp snd)
  have hq' := hq.comp (fst (β := ℕ))
  have hl := Primrec.nat_mul.to_comp.comp (fst.comp hq') (computable_two_pow.comp hp)
  have hr := Primrec.nat_mul.to_comp.comp (succ.comp (hf.comp fst hp)) (snd.comp hq')
  refine ⟨_, (Primrec.nat_le.decide.to_comp.comp hl hr).to₂, fun r x y hb hy hx p hgap => ?_⟩
  change decide ((q r).1 * 2 ^ (p + 2) ≤ (f r (p + 2) + 1) * (q r).2) = true ↔ _
  rw [decide_eq_true_eq, ← not_lt, dyadic_upper_lt_iff _ _ _ _ hb, hy, not_lt]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hx (p + 2))
  refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun hyx => by linarith only [h₁, hyx]⟩
  have hsmall : 1 / (2 : ℝ) ^ (p + 2) + 1 / 2 ^ (p + 2) < 1 / 2 ^ p := by
    rw [pow_add]
    field_simp
    norm_num
  linarith only [h, h₂, hsmall, hgap hlt]

/-- The test also works above unit capacity. Only inputs strictly below one
need a supplied lower bound on their shortfall. -/
theorem DAGOracleFor.unit_gap_test {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    {f : RawDAG → ℕ → ℕ} (h : DAGOracleFor cap f) :
    ∃ d : RawDAG → ℕ → Bool, Computable₂ d ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ p : ℕ,
        (cap G < 1 → cap G + 1 / 2 ^ p ≤ 1) → (d (G.toRaw e) p = true ↔ 1 ≤ cap G) := by
  obtain ⟨d, hd, hs⟩ := computable_gap_test h.1 (const (1, 1))
  exact ⟨d, hd, fun G e hv => hs _ _ _ one_pos (by simp) (h.2 G e hv)⟩

/-- Test saturation with a supplied gap, using the exact sum of the rational
link budgets, including when either budget is zero. -/
theorem DiamondOracle.cut_gap_test {f : RawDiamond → ℕ → ℕ} (h : DiamondOracle f) :
    ∃ d : RawDiamond → ℕ → Bool, Computable₂ d ∧ ∀ (D : PrimitiveDiamondNet) (p : ℕ),
      (DiamondCapacity D < (D.c1 : ℝ) + D.c2 → DiamondCapacity D + 1 / 2 ^ p ≤ (D.c1 : ℝ) + D.c2) →
        (d D.toRaw p = true ↔ DiamondCapacity D = (D.c1 : ℝ) + D.c2) := by
  obtain ⟨d, hd, hs⟩ := computable_gap_test h.1 DiamondTable.primrec_cutBudget.to_comp
  refine ⟨d, hd, fun D p hgap => ?_⟩
  obtain ⟨hb, he⟩ := DiamondTable.cutBudget_spec D
  exact (hs _ _ _ hb he (h.2 D) p hgap).trans ⟨le_antisymm (diamond_capacity_le_sum D), Eq.ge⟩

/-- The exponent must be computable from the input, not merely exist for
each network whose capacity falls short of one. -/
theorem DAGThresholdUndecidableFor.numerical_of_gap {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (ht : DAGThresholdUndecidableFor cap) {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      cap G < 1 → cap G + 1 / 2 ^ g (G.toRaw e) ≤ 1) : DAGNumericalUncomputableFor cap := by
  rintro ⟨_, hf⟩
  obtain ⟨d, hd, hs⟩ := hf.unit_gap_test
  refine ht ⟨_, hd.comp Computable.id hg, fun G e hv hub => ?_⟩
  exact (hs G e hv _ (hgap G e hv)).trans ⟨le_antisymm hub, Eq.ge⟩

theorem DiamondSaturationUndecidable.numerical_of_gap (ht : DiamondSaturationUndecidable)
    {g : RawDiamond → ℕ} (hg : Computable g)
    (hgap : ∀ D : PrimitiveDiamondNet, DiamondCapacity D < (D.c1 : ℝ) + D.c2 →
      DiamondCapacity D + 1 / 2 ^ g D.toRaw ≤ (D.c1 : ℝ) + D.c2) :
    DiamondNumericalUncomputable := by
  rintro ⟨_, hf⟩
  obtain ⟨d, hd, hs⟩ := hf.cut_gap_test
  exact ht ⟨_, hd.comp Computable.id hg, fun D => hs D _ (hgap D)⟩

end

/-! ### Machines required to halt only on the specified inputs -/

-- The arbitrary outside value is used only on inputs excluded by a decidable test.
private theorem totalizeOn {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {valid : α → Prop} (hv : PrimrecPred valid) {f : α →. β} (hf : Partrec f)
    (halt : ∀ a, valid a → (f a).Dom) :
    ∃ g : α → β, Computable g ∧ ∀ a, valid a → g a ∈ f a := by
  obtain ⟨_, hd⟩ := hv
  let F (a : α) := bif decide (valid a) then f a else Part.some (default : β)
  have hF : Partrec F := Partrec.cond hd.to_comp hf (Computable.const default).partrec
  have hdom (a : α) : (F a).Dom := by
    by_cases ha : valid a
    · simpa [F, ha] using halt a ha
    · simp [F, ha]
  choose g hg using fun a => Part.dom_iff_mem.mp (hdom a)
  exact ⟨g, hF.of_eq_tot hg, fun a ha => by simpa [F, ha] using hg a⟩

private theorem positiveDAGInput : PrimrecPred fun r : RawDAG => IsValidRawDAG r ∧ 0 < r.1 :=
  primrecPred_isValidRawDAG.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)

/-- A test that may diverge when the capacity exceeds one is enough: all
valid queries are first sent through the final-edge construction. Only table
validity and the positive session count need to be checked algorithmically. -/
theorem DAGThresholdUndecidableFor.promise {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (h : DAGThresholdUndecidableFor cap)
    (clip : ∀ {v : ℕ} (G : DAGNetwork v), 0 < v → cap G.withUnitSinks = min 1 (cap G)) :
    DAGPromiseThresholdUndecidableFor cap := by
  rintro ⟨d, hd, hs⟩
  have test {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (hv : 0 < v) :
      ∃ b ∈ d (DAGTable.withUnitSinks (G.toRaw e)), b = true ↔ min 1 (cap G) = 1 := by
    rw [DAGTable.withUnitSinks_toRaw, ← clip G hv]
    exact hs _ _ hv ((clip G hv).le.trans (min_le_left _ _))
  obtain ⟨g, hg, hm⟩ := totalizeOn positiveDAGInput
    (hd.comp DAGTable.primrec_withUnitSinks.to_comp) (by
      intro r hr
      obtain ⟨G, e, he⟩ := (isValidRawDAG_iff r).mp hr.1
      rw [← he]
      exact (test G e hr.2).choose_spec.1.fst)
  refine h ⟨g, hg, fun G e hv hp => ?_⟩
  obtain ⟨b, hb, hb'⟩ := test G e hv
  rw [Part.mem_unique (hm _ ⟨G.isValid_toRaw e, hv⟩) hb, hb', min_eq_right hp]

theorem dagPromiseThresholdUndecidable_iff :
    DAGPromiseThresholdUndecidable ↔ DAGThresholdUndecidable :=
  ⟨DAGPromiseThresholdUndecidableFor.total, fun h =>
    DAGThresholdUndecidableFor.promise h fun G hv => G.capacity_withUnitSinks hv false⟩

theorem zeroErrorDAGPromiseThresholdUndecidable_iff :
    ZeroErrorDAGPromiseThresholdUndecidable ↔ ZeroErrorDAGThresholdUndecidable :=
  ⟨DAGPromiseThresholdUndecidableFor.total, fun h =>
    DAGThresholdUndecidableFor.promise h fun G hv => G.capacity_withUnitSinks hv true⟩

theorem DiamondSaturationUndecidable.not_partrec (h : DiamondSaturationUndecidable) :
    ¬ ∃ d : RawDiamond →. Bool, Partrec d ∧ ∀ D : PrimitiveDiamondNet,
      ∃ b ∈ d D.toRaw, b = true ↔ DiamondCapacity D = (D.c1 : ℝ) + (D.c2 : ℝ) := by
  rintro ⟨d, hd, hs⟩
  obtain ⟨g, hg, hm⟩ := totalizeOn primrecPred_isValidRawDiamond hd (by
    intro r hr
    obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hr
    exact (hs D).choose_spec.1.fst)
  refine h ⟨g, hg, fun D => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hs D
  rwa [Part.mem_unique (hm _ D.isValid_toRaw) hb]

theorem DAGNumericalUncomputableFor.not_partrec {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (h : DAGNumericalUncomputableFor cap) :
    ¬ ∃ f : RawDAG → ℕ →. ℕ, Partrec₂ f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ p : ℕ,
        ∃ x ∈ f (G.toRaw e) p, |(x : ℝ) / 2 ^ p - cap G| ≤ (1 : ℝ) / 2 ^ p := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨g, hg, hm⟩ := totalizeOn (positiveDAGInput.comp Primrec.fst) hf (by
    rintro ⟨r, p⟩ hr
    obtain ⟨G, e, he⟩ := (isValidRawDAG_iff r).mp hr.1
    change (f r p).Dom
    rw [← he]
    exact (hs G e hr.2 p).choose_spec.1.fst)
  refine h ⟨_, hg.to₂, fun G e hv p => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hs G e hv p
  rwa [Part.mem_unique (hm (G.toRaw e, p) ⟨G.isValid_toRaw e, hv⟩) hx]

theorem DiamondNumericalUncomputable.not_partrec (h : DiamondNumericalUncomputable) :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧ ∀ (D : PrimitiveDiamondNet) (p : ℕ),
      ∃ x ∈ f D.toRaw p, |(x : ℝ) / 2 ^ p - DiamondCapacity D| ≤ (1 : ℝ) / 2 ^ p := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨g, hg, hm⟩ := totalizeOn (primrecPred_isValidRawDiamond.comp Primrec.fst) hf (by
    rintro ⟨r, p⟩ hr
    obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hr
    exact (hs D p).choose_spec.1.fst)
  refine h ⟨_, hg.to₂, fun D p => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hs D p
  rwa [Part.mem_unique (hm (D.toRaw, p) D.isValid_toRaw) hx]

theorem DAGCapacityUncomputableFor.not_partrec {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (h : DAGCapacityUncomputableFor cap) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDAG →. RawEstimate, Partrec f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
        ∃ q ∈ f (G.toRaw e), |estimateValue q - cap G| ≤ ε := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨g, hg, hm⟩ := totalizeOn positiveDAGInput hf (by
    intro r hr
    obtain ⟨G, e, he⟩ := (isValidRawDAG_iff r).mp hr.1
    rw [← he]
    exact (hs G e hr.2).choose_spec.1.fst)
  refine h ε hε ⟨g, hg, fun G e hv => ?_⟩
  obtain ⟨q, hq, hq'⟩ := hs G e hv
  rwa [Part.mem_unique (hm _ ⟨G.isValid_toRaw e, hv⟩) hq]

theorem DiamondCapacityUncomputable.not_partrec (h : DiamondCapacityUncomputable)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧ ∀ D : PrimitiveDiamondNet,
      ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε := by
  rintro ⟨f, hf, hs⟩
  obtain ⟨g, hg, hm⟩ := totalizeOn primrecPred_isValidRawDiamond hf (by
    intro r hr
    obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hr
    exact (hs D).choose_spec.1.fst)
  refine h ε hε ⟨g, hg, fun D => ?_⟩
  obtain ⟨q, hq, hq'⟩ := hs D
  rwa [Part.mem_unique (hm _ D.isValid_toRaw) hq]

/-! ### Numerical approximation versus comparisons with a promised gap -/

/-- Return `false` at or below `k / 2^p` and `true` at or above `(k+1) / 2^p`.
Strictly between the two endpoints the machine may even diverge. -/
def DyadicGapTest (d : ℕ × ℕ →. Bool) (x : ℝ) : Prop :=
  ∀ k p : ℕ, (x ≤ (k : ℝ) / 2 ^ p → false ∈ d (k, p)) ∧
    (((k : ℝ) + 1) / 2 ^ p ≤ x → true ∈ d (k, p))

section

open Computable

variable {α : Type} [Primcodable α]

private theorem gapTest_of_dyadic {f : α → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ d : α → ℕ × ℕ →. Bool, Partrec₂ d ∧ ∀ a (x : ℝ),
      (∀ p : ℕ, |(f a p : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p) → DyadicGapTest (d a) x := by
  have hq : Computable fun r : α × ℕ × ℕ => (r.2.1 + 1, 2 ^ r.2.2) :=
    (succ.comp (fst.comp snd)).pair (computable_two_pow.comp (snd.comp snd))
  obtain ⟨d, hd, hs⟩ := computable_gap_test (f := fun r : α × ℕ × ℕ => f r.1)
    (hf.comp (fst.comp fst) snd).to₂ hq
  refine ⟨fun a t => Part.some (d (a, t) t.2), (hd.comp Computable.id (snd.comp snd)).partrec.to₂,
    fun a x hx k p => ?_⟩
  have test := hs (a, k, p) x (((k : ℝ) + 1) / 2 ^ p) (Nat.two_pow_pos p) (by simp) hx p
  constructor
  · intro hlo
    rw [Part.mem_some_iff, eq_comm, Bool.eq_false_iff]
    have hgap : x + 1 / 2 ^ p ≤ ((k : ℝ) + 1) / 2 ^ p := by
      rw [add_div]
      exact add_le_add hlo le_rfl
    exact mt (test (fun _ => hgap)).mp
      ((lt_add_of_pos_right x (by positivity : (0 : ℝ) < 1 / 2 ^ p)).trans_le hgap).not_ge
  · intro hhi
    exact Part.mem_some_iff.mpr ((test (fun h => (h.not_ge hhi).elim)).mpr hhi).symm

-- Race the two half-interval tests. At least one must halt, and outside the
-- original gap both answers are forced. Search for the first negative answer.
private theorem dyadic_of_gapTest {d : α → ℕ × ℕ →. Bool} (hd : Partrec₂ d) :
    ∃ f : α → ℕ →. ℕ, Partrec₂ f ∧ ∀ a (x : ℝ), 0 ≤ x → DyadicGapTest (d a) x →
      ∀ p : ℕ, ∃ j ∈ f a p, |(j : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p := by
  have ha : Computable fun r : (α × ℕ) × ℕ => r.1.1 := fst.comp fst
  have hk : Computable fun r : (α × ℕ) × ℕ => 2 * r.2 := Primrec.nat_mul.to_comp.comp (const 2) snd
  have hp : Computable fun r : (α × ℕ) × ℕ => r.1.2 + 1 := succ.comp (snd.comp fst)
  obtain ⟨g, hg, merge⟩ := Partrec.merge' (hd.comp ha (hk.pair hp))
    (hd.comp ha ((succ.comp hk).pair hp))
  let stop (r : α × ℕ) (k : ℕ) := (g (r, k)).map not
  have hstop : Partrec₂ stop := (hg.map (Primrec.not.to_comp.comp snd).to₂).to₂
  refine ⟨_, (Partrec.rfind hstop).to₂, fun a x hx test p => ?_⟩
  have step (k : ℕ) : (stop (a, p) k).Dom ∧
      (x * 2 ^ p ≤ k → true ∈ stop (a, p) k) ∧
      ((k : ℝ) + 1 ≤ x * 2 ^ p → false ∈ stop (a, p) k) := by
    have hl := test (2 * k) (p + 1)
    have hr := test (2 * k + 1) (p + 1)
    have hpos : (0 : ℝ) < 2 ^ (p + 1) := by positivity
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos, pow_succ] at hl hr
    push_cast at hl hr
    obtain ⟨hmem, hdom⟩ := merge ((a, p), k)
    have h : (g ((a, p), k)).Dom := by
      apply hdom.mpr
      rcases le_total (2 * (k : ℝ) + 1) (x * (2 ^ p * 2)) with h | h
      · exact Or.inl (hl.2 h).fst
      · exact Or.inr (hr.1 h).fst
    have agree {b : Bool} (l : b ∈ d a (2 * k, p + 1)) (r : b ∈ d a (2 * k + 1, p + 1)) :
        (!b) ∈ stop (a, p) k := by
      have hb := Part.get_mem h
      have he := (hmem _ hb).elim (fun u => Part.mem_unique u l) (fun u => Part.mem_unique u r)
      exact Part.mem_map not (he ▸ hb)
    exact ⟨h, fun hu => agree (hl.1 (by linarith only [hu])) (hr.1 (by linarith only [hu])),
      fun hu => agree (hl.2 (by linarith only [hu])) (hr.2 (by linarith only [hu]))⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (x * 2 ^ p)
  have hdom : (Nat.rfind (stop (a, p))).Dom :=
    Nat.rfind_dom.mpr ⟨K, (step K).2.1 hK.le, fun {k} _ => (step k).1⟩
  obtain ⟨j, hj⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨j, hj, ?_⟩
  have hi : x * 2 ^ p < (j : ℝ) + 1 := lt_of_not_ge fun h =>
    Bool.false_ne_true (Part.mem_unique ((step j).2.2 h) (Nat.rfind_spec hj))
  have hlo : (j : ℝ) - 1 ≤ x * 2 ^ p := by
    cases j with
    | zero => exact (sub_nonpos.mpr (by simp)).trans (mul_nonneg hx (by positivity))
    | succ k =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact le_of_not_gt fun h => Bool.false_ne_true
        (Part.mem_unique (Nat.rfind_min hj (Nat.lt_succ_self k)) ((step k).2.1 h.le))
  have hpos : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
  constructor <;> linarith only [hi, hlo]

end

/-- This requires comparisons at all thresholds and precisions, not an
algorithm deciding whether capacity equals one. -/
theorem DAGNumericalUncomputableFor.iff_no_gap_test
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ} (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G) :
    DAGNumericalUncomputableFor cap ↔
      ¬ ∃ d : RawDAG → ℕ × ℕ →. Bool, Partrec₂ d ∧
        ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
          DyadicGapTest (d (G.toRaw e)) (cap G) := by
  constructor
  · rintro h ⟨d, hd, hs⟩
    obtain ⟨f, hf, hspec⟩ := dyadic_of_gapTest hd
    exact h.not_partrec ⟨f, hf, fun G e hv => hspec _ _ (hnn G) (hs G e hv)⟩
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨d, hd, hspec⟩ := gapTest_of_dyadic hf
    exact h ⟨d, hd, fun G e hv => hspec _ _ (hs G e hv)⟩

theorem diamondNumericalUncomputable_iff_no_gap_test :
    DiamondNumericalUncomputable ↔
      ¬ ∃ d : RawDiamond → ℕ × ℕ →. Bool, Partrec₂ d ∧
        ∀ D : PrimitiveDiamondNet, DyadicGapTest (d D.toRaw) (DiamondCapacity D) := by
  constructor
  · rintro h ⟨d, hd, hs⟩
    obtain ⟨f, hf, hspec⟩ := dyadic_of_gapTest hd
    exact h.not_partrec ⟨f, hf, fun D => hspec _ _ (diamondCapacity_nonneg D) (hs D)⟩
  · rintro h ⟨f, hf, hs⟩
    obtain ⟨d, hd, hspec⟩ := gapTest_of_dyadic hf
    exact h ⟨d, hd, fun D => hspec _ _ (hs D)⟩

end NetworkCoding
