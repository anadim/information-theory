module

public import IndexCoding.Defs
public import IndexCoding.MainTheorem
public import NetworkCoding.Defs

@[expose] public section

/-!
# From single-unicast index codes to multiple-unicast unit-edge DAGs

Each central lane and each copy of it has its own subdivision vertex. When
the messages fit, `IndexDAG.route_toIndex` puts any network code in routing
form without changing its central transcript or any sink output, even on
unsuccessful inputs. Below half joint error,
`IndexDAG.avgError_block_iff` gives the exact minimum edge width. The operational
reduction `IndexDAG.achievable_iff_broadcast` keeps the error convention fixed
in both directions, without using storage duality. At unit rate,
`IndexDAG.unit_iff_broadcast` translates the finite integer tests directly.
For nonempty instances, `dagOfIndex_capacities` gives both capacities as
`min 1 (k / β)`, and `IndexDAG.capacity_eq_ratio_iff` shows that `k ≤ β`
is exactly when the minimum can be removed. At any edge width `n`, exceeding
`n` times this capacity by `d` message bits per source costs a factor
of at least `2^(β*d)` in joint success (`IndexDAG.success_le_capacity`).
Every positive rate below this value admits exact codes at all sufficiently
large edge widths.

Even when messages are longer than edges, `IndexDAG.optimalNetSuccess_eq`
determines the optimal joint success probability exactly. At equal widths its
exponent is `max 0 (β - k)`. A zero exponent does not assert finite perfect decoding.
-/

namespace NetworkCoding

open IndexCoding

variable {v k t n b : ℕ} {I : IndexInstance v}

namespace IndexDAG

inductive Node (v k : ℕ) where
  | source (i : Fin v)
  | splitter (i : Fin v)
  | encoder
  | trunk (l : Fin k)
  | fan
  | port (i : Fin v) (l : Fin k)
  | dest (i : Fin v)
  deriving DecidableEq, Fintype

def level : Node v k → ℕ
  | .source _ => 0
  | .splitter _ => 1
  | .encoder => 2
  | .trunk _ => 3
  | .fan => 4
  | .port _ _ => 5
  | .dest _ => 6

inductive Link (I : IndexInstance v) (k : ℕ) : Node v k → Node v k → Prop
  | start (i) : Link I k (.source i) (.splitter i)
  | collect (i) : Link I k (.splitter i) .encoder
  | side (i j) (h : j ∈ I.side i) : Link I k (.splitter j) (.dest i)
  | send (l) : Link I k .encoder (.trunk l)
  | forward (l) : Link I k (.trunk l) .fan
  | copy (i l) : Link I k .fan (.port i l)
  | deliver (i l) : Link I k (.port i l) (.dest i)

end IndexDAG

open IndexDAG

/-- A simple DAG: the trunk and the fan-to-sink bundles consist of length-two
paths, never parallel edges. Only the first edge leaves each source. -/
def dagOfIndex (I : IndexInstance v) (k : ℕ) : DAGNetwork v where
  V := Node v k
  src := Node.source
  sink := Node.dest
  src_injective := fun _ _ h => Node.source.inj h
  sink_injective := fun _ _ h => Node.dest.inj h
  src_ne_sink := by intros _ _ h; cases h
  Edge := Link I k
  level := IndexDAG.level
  acyclic := by intros _ _ h; cases h <;> simp [IndexDAG.level]
  no_in_src := by intros _ _ h; cases h
  no_out_sink := by intros _ _ h; cases h

namespace IndexDAG

theorem source_edge_iff (i : Fin v) (a : Node v k) :
    (dagOfIndex I k).Edge (.source i) a ↔ a = .splitter i := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .start i

theorem side_edge_iff (i j : Fin v) :
    (dagOfIndex I k).Edge (.splitter j) (.dest i) ↔ j ∈ I.side i := by
  constructor
  · intro h; cases h with | side _ _ hj => exact hj
  · exact .side i j

theorem trunk_path_iff (a : Node v k) :
    ((dagOfIndex I k).Edge .encoder a ∧ (dagOfIndex I k).Edge a .fan) ↔
      ∃! l : Fin k, a = .trunk l := by
  constructor
  · rintro ⟨ha, _⟩
    cases ha with
    | send l => exact ⟨l, rfl, fun _ h => (Node.trunk.inj h).symm⟩
  · rintro ⟨l, rfl, _⟩
    exact ⟨.send l, .forward l⟩

theorem port_path_iff (i : Fin v) (a : Node v k) :
    ((dagOfIndex I k).Edge .fan a ∧ (dagOfIndex I k).Edge a (.dest i)) ↔
      ∃! l : Fin k, a = .port i l := by
  constructor
  · rintro ⟨ha, hi⟩
    cases ha with
    | copy _ l =>
      cases hi
      exact ⟨l, rfl, fun _ h => (Node.port.inj h).2.symm⟩
  · rintro ⟨l, rfl, _⟩
    exact ⟨.copy i l, .deliver i l⟩

/-- Striping a single word over `k` lanes of length `n`. -/
def stripes (k n : ℕ) : Bits (k * n) ≃ Tuples k n :=
  MultiUnicastCode.blocks k n

def pad (_h : t ≤ n) (x : Bits t) : Bits n :=
  fun j => if hj : j.val < t then x ⟨j.val, hj⟩ else 0

theorem pad_injective (h : t ≤ n) : Function.Injective (pad h) := by
  intro x y he
  funext j
  simpa [pad, j.isLt] using congrFun he (j.castLE h)

section Routing

variable (C : IndexCode I t b) (ht : t ≤ n) (hb : b ≤ k * n)

/-- Sources and splitters route messages; the encoder stripes its broadcast,
and the fan replicates each stripe to the corresponding port at every sink. -/
def packet : Node v k → Node v k → Tuples v t → Bits n
  | .source i, _, x | .splitter i, _, x => pad ht (x i)
  | .encoder, .trunk l, x | .trunk l, _, x
  | .fan, .port _ l, x | .port _ l, _, x => stripes k n (pad hb (C.enc x)) l
  | _, _, _ => 0

def route : MultiUnicastCode (dagOfIndex I k) t n where
  edge := packet C ht hb
  out i x := C.dec i (C.enc x) (fun j => x j.val)
  edge_local := by
    intro a d ha x y hs he
    cases ha with
    | start i => exact congrArg (pad ht) (hs i rfl)
    | collect i => exact he (.source i) (.start i)
    | side i j _ => exact he (.source j) (.start j)
    | send l =>
      have hxy : x = y := funext fun i => pad_injective ht (he (.splitter i) (.collect i))
      rw [hxy]
    | forward l => exact he .encoder (.send l)
    | copy i l => exact he (.trunk l) (.forward l)
    | deliver i l => exact he .fan (.copy i l)
  out_local := by
    intro i x y he
    apply congrArg₂ (C.dec i)
    · apply pad_injective hb
      apply (stripes k n).injective
      funext l
      exact he (.port i l) (.deliver i l)
    · funext j
      exact pad_injective ht (he (.splitter j.val) (.side i j.val j.property))

@[simp] theorem route_success (x : Tuples v t) :
    (route C ht hb).Success x ↔ C.Success x := Iff.rfl

@[simp] theorem route_successSet : (route C ht hb).successSet = C.successSet := by
  ext x
  rw [MultiUnicastCode.mem_successSet, IndexCode.mem_successSet, route_success]

@[simp] theorem route_avgError : (route C ht hb).avgError = C.avgError := by
  rw [MultiUnicastCode.avgError, IndexCode.avgError, route_successSet]

/-- The exact padded blocklength in Section 4, with no divisibility assumption. -/
theorem route_block (hk : 0 < k) :
    ∃ D : MultiUnicastCode (dagOfIndex I k) t (max t (b ⌈/⌉ k)),
      D.successSet = C.successSet ∧ D.avgError = C.avgError := by
  have h₁ : t ≤ max t (b ⌈/⌉ k) := le_max_left _ _
  have h₂ : b ≤ k * max t (b ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp (le_max_right _ _)
  exact ⟨route C h₁ h₂, route_successSet C h₁ h₂, route_avgError C h₁ h₂⟩

end Routing

section Simulation

variable (C : MultiUnicastCode (dagOfIndex I k) t n)

/-- The single word received by each splitter. -/
def firstWords (x : Tuples v t) : Tuples v n :=
  fun i => C.edge (.source i) (.splitter i) x

/-- All the bits crossing the central cut, before any subdivision processing. -/
def cut (x : Tuples v t) : Bits (k * n) :=
  (stripes k n).symm (fun l => C.edge .encoder (.trunk l) x)

theorem cut_route (D : IndexCode I t b) (ht : t ≤ n) (hb : b ≤ k * n) (x : Tuples v t) :
    cut (route D ht hb) x = pad hb (D.enc x) :=
  (stripes k n).symm_apply_apply _

def viewAt (i : Fin v) (x : Tuples v t) : Bits (k * n) × (↥(I.side i) → Bits t) :=
  (cut C x, fun j => x j.val)

private theorem start_eq {i : Fin v} {x y : Tuples v t} (hi : x i = y i) :
    firstWords C x i = firstWords C y i := by
  apply C.edge_local _ _ (.start i) x y
  · intro j hj
    rwa [(dagOfIndex I k).src_injective hj]
  · intro a ha; cases ha

private theorem split_eq {i : Fin v} {x y : Tuples v t} {a : Node v k}
    (ha : Link I k (.splitter i) a)
    (hi : C.edge (.source i) (.splitter i) x = C.edge (.source i) (.splitter i) y) :
    C.edge (.splitter i) a x = C.edge (.splitter i) a y := by
  apply C.edge_local _ _ ha x y
  · intro j hj; cases hj
  · intro d hd; cases hd; exact hi

private theorem out_eq (i : Fin v) {x y : Tuples v t} (hc : cut C x = cut C y)
    (hs : ∀ j : ↥(I.side i), firstWords C x j.val = firstWords C y j.val) :
    C.out i x = C.out i y := by
  have hf : ∀ a, Link I k a .fan → C.edge a .fan x = C.edge a .fan y := by
    intro a ha
    cases ha with
    | forward l =>
      apply C.edge_local _ _ (.forward l) x y
      · intro j hj; cases hj
      · intro d hd; cases hd
        exact congrFun ((stripes k n).symm.injective hc) l
  apply C.out_local i x y
  intro a ha
  cases ha with
  | side _ j hj => exact split_eq C (.side i j hj) (hs ⟨j, hj⟩)
  | deliver _ l =>
    apply C.edge_local _ _ (.deliver i l) x y
    · intro j hj; cases hj
    · intro d hd; cases hd
      exact C.edge_local _ _ (.copy i l) x y (by intro j hj; cases hj) hf

/-- Locality implies that the entire (possibly nonlinear) sink computation
factors through the central cut and the receiver's own side information. -/
theorem out_factors (i : Fin v) : Function.FactorsThrough (C.out i) (viewAt C i) := by
  intro x y h
  exact out_eq C i (congrArg Prod.fst h) fun j => start_eq C (congrFun (congrArg Prod.snd h) j)

/-- Enumerate the outputs consistent with the received view. Taking the
image removes duplicates: its sum is the unique output on a feasible view
and zero on an impossible one. -/
def toIndex : IndexCode I t (k * n) where
  enc := cut C
  dec i w s := ∑ a ∈ (Finset.univ.filter fun x => viewAt C i x = (w, s)).image (C.out i), a

theorem toIndex_decode (i : Fin v) (x : Tuples v t) :
    (toIndex C).dec i (cut C x) (fun j => x j.val) = C.out i x := by
  change ∑ a ∈ (Finset.univ.filter fun y => viewAt C i y = viewAt C i x).image (C.out i), a = _
  apply Finset.sum_eq_single_of_mem (C.out i x)
  · exact Finset.mem_image.mpr ⟨x, by simp, rfl⟩
  · intro a ha hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    exact (hne (out_factors C i (Finset.mem_filter.mp hy).2)).elim

/-- Uncoded side links and a copying fan suffice to reproduce all the
original sink responses, not just their joint probability of success. -/
theorem route_toIndex (ht : t ≤ n) :
    let D := route (toIndex C) ht le_rfl
    cut D = cut C ∧ D.out = C.out := by
  refine ⟨?_, funext fun i => funext fun x => toIndex_decode C i x⟩
  funext x
  rw [cut_route]
  funext j
  simp [pad, j.isLt, toIndex]

@[simp] theorem toIndex_success (x : Tuples v t) :
    (toIndex C).Success x ↔ C.Success x := by
  exact forall_congr' fun i => iff_of_eq (congrArg (· = x i) (toIndex_decode C i x))

@[simp] theorem toIndex_successSet : (toIndex C).successSet = C.successSet := by
  ext x
  rw [IndexCode.mem_successSet, MultiUnicastCode.mem_successSet, toIndex_success]

@[simp] theorem toIndex_avgError : (toIndex C).avgError = C.avgError := by
  rw [IndexCode.avgError, MultiUnicastCode.avgError, toIndex_successSet]

/-- The finite-block index converse transfers with no loss of success probability. -/
theorem success_le_of_gap (ht : 0 < t) {δ : ℝ}
    (hgap : (k : ℝ) * n / t + δ ≤ BroadcastRate I) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-δ * t) := by
  rw [← toIndex_avgError C]
  exact (toIndex C).success_le_of_gap ht (by rwa [Nat.cast_mul])

theorem success_le_of_deficit (ht : 0 < t) (hn : n ≤ t) {δ : ℝ}
    (hδ : δ ≤ BroadcastRate I - k) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-δ * t) := by
  apply success_le_of_gap C ht
  have hrate : (k : ℝ) * n / t ≤ k :=
    (div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  linarith

private theorem cut_factors : Function.FactorsThrough (cut C) (firstWords C) := by
  intro x y h
  apply congrArg (stripes k n).symm
  funext l
  apply C.edge_local _ _ (.send l) x y
  · intro j hj; cases hj
  · intro a ha
    cases ha with
    | collect i => exact split_eq C (.collect i) (congrFun h i)

theorem firstWords_injOn : Set.InjOn (firstWords C) C.successSet := by
  intro x hx y hy h
  funext i
  rw [← C.mem_successSet.mp hx i, ← C.mem_successSet.mp hy i]
  exact out_eq C i (cut_factors C h) fun j => congrFun h j.val

/-- The `v` source edges have room for at most `2^(n*v)` successful tuples,
even if the source encoders are neither injective nor balanced. -/
theorem source_success_le :
    1 - C.avgError ≤ (2 : ℝ) ^ (((n : ℝ) - t) * v) := by
  have hc : C.successSet.card ≤ (Finset.univ : Finset (Tuples v n)).card :=
    Finset.card_le_card_of_injOn (firstWords C) (fun _ _ => Finset.mem_univ _)
      (firstWords_injOn C)
  rw [Finset.card_univ, card_tuples] at hc
  rw [MultiUnicastCode.avgError, sub_sub_cancel, sub_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Regard splitter words as the new messages. A receiver simulates its old
output and then applies its own source encoder. Successful tuples remain
distinct, even if the source encoders themselves are not injective. -/
private theorem compress :
    ∃ D : IndexCode I n (k * n), C.successSet.card ≤ D.successSet.card := by
  let obs (i : Fin v) (x : Tuples v t) :=
    (cut C x, fun j : ↥(I.side i) => firstWords C x j.val)
  let answer (i : Fin v) (x : Tuples v t) := firstWords C (fun j => C.out j x) i
  have hobs (i) : Function.FactorsThrough (answer i) (obs i) := by
    intro x y h
    apply start_eq
    exact out_eq C i (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))
  let D : IndexCode I n (k * n) :=
    { enc := Function.extend (firstWords C) (cut C) 0
      dec i := Function.curry (Function.extend (obs i) (answer i) 0) }
  refine ⟨D, Finset.card_le_card_of_injOn (firstWords C) ?_ (firstWords_injOn C)⟩
  intro x hx
  apply D.mem_successSet.mpr
  intro i
  change D.dec i (Function.extend (firstWords C) (cut C) 0 (firstWords C x)) _ = _
  rw [(cut_factors C).extend_apply 0]
  exact ((hobs i).extend_apply 0 x).trans (start_eq C (C.mem_successSet.mp hx i))

end Simulation

/-! ## Exact finite-block reduction -/

/-- When each source word fits, the prescribed successful inputs are exactly
those coverable by storage sets indexed by the raw central transcript. -/
theorem success_on_iff_storage_cover (I : IndexInstance v) (k : ℕ) (ht : t ≤ n)
    (S : Finset (Tuples v t)) :
    (∃ C : MultiUnicastCode (dagOfIndex I k) t n, S ⊆ C.successSet) ↔
      ∃ F : Bits (k * n) → Finset (Tuples v t),
        (∀ u, StorageSet I (F u)) ∧ S ⊆ Finset.univ.biUnion F := by
  rw [← exists_code_iff_storage_cover]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨toIndex C, by rwa [toIndex_successSet]⟩
  · rintro ⟨D, hD⟩
    exact ⟨route D ht le_rfl, by rwa [route_successSet]⟩

private theorem enlarge {u : ℕ} (C : MultiUnicastCode (dagOfIndex I k) u n) (hu : u ≤ t) :
    ∃ D : MultiUnicastCode (dagOfIndex I k) t n, C.successSet.card ≤ D.successSet.card := by
  let embed (x : Tuples v u) := fun i => pad hu (x i)
  let read (x : Tuples v t) := fun i (j : Fin u) => x i (j.castLE hu)
  have hread : Function.LeftInverse read embed := by
    intro x
    funext i j
    simp [read, embed, pad, j.isLt]
  let D : MultiUnicastCode (dagOfIndex I k) t n :=
    { edge a d x := C.edge a d (read x)
      out i x := pad hu (C.out i (read x))
      edge_local a d h x y hs he := C.edge_local a d h (read x) (read y)
        (fun i hi => funext fun j => congrFun (hs i hi) (j.castLE hu)) he
      out_local i x y he := congrArg (pad hu) (C.out_local i (read x) (read y) he) }
  refine ⟨D, Finset.card_le_card_of_injOn embed ?_ hread.injective.injOn⟩
  intro x hx
  apply D.mem_successSet.mpr
  intro i
  change pad hu (C.out i (read (embed x))) = pad hu (x i)
  rw [hread x, C.mem_successSet.mp hx i]

/-- The two problems have identical thresholds for the number of jointly
correct tuples, including when messages are longer than edges. -/
theorem block_success_iff (I : IndexInstance v) (k t n s : ℕ) :
    (∃ C : MultiUnicastCode (dagOfIndex I k) t n, s ≤ C.successSet.card) ↔
    ∃ D : IndexCode I (min t n) (k * n), s ≤ D.successSet.card := by
  constructor
  · rintro ⟨C, hs⟩
    rcases le_total t n with h | h
    · rw [min_eq_left h]
      exact ⟨toIndex C, by rwa [toIndex_successSet]⟩
    · rw [min_eq_right h]
      obtain ⟨D, hD⟩ := compress C
      exact ⟨D, hs.trans hD⟩
  · rintro ⟨D, hs⟩
    obtain ⟨C, hC⟩ := enlarge (route D (min_le_right t n) le_rfl) (min_le_left t n)
    rw [route_successSet] at hC
    exact ⟨C, hs.trans hC⟩

/-- In probability units the change of input space costs `t - n` bits per
source (truncated subtraction). This holds at every blocklength, not just
asymptotically or at small error. -/
theorem block_success_probability_iff (I : IndexInstance v) (k t n : ℕ) (p : ℝ) :
    (∃ C : MultiUnicastCode (dagOfIndex I k) t n, p ≤ 1 - C.avgError) ↔
    ∃ D : IndexCode I (min t n) (k * n), p * 2 ^ ((t - n) * v) ≤ 1 - D.avgError := by
  have h (s : ℕ) :
      p * 2 ^ ((t - n) * v) ≤ (s : ℝ) / 2 ^ (min t n * v) ↔
      p ≤ (s : ℝ) / 2 ^ (t * v) := by
    rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
      ← pow_add, ← Nat.add_mul, Nat.sub_add_min_cancel]
  simp only [MultiUnicastCode.avgError, IndexCode.avgError, sub_sub_cancel, h]
  simp only [le_div_iff₀ (show (0 : ℝ) < 2 ^ (t * v) by positivity), ← Nat.ceil_le]
  exact block_success_iff I k t n _

noncomputable def optimalNetSuccess (I : IndexInstance v) (k t n : ℕ) : ℝ :=
  ⨆ C : MultiUnicastCode (dagOfIndex I k) t n, 1 - C.avgError

/-- The network optimum is attained, including when compression at the
first edges is unavoidable. No independence of the splitter words is needed. -/
theorem optimalNetSuccess_spec (I : IndexInstance v) (k t n : ℕ) :
    IsGreatest (Set.range fun C : MultiUnicastCode (dagOfIndex I k) t n => 1 - C.avgError)
      (optimalSuccess I (min t n) (k * n) / 2 ^ ((t - n) * v)) := by
  obtain ⟨⟨D, hD⟩, hmax⟩ := optimalSuccess_spec I (min t n) (k * n)
  have bound (C : MultiUnicastCode (dagOfIndex I k) t n) :
      1 - C.avgError ≤ optimalSuccess I (min t n) (k * n) / 2 ^ ((t - n) * v) := by
    obtain ⟨E, hE⟩ := (block_success_probability_iff I k t n _).mp ⟨C, le_rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (hE.trans (hmax (Set.mem_range_self E)))
  obtain ⟨C, hC⟩ := (block_success_probability_iff I k t n
    (optimalSuccess I (min t n) (k * n) / 2 ^ ((t - n) * v))).mpr
      ⟨D, by rw [div_mul_cancel₀ _ (by positivity)]; exact hD.ge⟩
  exact ⟨⟨C, le_antisymm (bound C) hC⟩, by rintro _ ⟨E, rfl⟩; exact bound E⟩

theorem optimalNetSuccess_eq (I : IndexInstance v) (k t n : ℕ) :
    optimalNetSuccess I k t n =
      optimalSuccess I (min t n) (k * n) / 2 ^ ((t - n) * v) :=
  (optimalNetSuccess_spec I k t n).csSup_eq

theorem optimalNetSuccess_matched (I : IndexInstance v) (k t : ℕ) :
    optimalNetSuccess I k t t = optimalSuccess I t (k * t) := by
  simp [optimalNetSuccess_eq]

open Filter Topology in
/-- At unit demand the exponent measures the positive part of the index
deficit, not the probability of error. -/
theorem tendsto_successExponent (I : IndexInstance v) (k : ℕ) :
    Tendsto (fun t => -Real.logb 2 (optimalNetSuccess I k t t) / t)
      atTop (𝓝 (max 0 (BroadcastRate I - k))) := by
  simp_rw [optimalNetSuccess_matched]
  refine IndexCoding.tendsto_successExponent I (b := fun t => k * t) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ht.ne')]

theorem source_bound (hv : 0 < v) (C : MultiUnicastCode (dagOfIndex I k) t n)
    (herr : C.avgError < 1 / 2) : t ≤ n := by
  by_contra! ht
  have h : (n : ℝ) * v + 1 ≤ (t : ℝ) * v := by
    exact_mod_cast (show n * v + 1 ≤ t * v from Nat.mul_lt_mul_of_pos_right ht hv)
  have he : ((n : ℝ) - t) * v ≤ -1 := by linarith only [h]
  have hs := (source_success_le C).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [Real.rpow_neg_one] at hs
  linarith only [hs, herr]

open scoped NNReal in
/-- Below half joint error, both the source width and the rounded central
width in `route_block` are necessary, including at zero error. -/
theorem avgError_block_iff (I : IndexInstance v) (k t n : ℕ) (hv : 0 < v) (hk : 0 < k)
    {p : ℝ≥0} (hp : (p : ℝ) < 1 / 2) :
    (∃ C : MultiUnicastCode (dagOfIndex I k) t n, C.avgError ≤ p) ↔
      max t (minBroadcastBits I t p ⌈/⌉ k) ≤ n := by
  rw [max_le_iff, ceilDiv_le_iff_le_mul hk]
  obtain ⟨⟨D, hD⟩, hmin⟩ := minBroadcastBits_spec I t p
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨source_bound hv C (hC.trans_lt hp), hmin ⟨toIndex C, by rwa [toIndex_avgError]⟩⟩
  · rintro ⟨ht, hb⟩
    exact ⟨route D ht hb, by rwa [route_avgError]⟩

theorem zeroError_block_iff (I : IndexInstance v) (k t n : ℕ) (hv : 0 < v) :
    (∃ C : MultiUnicastCode (dagOfIndex I k) t n, C.ZeroError) ↔
    t ≤ n ∧ ∃ D : IndexCode I t (k * n), ∀ x, D.Success x := by
  constructor
  · rintro ⟨C, hC⟩
    have ht := source_bound hv C (by rw [C.avgError_eq_zero_iff.mpr hC]; norm_num)
    exact ⟨ht, toIndex C, fun x => (toIndex_success C x).mpr (hC x)⟩
  · rintro ⟨ht, D, hD⟩
    exact ⟨route D ht le_rfl, fun x => (route_success D ht le_rfl x).mpr (hD x)⟩

/-! ## Integer witnesses for unit rate -/

variable {z : Bool} {p : ℕ}

/-- Rounding up to whole lanes preserves precision `p`: at most `b - k*t`
extra uses are needed, and each costs at most `p` in the unit-rate test. -/
theorem route_unitWitness (C : IndexCode I t b) (hk : 0 < k)
    (h : C.ThresholdWitness z k p) :
    ∃ D : MultiUnicastCode (dagOfIndex I k) t (max t (b ⌈/⌉ k)),
      D.successSet = C.successSet ∧ D.UnitWitness z p := by
  obtain ⟨ht, hb, he⟩ := h
  obtain ⟨D, hs, _⟩ := route_block C hk
  refine ⟨D, hs, ht.trans_le (le_max_left _ _), ?_, ?_⟩
  · have hsize : max t (b ⌈/⌉ k) ≤ t + (b - k * t) := by
      rw [max_le_iff, ceilDiv_le_iff_le_mul hk, mul_add]
      exact ⟨Nat.le_add_right _ _, Nat.sub_le_iff_le_add'.mp (Nat.le_mul_of_pos_left _ hk)⟩
    have hextra : (b - k * t) * (p + 1) ≤ t := by
      rw [Nat.sub_mul, Nat.sub_le_iff_le_add', mul_right_comm k]
      rwa [Nat.succ_mul] at hb
    refine (Nat.mul_le_mul_left p hsize).trans ?_
    rw [mul_add, Nat.succ_mul, mul_comm p (b - k * t)]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ (Nat.le_succ p)).trans hextra) _
  · cases z
    · simpa only [Bool.false_eq_true, ↓reduceIte, hs, mul_comm (p + 1)] using he
    · intro x
      rw [← D.mem_successSet, hs, C.mem_successSet]
      exact he x

/-- At network precision `q = k*(p+1)`, the rate test `q*n ≤ (q+1)*t`
is exactly the index rate test at precision `p` for the `k*n` cut bits. -/
theorem toIndex_thresholdWitness (C : MultiUnicastCode (dagOfIndex I k) t n)
    (hk : 0 < k) (hn : k * (p + 1) ≤ n) (h : C.UnitWitness z (k * (p + 1))) :
    p ≤ t ∧ (toIndex C).ThresholdWitness z k p := by
  obtain ⟨_, hr, he⟩ := h
  have hq := Nat.le_mul_of_pos_left (p + 1) hk
  have ht : p < t := by
    by_contra! ht
    have h' := (Nat.mul_le_mul_left _ (hq.trans hn)).trans (hr.trans (Nat.mul_le_mul_left _ ht))
    rw [Nat.mul_succ, Nat.succ_mul] at h'
    omega
  refine ⟨ht.le, Nat.zero_lt_of_lt ht, ?_, ?_⟩
  · rwa [mul_right_comm k n]
  · cases z
    · simp only [Bool.false_eq_true, ↓reduceIte, toIndex_successSet] at he ⊢
      rw [Nat.succ_mul, ← Nat.sub_le_iff_le_add', ← Nat.mul_sub] at he
      rw [mul_comm C.successSet.card, Nat.succ_mul, ← Nat.sub_le_iff_le_add', ← Nat.mul_sub]
      exact (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hq)).trans he
    · exact fun x => (toIndex_success C x).mpr (he x)

/-- Equivalence of the two operational threshold tests, without assuming
that either limiting rate is attained by a single finite code. -/
theorem unit_iff_broadcast (I : IndexInstance v) (k : ℕ) (z : Bool) (hk : 0 < k) :
    NetAchievableWithError (dagOfIndex I k) z 1 ↔ BroadcastAchievable I z k := by
  rw [netAchievable_unit_iff, broadcastAchievable_nat_iff]
  constructor
  · intro h p
    obtain ⟨t, n, C, hn, hC⟩ := h (k * (p + 1))
    exact ⟨t, k * n, toIndex C, toIndex_thresholdWitness C hk hn hC⟩
  · intro h p
    obtain ⟨t, b, C, ht, hC⟩ := h p
    obtain ⟨D, _, hD⟩ := route_unitWitness C hk hC
    exact ⟨t, _, D, ht.trans (le_max_left _ _), hD⟩

/-! ## Operational rate bounds -/

variable {R : ℝ}

theorem rate_eq (I : IndexInstance v) (z : Bool) :
    sInf {R | BroadcastAchievable I z R} = BroadcastRate I := by
  cases z
  · rfl
  · exact zeroErrorBroadcastRate_eq_broadcastRate I

private theorem broadcast_iff_inf_le :
    BroadcastAchievable I z R ↔ sInf {q | BroadcastAchievable I z q} ≤ R := by
  rw [broadcastAchievable_iff_rate_le]
  cases z <;> rfl

theorem uncoded (I : IndexInstance v) (z : Bool) : BroadcastAchievable I z v :=
  BroadcastAchievable.uncoded I z

theorem one_le_rate (I : IndexInstance v) (z : Bool) (hv : 0 < v) :
    1 ≤ sInf {R | BroadcastAchievable I z R} :=
  le_csInf ⟨_, uncoded I z⟩ fun _ h =>
    (le_sub_comm.mp (asymptoticStorageRate_le_sub_one I hv)).trans (BroadcastAchievable.converse h)

theorem rate_le_card (I : IndexInstance v) (z : Bool) :
    sInf {R | BroadcastAchievable I z R} ≤ (v : ℝ) :=
  broadcast_iff_inf_le.mp (uncoded I z)

private theorem net_le_one (hv : 0 < v)
    (h : NetAchievableWithError (dagOfIndex I k) z R) : R ≤ 1 := by
  by_contra! hR
  let δ := min ((R - 1) / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨t, n, C, hn, _, hr, hC⟩ := h.2 δ hδ 0
  have he : C.avgError ≤ δ := by
    split at hC
    · rw [C.avgError_eq_zero_iff.mpr hC]; exact hδ.le
    · exact hC
  have htn := source_bound hv C (he.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  have : (t : ℝ) / n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast htn)
  linarith [show δ ≤ (R - 1) / 2 from min_le_left _ _]

/-- The positive slack below `R` ensures that the message length also grows
without bound when the edge blocklength grows. -/
theorem broadcast_of_net (h : NetAchievableWithError (dagOfIndex I k) z R)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) : BroadcastAchievable I z (k / r) := by
  intro ε hε T
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / r)
  obtain ⟨t, n, C, hn, hnN, hrate, hC⟩ :=
    h.2 (min (R - r) ε) (lt_min (sub_pos.mpr hrR) hε) N
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrt : r * n ≤ (t : ℝ) := by
    apply (le_div_iff₀ hn').mp
    exact le_trans (by linarith [min_le_left (R - r) ε]) hrate
  have hT : T < t := by
    have ha : (T : ℝ) / r < n := hN.trans_le (by exact_mod_cast hnN)
    have hb := (div_lt_iff₀ hr).mp ha
    rw [mul_comm] at hb
    exact_mod_cast hb.trans_le hrt
  have ht := Nat.zero_lt_of_lt hT
  refine ⟨t, k * n, ht, hT.le, ?_, toIndex C, ?_⟩
  · refine le_trans ?_ (le_add_of_nonneg_right hε.le)
    rw [Nat.cast_mul, div_le_div_iff₀ (Nat.cast_pos.mpr ht) hr, mul_assoc, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left hrt (Nat.cast_nonneg _)
  · by_cases hz : z = true
    · rw [ite_eq_left hz] at hC ⊢
      exact fun x => (toIndex_success C x).mpr (hC x)
    · rw [ite_eq_right hz] at hC ⊢
      rw [toIndex_avgError]
      exact hC.trans (min_le_right _ _)

/-- The central cut imposes `R * β ≤ k` in the original error convention.
Pass through a strictly smaller positive rate only if this bound is violated. -/
theorem net_mul_rate_le (h : NetAchievableWithError (dagOfIndex I k) z R) :
    R * sInf {q | BroadcastAchievable I z q} ≤ k := by
  by_contra! hgt
  have hp := pos_of_mul_pos_right ((Nat.cast_nonneg k).trans_lt hgt) h.1
  obtain ⟨r, hr, hrR⟩ := exists_between ((div_lt_iff₀ hp).mpr hgt)
  have hr₀ := (div_nonneg (Nat.cast_nonneg k) hp.le).trans_lt hr
  exact hr.not_ge ((le_div_comm₀ hr₀ hp).mpr
    (broadcast_iff_inf_le.mp (broadcast_of_net h hr₀ hrR)))

private theorem net_le_ratio (hp : 0 < sInf {q | BroadcastAchievable I z q})
    (h : NetAchievableWithError (dagOfIndex I k) z R) :
    R ≤ (k : ℝ) / sInf {q | BroadcastAchievable I z q} :=
  (le_div_iff₀ hp).mpr (net_mul_rate_le h)

/-- Section 4 before taking extrema. At a positive target rate the only losses
are the single source edge and rounding the central word up to a whole block.
Both translations use codes with the original error criterion. -/
theorem achievable_iff_broadcast (I : IndexInstance v) (k : ℕ) (z : Bool)
    (hv : 0 < v) (hk : 0 < k) (hR : 0 < R) :
    NetAchievableWithError (dagOfIndex I k) z R ↔
      R ≤ 1 ∧ BroadcastAchievable I z (k / R) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  constructor
  · intro h
    refine ⟨net_le_one hv h, broadcast_iff_inf_le.mpr ?_⟩
    rw [le_div_iff₀ hR, mul_comm]
    exact net_mul_rate_le h
  · rintro ⟨hR1, h⟩
    refine ⟨hR.le, fun ε hε N => ?_⟩
    obtain ⟨r, hr, hrR⟩ := exists_between (max_lt hR (sub_lt_self R hε))
    obtain ⟨hr0, hre⟩ := max_lt_iff.mp hr
    -- Reserve half the slack for rounding: k * ceil(b/k) ≤ b + k.
    let δ := min ε ((k / r - k / R) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.mpr (div_lt_div_of_pos_left hk' hr0 hrR)))
    obtain ⟨T, hT⟩ := exists_nat_gt (k / δ)
    obtain ⟨t, b, ht, hTt, hb, C, he⟩ := h δ hδ (max N T)
    obtain ⟨D, _, hD⟩ := route_block C hk
    have hn := ht.trans_le (le_max_left t (b ⌈/⌉ k))
    refine ⟨t, _, D, hn, ((le_max_left _ _).trans hTt).trans (le_max_left _ _),
      hre.le.trans ?_, ?_⟩
    · rw [le_div_comm₀ hr0 (Nat.cast_pos.mpr hn), Nat.cast_max, max_le_iff]
      refine ⟨(le_div_iff₀ hr0).mpr (mul_le_of_le_one_right (by positivity) (hrR.le.trans hR1)),
        le_of_mul_le_mul_left ?_ hk'⟩
      have htδ := (div_lt_iff₀ hδ).mp (hT.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hTt)))
      have hslack : k / R + δ + δ ≤ k / r := by
        linarith only [show δ ≤ (k / r - k / R) / 2 from min_le_right _ _]
      have hceil : k * (b ⌈/⌉ k) ≤ b + k :=
        (Nat.mul_div_le (b + k - 1) k).trans (Nat.sub_le _ _)
      calc
        _ ≤ (b : ℝ) + k := by exact_mod_cast hceil
        _ ≤ (k / r) * t := by
          linarith only [htδ, (div_le_iff₀ (Nat.cast_pos.mpr ht)).mp hb,
            mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg t)]
        _ = _ := by rw [div_mul_eq_mul_div, mul_div_assoc]
    · cases z
      · exact hD.trans_le ((show C.avgError ≤ δ from he).trans (min_le_left _ _))
      · exact D.avgError_eq_zero_iff.mp (hD.trans (C.avgError_eq_zero he))

open Filter in
/-- With strict slack on the central cut, exact decoding is possible at
every sufficiently large edge width, even at `r = 1` if `β < k`. Choose
`β < q < k/r`; the slack `(k - q*r)*n` absorbs the rounded message bit. -/
theorem eventually_zeroError (I : IndexInstance v) (k : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hcut : r * BroadcastRate I < k) :
    ∀ᶠ n : ℕ in atTop, ∃ C : MultiUnicastCode (dagOfIndex I k) ⌈r * n⌉₊ n, C.ZeroError := by
  have hβ : BroadcastRate I < k / r := (lt_div_iff₀ hr).mpr (by rwa [mul_comm])
  obtain ⟨q, hq, hqr⟩ := exists_between hβ
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (eventually_exists_zeroError I (sub_pos.mpr hq)))
  have large {a : ℝ} (ha : 0 < a) (u : ℝ) : ∀ᶠ n : ℕ in atTop, u ≤ a * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually (eventually_ge_atTop u)
  filter_upwards [large hr T, large (sub_pos.mpr ((lt_div_iff₀ hr).mp hqr)) q] with n hTn hs
  let t := ⌈r * n⌉₊
  have hTt : T ≤ t := Nat.cast_le.mp (hTn.trans (Nat.le_ceil _))
  obtain ⟨ht, b, D, hD, hb⟩ := hT t hTt
  rw [← broadcastRate_eq_sub_storageRate, add_comm, sub_add_cancel] at hb
  have hq₀ : 0 ≤ q := le_trans (by positivity) hb
  have htn : t ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hr1)
  have hbn : b ≤ k * n := by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_mul]
    calc
      (b : ℝ) ≤ q * t := (div_le_iff₀ (Nat.cast_pos.mpr ht)).mp hb
      _ ≤ q * (r * n + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le hq₀
      _ ≤ k * (n : ℝ) := by linarith only [hs]
  exact ⟨route D htn hbn, fun x => (route_success D htn hbn x).mpr (hD x)⟩

/-- The endpoint is achievable in the original error convention. With a
positive broadcast rate this uses only the operational code translations;
no storage duality or finite optimizer is needed. -/
theorem isGreatest_rate (I : IndexInstance v) (k : ℕ) (z : Bool) (hk : 0 < k)
    (hp : 0 < sInf {q | BroadcastAchievable I z q}) :
    IsGreatest {R | NetAchievableWithError (dagOfIndex I k) z R}
      (min 1 ((k : ℝ) / sInf {q | BroadcastAchievable I z q})) := by
  have hv : 0 < v := Nat.cast_pos.mp (hp.trans_le (rate_le_card I z))
  refine ⟨?_, fun _ h => le_min (net_le_one hv h) (net_le_ratio hp h)⟩
  have hR := lt_min one_pos (div_pos (Nat.cast_pos.mpr hk) hp)
  refine (achievable_iff_broadcast I k z hv hk hR).mpr ⟨min_le_left _ _, ?_⟩
  rw [broadcast_iff_inf_le, ← le_div_comm₀ hR hp]
  exact min_le_right _ _

theorem net_of_broadcast (I : IndexInstance v) (z : Bool) (hv : 0 < v) (hk : 0 < k) :
    NetAchievableWithError (dagOfIndex I k) z
      (min 1 ((k : ℝ) / sInf {q | BroadcastAchievable I z q})) :=
  (isGreatest_rate I k z hk (zero_lt_one.trans_le (one_le_rate I z hv))).1

theorem capacity_eq (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) (hk : 0 < k) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} =
      min 1 ((k : ℝ) / sInf {q | BroadcastAchievable I z q}) :=
  (isGreatest_rate I k z hk (zero_lt_one.trans_le (one_le_rate I z hv))).csSup_eq

private theorem capacity_eq_all (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} =
      min 1 ((k : ℝ) / sInf {q | BroadcastAchievable I z q}) := by
  rcases eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, zero_div, min_eq_right zero_le_one]
    refine IsGreatest.csSup_eq ⟨zero_netAchievable _ _, fun _ hr => ?_⟩
    simpa only [Nat.cast_zero, zero_div] using
      net_le_ratio (zero_lt_one.trans_le (one_le_rate I z hv)) hr
  · exact capacity_eq I k z hv hk

/-- The source cap can be dropped exactly under the threshold promise,
tested against the broadcast rate for the same error convention. -/
theorem capacity_eq_ratio_iff (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} =
      (k : ℝ) / sInf {q | BroadcastAchievable I z q} ↔
    (k : ℝ) ≤ sInf {q | BroadcastAchievable I z q} := by
  rw [capacity_eq_all I k z hv, min_eq_right_iff,
    div_le_one (zero_lt_one.trans_le (one_le_rate I z hv))]

/-- The ratio also holds for the degenerate empty bundle of lanes. -/
theorem capacity_eq_of_le (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v)
    (h : (k : ℝ) ≤ sInf {q | BroadcastAchievable I z q}) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} =
      (k : ℝ) / sInf {q | BroadcastAchievable I z q} :=
  (capacity_eq_ratio_iff I k z hv).mpr h

/-- Equation (5) before imposing the threshold promise, with the same `β`
for either error convention and any number of central lanes. -/
theorem capacity_eq_min (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} =
      min 1 ((k : ℝ) / BroadcastRate I) := by
  rw [capacity_eq_all I k z hv, rate_eq]

/-- The source and central cuts characterize the closed achievable interval. -/
theorem achievable_iff (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) (R : ℝ) :
    NetAchievableWithError (dagOfIndex I k) z R ↔
      0 ≤ R ∧ R ≤ 1 ∧ R * BroadcastRate I ≤ k := by
  rw [netAchievableWithError_iff _ hv, capacity_eq_min I k z hv, le_min_iff,
    le_div_iff₀ (zero_lt_one.trans_le (broadcastRate_ge_one I hv))]

/-- Finite-block strong converse for either capacity. The central cut controls
the ratio branch; on the clipped branch the source cut gives the stronger
coefficient `v ≥ β`. No positive separation from the endpoint is assumed. -/
theorem success_le_capacity (hv : 0 < v) (z : Bool)
    (C : MultiUnicastCode (dagOfIndex I k) t n) :
    1 - C.avgError ≤ (2 : ℝ) ^
      ((sSup {R | NetAchievableWithError (dagOfIndex I k) z R} * n - t) * BroadcastRate I) := by
  rw [capacity_eq_min I k z hv]
  have hp := zero_lt_one.trans_le (broadcastRate_ge_one I hv)
  rcases le_or_gt (t : ℝ) (min 1 (k / BroadcastRate I) * n) with h | h
  · exact (sub_le_self _ C.avgError_nonneg).trans
      (Real.one_le_rpow (by norm_num) (mul_nonneg (sub_nonneg.mpr h) hp.le))
  rcases le_total (k : ℝ) (BroadcastRate I) with hk | hk
  · have ht : 0 < t := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) h)
    rw [min_eq_right ((div_le_one hp).mpr hk), sub_mul, mul_right_comm, div_mul_cancel₀ _ hp.ne']
    have hs := success_le_of_gap C ht (δ := BroadcastRate I - k * n / (t : ℝ)) (by linarith)
    rwa [neg_sub, sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht.ne'),
      mul_comm (BroadcastRate I)] at hs
  · rw [min_eq_left ((one_le_div hp).mpr hk), one_mul] at h ⊢
    exact (source_success_le C).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left (broadcastRate_le_card I) (sub_nonpos.mpr h.le)))

open Filter Topology in
/-- For this family only, unit capacity is equivalent to subexponential
decay of optimal success at exactly matched widths. -/
theorem unit_iff_successExponent (I : IndexInstance v) (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} = 1 ↔
      Tendsto (fun t => -Real.logb 2 (optimalNetSuccess I k t t) / t) atTop (𝓝 0) := by
  rw [capacity_eq_min I k z hv, min_eq_left_iff,
    one_le_div (zero_lt_one.trans_le (broadcastRate_ge_one I hv))]
  have ht := IndexDAG.tendsto_successExponent I k
  constructor
  · intro h
    rwa [max_eq_left (sub_nonpos.mpr h)] at ht
  · intro h
    exact sub_nonpos.mp ((le_max_right _ _).trans (tendsto_nhds_unique ht h).le)

end IndexDAG

theorem symmetricNetCapacity_dagOfIndex_le_one (I : IndexInstance v) (k : ℕ) (hv : 0 < v) :
    SymmetricNetCapacity (dagOfIndex I k) ≤ 1 :=
  Real.sSup_le (fun _ h => net_le_one hv h) zero_le_one

theorem zeroErrorSymmetricNetCapacity_dagOfIndex_le_one
    (I : IndexInstance v) (k : ℕ) (hv : 0 < v) :
    ZeroErrorSymmetricNetCapacity (dagOfIndex I k) ≤ 1 :=
  Real.sSup_le (fun _ h => net_le_one hv h) zero_le_one

theorem symmetricNetCapacity_dagOfIndex (I : IndexInstance v) (k : ℕ)
    (hv : 0 < v) (hk : 0 < k) :
    SymmetricNetCapacity (dagOfIndex I k) = min 1 ((k : ℝ) / BroadcastRate I) :=
  capacity_eq I k false hv hk

theorem zeroErrorSymmetricNetCapacity_dagOfIndex (I : IndexInstance v) (k : ℕ)
    (hv : 0 < v) (hk : 0 < k) :
    ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = min 1 ((k : ℝ) / ZeroErrorBroadcastRate I) :=
  capacity_eq I k true hv hk

theorem symmetricNetCapacity_dagOfIndex_of_le (I : IndexInstance v) (k : ℕ)
    (hv : 0 < v) (hk : 0 < k) (h : (k : ℝ) ≤ BroadcastRate I) :
    SymmetricNetCapacity (dagOfIndex I k) = (k : ℝ) / BroadcastRate I := by
  rw [symmetricNetCapacity_dagOfIndex I k hv hk,
    min_eq_right ((div_le_one ((Nat.cast_pos.mpr hk).trans_le h)).mpr h)]

theorem zeroErrorSymmetricNetCapacity_dagOfIndex_of_le (I : IndexInstance v) (k : ℕ)
    (hv : 0 < v) (hk : 0 < k) (h : (k : ℝ) ≤ ZeroErrorBroadcastRate I) :
    ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = (k : ℝ) / ZeroErrorBroadcastRate I := by
  rw [zeroErrorSymmetricNetCapacity_dagOfIndex I k hv hk,
    min_eq_right ((div_le_one ((Nat.cast_pos.mpr hk).trans_le h)).mpr h)]

/-- Equality of the two error conventions here follows from index storage
duality, not an assertion about general distributed networks. -/
theorem dagOfIndex_error_conventions (I : IndexInstance v) (k : ℕ) (hv : 0 < v) (hk : 0 < k) :
    ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = SymmetricNetCapacity (dagOfIndex I k) := by
  rw [zeroErrorSymmetricNetCapacity_dagOfIndex I k hv hk,
    symmetricNetCapacity_dagOfIndex I k hv hk, zeroErrorBroadcastRate_eq_broadcastRate]

/-- The source cap is essential when the number of lanes exceeds `β`. -/
theorem dagOfIndex_capacities (I : IndexInstance v) (k : ℕ) (hv : 0 < v) :
    let G := dagOfIndex I k
    let R := min 1 ((k : ℝ) / BroadcastRate I)
    SymmetricNetCapacity G = R ∧ ZeroErrorSymmetricNetCapacity G = R :=
  ⟨capacity_eq_min I k false hv, capacity_eq_min I k true hv⟩

/-- Equation (5) with a common denominator. The positive threshold promise
already implies that there is at least one source. -/
theorem dagOfIndex_capacities_of_le (I : IndexInstance v) (k : ℕ)
    (hk : 0 < k) (h : (k : ℝ) ≤ BroadcastRate I) :
    let G := dagOfIndex I k
    let R := (k : ℝ) / BroadcastRate I
    SymmetricNetCapacity G = R ∧ ZeroErrorSymmetricNetCapacity G = R := by
  have hv : 0 < v := Nat.cast_pos.mp ((Nat.cast_pos.mpr hk).trans_le (h.trans (rate_le_card I false)))
  simpa only [min_eq_right ((div_le_one ((Nat.cast_pos.mpr hk).trans_le h)).mpr h)]
    using dagOfIndex_capacities I k hv

/-- For the circuit graph of Section 3, the index lower bound discharges the
promise in (5), and both network capacities have the same denominator. -/
theorem dagOfIndex_circuit_capacities {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    let G := dagOfIndex (circuitGraph M) (circuitK M)
    let R := (circuitK M : ℝ) / BroadcastRate (circuitGraph M)
    SymmetricNetCapacity G = R ∧ ZeroErrorSymmetricNetCapacity G = R :=
  dagOfIndex_capacities_of_le _ _ (circuitK_pos M hM) (circuitK_le_broadcastRate M hM)

/-- At equal widths, the exact optimum is the density of a maximum storage
set in the determining list, not just an asymptotic estimate. -/
theorem dagOfIndex_circuit_optimalSuccess {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    optimalNetSuccess (circuitGraph M) (circuitK M) t t =
      (storageMax (circuitGraph M) t : ℝ) / 2 ^ (t * circuitD M) := by
  rw [optimalNetSuccess_matched, optimalSuccess_circuitK M hM]

theorem dagOfIndex_circuit_zeroError_iff {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    (∃ C : MultiUnicastCode (dagOfIndex (circuitGraph M) (circuitK M)) t t, C.ZeroError) ↔
      storageMax (circuitGraph M) t = 2 ^ (t * circuitD M) := by
  rw [zeroError_block_iff _ _ _ _ (hM.pos.trans_le (Nat.le_add_right _ _)),
    and_iff_right le_rfl, zeroError_circuitK_iff_storageMax M hM]

/-- The centered rank bound gives an exponent independent of the number of
elements. The distance is not assumed to be computable. -/
theorem dagOfIndex_circuit_success_le {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode (dagOfIndex (circuitGraph M) (circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(2 * M.entropyDistance) * t) :=
  success_le_of_deficit C ht hn (broadcastRate_two_mul_distance_lower_bound M hM)

theorem dagOfIndex_circuit_success_le_of_cover {m q : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i)
    (C : MultiUnicastCode (dagOfIndex (circuitGraph M) (circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(M.entropyDistance / q) * t) :=
  success_le_of_deficit C ht hn (broadcastRate_cover_lower_bound M hM F hF hcover)

/-- Eliminate the unknown broadcast rate from both deficit bounds using (5). -/
theorem dagOfIndex_circuit_gap {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (circuitGraph M) (circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := circuitK M
    let d := M.entropyDistance
    2 * d / (k + 2 * d) ≤ 1 - C ∧ 1 - C ≤ (k + 1) * d / (k + d) := by
  intro G C k d
  let β := BroadcastRate (circuitGraph M)
  have hk : 0 < k := Nat.cast_pos.mpr (circuitK_pos M hM)
  have hd : 0 ≤ d := M.entropyDistance_nonneg
  have hp : 0 < β := hk.trans_le (circuitK_le_broadcastRate M hM)
  have hC : C = k / β := by
    cases z
    · exact (dagOfIndex_circuit_capacities M hM).1
    · exact (dagOfIndex_circuit_capacities M hM).2
  have hlo : 2 * d ≤ β - k := broadcastRate_two_mul_distance_lower_bound M hM
  have hhi : β - k ≤ d * (β + 1) :=
    (div_le_iff₀ (by positivity)).mp (deficit_div_le_entropyDistance M hM)
  have he : 1 - C = (β - k) / β := by rw [hC, sub_div, div_self hp.ne']
  rw [he, div_le_div_iff₀ (by positivity) hp, div_le_div_iff₀ hp (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hk.le]
  · linarith only [mul_le_mul_of_nonneg_left hhi hk.le]

theorem dagOfIndex_unit_iff (I : IndexInstance v) (k : ℕ)
    (hk : 0 < k) (h : (k : ℝ) ≤ BroadcastRate I) :
    (SymmetricNetCapacity (dagOfIndex I k) = 1 ↔ BroadcastRate I = k) ∧
    (ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = 1 ↔ BroadcastRate I = k) := by
  have hp := (Nat.cast_pos.mpr hk).trans_le h
  obtain ⟨ha, hz⟩ := dagOfIndex_capacities_of_le I k hk h
  rw [ha, hz, div_eq_one_iff_eq hp.ne']
  exact ⟨eq_comm, eq_comm⟩

/-- Under the promise in (5), unit capacity has an integer storage witness
at each precision, not necessarily a perfect network code at a finite width. -/
theorem dagOfIndex_unit_iff_forall_storage_witness (I : IndexInstance v) (k : ℕ) (z : Bool)
    (hk : 0 < k) (h : (k : ℝ) ≤ BroadcastRate I) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} = 1 ↔
      ∀ p : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * v * 2 ^ p) < storageMax I t ^ (2 ^ p) * 2 ^ (t * (k * 2 ^ p + 1)) := by
  refine Iff.trans ?_ (eq_threshold_iff_forall_storage_witness
    broadcastRate_eq_sub_storageRate I k h)
  cases z
  · exact (dagOfIndex_unit_iff I k hk h).1
  · exact (dagOfIndex_unit_iff I k hk h).2

/-! ## Effective construction on the finite input tables -/

namespace IndexDAG

def vertexCount (v k : ℕ) := 3 * v + 2 + k + v * k

theorem card_node : Fintype.card (Node v k) = vertexCount v k := by
  rw [← Fintype.card_congr (Node.proxyTypeEquiv v k)]
  simp [Fintype.card_sigma, vertexCount]
  ring

/-- The first two runs of `v` labels give the ordered terminal pairs. -/
def label : Node v k → Fin (vertexCount v k)
  | .source i => ⟨i.val, by unfold vertexCount; omega⟩
  | .dest i => ⟨v + i.val, by unfold vertexCount; omega⟩
  | .splitter i => ⟨2 * v + i.val, by unfold vertexCount; omega⟩
  | .encoder => ⟨3 * v, by unfold vertexCount; omega⟩
  | .fan => ⟨3 * v + 1, by unfold vertexCount; omega⟩
  | .trunk l => ⟨3 * v + 2 + l.val, by unfold vertexCount; omega⟩
  | .port i l => ⟨3 * v + 2 + k + (finProdFinEquiv (i, l)).val,
      Nat.add_lt_add_left (finProdFinEquiv (i, l)).isLt _⟩

/-- A tag consists of the topological level and the index within that level. -/
def tag (a : Node v k) : ℕ × ℕ :=
  (level a, match a with
    | .source i | .dest i | .splitter i => i.val
    | .encoder | .fan => 0
    | .trunk l => l.val
    | .port i l => (finProdFinEquiv (i, l)).val)

def rawTag (v k a : ℕ) : ℕ × ℕ :=
  if a < v then (0, a)
  else if a < 2 * v then (6, a - v)
  else if a < 3 * v then (1, a - 2 * v)
  else if a < 3 * v + 1 then (2, 0)
  else if a < 3 * v + 2 then (4, 0)
  else if a < 3 * v + 2 + k then (3, a - (3 * v + 2))
  else (5, a - (3 * v + 2 + k))

theorem rawTag_label (a : Node v k) : rawTag v k (label a).val = tag a := by
  cases a <;> simp only [label, tag, level] <;> unfold rawTag <;>
    split_ifs <;> first | rfl | (exfalso; omega) | simp only [Nat.add_sub_cancel_left]

private theorem tag_injective : Function.Injective (@tag v k) := by
  intro a d
  cases a <;> cases d <;>
    simp only [tag, level, Prod.mk.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq] <;> simp

noncomputable def numbering (v k : ℕ) : Node v k ≃ Fin (vertexCount v k) :=
  Equiv.ofBijective label <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a d h
    apply tag_injective
    rw [← rawTag_label, ← rawTag_label, h], by rw [card_node, Fintype.card_fin]⟩

private theorem rawTag_number (a : Fin (vertexCount v k)) :
    rawTag v k a.val = tag ((numbering v k).symm a) := by
  rw [← rawTag_label, show label ((numbering v k).symm a) = a from
    (numbering v k).apply_symm_apply a]

/-- Fixed transitions between levels, plus the source, side and delivery
tests. A port belongs to sink `i` exactly when its index divided by `k` is `i`. -/
def rawEdge (r : RawIndex) (k : ℕ) (a d : ℕ × ℕ) : Bool :=
  let p := (a.1, d.1)
  let fixed := (decide (p = (1, 2)) || decide (p = (2, 3))) ||
    (decide (p = (3, 4)) || decide (p = (4, 5)))
  (fixed || (decide (p = (0, 1)) && decide (a.2 = d.2))) ||
    ((decide (p = (1, 6)) && r.2.getD (a.2 + r.1 * d.2) false) ||
      (decide (p = (5, 6)) && decide (a.2 / k = d.2)))

private theorem raw_side (I : IndexInstance v) (i j : Fin v) :
    I.toRaw.2.getD (j.val + I.toRaw.1 * i.val) false = decide (j ∈ I.side i) := by
  change I.toRaw.2.getD (j.val + v * i.val) false = _
  rw [List.getD_eq_getElem?_getD, I.toRaw_entry]
  rfl

private theorem port_owner (i : Fin v) (l : Fin k) :
    (finProdFinEquiv (i, l)).val / k = i.val :=
  congrArg (fun p : Fin v × Fin k => p.1.val) (finProdFinEquiv.symm_apply_apply (i, l))

theorem rawEdge_iff (I : IndexInstance v) (a d : Node v k) :
    rawEdge I.toRaw k (tag a) (tag d) = true ↔ Link I k a d := by
  constructor
  · cases a <;> cases d <;> simp only [tag, level] <;>
      simp [rawEdge, raw_side, port_owner, Fin.val_inj,
        -List.getD_eq_getElem?_getD, -finProdFinEquiv_apply_val]
    · rintro rfl; exact .start _
    · exact .collect _
    · exact .side _ _
    · exact .send _
    · exact .forward _
    · exact .copy _ _
    · rintro rfl; exact .deliver _ _
  · intro h
    cases h <;> simp only [tag, level] <;> simp [rawEdge, raw_side, port_owner,
      -List.getD_eq_getElem?_getD, -finProdFinEquiv_apply_val, *]

private theorem map_range {α : Type} (m : ℕ) (f : ℕ → α) :
    (List.range m).map f = List.ofFn (fun i : Fin m => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

end IndexDAG

/-- A total compiler on raw data. On an actual index table it is the
row-major representation of `dagOfIndex`, as proved below. -/
def rawDagOfIndex (r : RawIndex) (k : ℕ) : RawDAG :=
  let m := vertexCount r.1 k
  (r.1, m, (List.range r.1).map (fun i => (i, r.1 + i)),
    (List.range (m * m)).map fun a =>
      rawEdge r k (rawTag r.1 k (a / m)) (rawTag r.1 k (a % m)))

theorem rawDagOfIndex_spec (I : IndexInstance v) (k : ℕ) :
    ∃ (m : ℕ) (e : (dagOfIndex I k).V ≃ Fin m),
      rawDagOfIndex I.toRaw k = (dagOfIndex I k).toRaw e := by
  classical
  let m := vertexCount v k
  refine ⟨m, numbering v k, ?_⟩
  simp only [rawDagOfIndex, map_range, DAGNetwork.toRaw]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  apply congrArg List.ofFn
  funext a
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  let p := (finProdFinEquiv (m := m) (n := m)).symm a
  change rawEdge I.toRaw k (rawTag v k p.1.val) (rawTag v k p.2.val) = true ↔
    Link I k ((numbering v k).symm p.1) ((numbering v k).symm p.2)
  rw [rawTag_number, rawTag_number, rawEdge_iff]

theorem rawDagOfIndex_valid (I : IndexInstance v) (k : ℕ) :
    IsValidRawDAG (rawDagOfIndex I.toRaw k) := by
  obtain ⟨_, e, he⟩ := rawDagOfIndex_spec I k
  rw [he]
  exact DAGNetwork.isValid_toRaw _ e

namespace IndexDAG

instance instDecidableEqVertex (I : IndexInstance v) (k : ℕ) : DecidableEq (dagOfIndex I k).V :=
  inferInstanceAs (DecidableEq (Node v k))

instance instDecidableRelEdge (I : IndexInstance v) (k : ℕ) : DecidableRel (dagOfIndex I k).Edge :=
  fun a d : Node v k =>
    decidable_of_iff (rawEdge I.toRaw k (tag a) (tag d) = true) (rawEdge_iff I a d)

open Primrec

variable {α : Type} [Primcodable α]

private theorem primrec_vertexCount {v k : α → ℕ} (hv : Primrec v) (hk : Primrec k) :
    Primrec (fun a => vertexCount (v a) (k a)) :=
  nat_add.comp (nat_add.comp (nat_add.comp (nat_mul.comp (const 3) hv) (const 2)) hk)
    (nat_mul.comp hv hk)

private theorem primrec_rawTag {v k u : α → ℕ} (hv : Primrec v) (hk : Primrec k)
    (hu : Primrec u) : Primrec (fun a => rawTag (v a) (k a) (u a)) := by
  have h2 := nat_mul.comp (const 2) hv
  have h3 := nat_mul.comp (const 3) hv
  have hf := nat_add.comp h3 (const 1)
  have ht := nat_add.comp h3 (const 2)
  have hp := nat_add.comp ht hk
  exact Primrec.ite (nat_lt.comp hu hv) ((const 0).pair hu) <|
    Primrec.ite (nat_lt.comp hu h2) ((const 6).pair (nat_sub.comp hu hv)) <|
    Primrec.ite (nat_lt.comp hu h3) ((const 1).pair (nat_sub.comp hu h2)) <|
    Primrec.ite (nat_lt.comp hu hf) (const (2, 0)) <|
    Primrec.ite (nat_lt.comp hu ht) (const (4, 0)) <|
    Primrec.ite (nat_lt.comp hu hp) ((const 3).pair (nat_sub.comp hu ht))
      ((const 5).pair (nat_sub.comp hu hp))

private theorem primrec_rawEdge {r : α → RawIndex} {k : α → ℕ} {u w : α → ℕ × ℕ}
    (hr : Primrec r) (hk : Primrec k) (hu : Primrec u) (hw : Primrec w) :
    Primrec (fun a => rawEdge (r a) (k a) (u a) (w a)) := by
  have hp := (fst.comp hu).pair (fst.comp hw)
  have test (i j : ℕ) := (Primrec.eq.comp hp (const (i, j))).decide
  have fixed := Primrec.or.comp (Primrec.or.comp (test 1 2) (test 2 3))
    (Primrec.or.comp (test 3 4) (test 4 5))
  have start := Primrec.and.comp (test 0 1) (Primrec.eq.comp (snd.comp hu) (snd.comp hw)).decide
  have side := Primrec.and.comp (test 1 6) ((list_getD false).comp (snd.comp hr)
    (nat_add.comp (snd.comp hu) (nat_mul.comp (fst.comp hr) (snd.comp hw))))
  have deliver := Primrec.and.comp (test 5 6)
    (Primrec.eq.comp (nat_div.comp (snd.comp hu) hk) (snd.comp hw)).decide
  exact Primrec.or.comp (Primrec.or.comp fixed start) (Primrec.or.comp side deliver)

end IndexDAG

theorem primrec_rawDagOfIndex : Primrec₂ rawDagOfIndex := by
  have hv : Primrec (fun p : RawIndex × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hm := primrec_vertexCount hv Primrec.snd
  have hf : Primrec (fun p : (RawIndex × ℕ) × ℕ => p.1) := Primrec.fst
  have tagAt {u : (RawIndex × ℕ) × ℕ → ℕ} (hu : Primrec u) :=
    primrec_rawTag (hv.comp hf) (Primrec.snd.comp hf) hu
  have ht := Primrec.snd.pair (Primrec.nat_add.comp (hv.comp hf) Primrec.snd)
  have he := primrec_rawEdge (Primrec.fst.comp hf) (Primrec.snd.comp hf)
    (tagAt (Primrec.nat_div.comp Primrec.snd (hm.comp hf)))
    (tagAt (Primrec.nat_mod.comp Primrec.snd (hm.comp hf)))
  exact (hv.pair (hm.pair ((Primrec.list_map (Primrec.list_range.comp hv) ht.to₂).pair
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hm hm)) he.to₂)))).to₂

theorem computable_rawDagOfIndex : Computable₂ rawDagOfIndex := primrec_rawDagOfIndex.to_comp

end NetworkCoding

#print axioms NetworkCoding.dagOfIndex
#print axioms NetworkCoding.IndexDAG.source_edge_iff
#print axioms NetworkCoding.IndexDAG.side_edge_iff
#print axioms NetworkCoding.IndexDAG.trunk_path_iff
#print axioms NetworkCoding.IndexDAG.port_path_iff
#print axioms NetworkCoding.rawDagOfIndex_spec
#print axioms NetworkCoding.rawDagOfIndex_valid
#print axioms NetworkCoding.primrec_rawDagOfIndex
#print axioms NetworkCoding.computable_rawDagOfIndex
#print axioms NetworkCoding.IndexDAG.route_avgError
#print axioms NetworkCoding.IndexDAG.route_block
#print axioms NetworkCoding.IndexDAG.cut_route
#print axioms NetworkCoding.IndexDAG.toIndex
#print axioms NetworkCoding.IndexDAG.toIndex_decode
#print axioms NetworkCoding.IndexDAG.route_toIndex
#print axioms NetworkCoding.IndexDAG.toIndex_avgError
#print axioms NetworkCoding.IndexDAG.source_success_le
#print axioms NetworkCoding.IndexDAG.success_on_iff_storage_cover
#print axioms NetworkCoding.IndexDAG.block_success_iff
#print axioms NetworkCoding.IndexDAG.block_success_probability_iff
#print axioms NetworkCoding.IndexDAG.optimalNetSuccess_spec
#print axioms NetworkCoding.IndexDAG.optimalNetSuccess_eq
#print axioms NetworkCoding.IndexDAG.optimalNetSuccess_matched
#print axioms NetworkCoding.IndexDAG.tendsto_successExponent
#print axioms NetworkCoding.IndexDAG.avgError_block_iff
#print axioms NetworkCoding.IndexDAG.zeroError_block_iff
#print axioms NetworkCoding.IndexDAG.source_bound
#print axioms NetworkCoding.IndexDAG.success_le_of_gap
#print axioms NetworkCoding.IndexDAG.route_unitWitness
#print axioms NetworkCoding.IndexDAG.toIndex_thresholdWitness
#print axioms NetworkCoding.IndexDAG.unit_iff_broadcast
#print axioms NetworkCoding.IndexDAG.broadcast_of_net
#print axioms NetworkCoding.IndexDAG.net_mul_rate_le
#print axioms NetworkCoding.IndexDAG.achievable_iff_broadcast
#print axioms NetworkCoding.IndexDAG.eventually_zeroError
#print axioms NetworkCoding.IndexDAG.isGreatest_rate
#print axioms NetworkCoding.IndexDAG.net_of_broadcast
#print axioms NetworkCoding.IndexDAG.capacity_eq
#print axioms NetworkCoding.IndexDAG.capacity_eq_ratio_iff
#print axioms NetworkCoding.IndexDAG.capacity_eq_of_le
#print axioms NetworkCoding.IndexDAG.capacity_eq_min
#print axioms NetworkCoding.IndexDAG.achievable_iff
#print axioms NetworkCoding.IndexDAG.success_le_capacity
#print axioms NetworkCoding.IndexDAG.unit_iff_successExponent
#print axioms NetworkCoding.symmetricNetCapacity_dagOfIndex
#print axioms NetworkCoding.zeroErrorSymmetricNetCapacity_dagOfIndex
#print axioms NetworkCoding.symmetricNetCapacity_dagOfIndex_of_le
#print axioms NetworkCoding.zeroErrorSymmetricNetCapacity_dagOfIndex_of_le
#print axioms NetworkCoding.dagOfIndex_error_conventions
#print axioms NetworkCoding.dagOfIndex_capacities
#print axioms NetworkCoding.dagOfIndex_capacities_of_le
#print axioms NetworkCoding.dagOfIndex_circuit_capacities
#print axioms NetworkCoding.dagOfIndex_circuit_optimalSuccess
#print axioms NetworkCoding.dagOfIndex_circuit_zeroError_iff
#print axioms NetworkCoding.dagOfIndex_circuit_success_le
#print axioms NetworkCoding.dagOfIndex_circuit_success_le_of_cover
#print axioms NetworkCoding.dagOfIndex_circuit_gap
#print axioms NetworkCoding.dagOfIndex_unit_iff
#print axioms NetworkCoding.dagOfIndex_unit_iff_forall_storage_witness
#print axioms NetworkCoding.IndexDAG.instDecidableEqVertex
#print axioms NetworkCoding.IndexDAG.instDecidableRelEdge
