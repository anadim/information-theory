module

public import K2.MainTheorem
public import NetworkCoding.BroadcastLowerCert
public import NetworkCoding.DiamondBalance
public import NetworkCoding.DiamondDouble
public import NetworkCoding.DiamondRounding

@[expose] public section

/-!
# Uncomputability of one-message two-relay diamond capacity

Rounding down gives a dyadic mesh covering of the broadcast region. The
quantitative converse supplies a precision at which *every* surviving grid
point is close to the region. Grouping uses of the same diamond clears
the denominators and amplifies the cut deficit at once. Thus even a fixed
error estimate on product first hops with integer link budgets would give
arbitrary precision for both the broadcast region and its sum capacity.
For the unit mesh one can even require equal, strictly positive budgets
and strictly positive dyadic first hops. Balance the rates with private
wires, round the channel, and query half a bit below the balanced target.
This reserves half a bit for each direction of the channel comparison.

For the sum alone, a one-sided search suffices: dovetail cut rejections
with certified lower bounds. No rate of convergence of either is needed.
The rounded diagonal query also preserves saturation versus a fixed
shortfall, so even these one-sided rejections cannot be enumerated on
the strictly positive dyadic, equal-link family.
-/

namespace NetworkCoding

open K2 Real

namespace Diamond

def natDiamond (W : RationalDMBC) (p : ℕ × ℕ) : PrimitiveDiamondNet :=
  diamondOfDMBC W p.1 p.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma lookup {a b : ℕ} (W : Fin a → Fin b → ℚ) (x : Fin a) (y : Fin b) :
    (List.ofFn (fun k : Fin (a * b) =>
        ratToPair (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))).getD
      (x.val * b + y.val) (0,1) = ratToPair (W x y) := by
  have h : x.val * b + y.val = (finProdFinEquiv (x,y)).val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [h, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Fin.isLt _)]
  simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

private def entry (w : RawDMBC) (k : ℕ) : ℕ × ℕ :=
  let b := w.2.1
  let c := w.2.2.1
  let x := k / (b*c)
  let r := k % (b*c)
  mulPair (w.2.2.2.1.getD (x*b + r/c) (0,1)) (w.2.2.2.2.getD (x*c + r%c) (0,1))

open Primrec in
private lemma entry_primrec : Primrec₂ entry := by
  have hb : Primrec (fun p : RawDMBC × ℕ => p.1.2.1) := fst.comp (snd.comp fst)
  have hc : Primrec (fun p : RawDMBC × ℕ => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have ht : Primrec (fun p : RawDMBC × ℕ => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have hx := nat_div.comp snd (nat_mul.comp hb hc)
  have hr := nat_mod.comp snd (nat_mul.comp hb hc)
  have hy := (list_getD (0,1)).comp (fst.comp ht) (nat_add.comp (nat_mul.comp hx hb)
    (nat_div.comp hr hc))
  have hz := (list_getD (0,1)).comp (snd.comp ht) (nat_add.comp (nat_mul.comp hx hc)
    (nat_mod.comp hr hc))
  exact (primrec_mulPair.comp hy hz).to₂

open Primrec in
/-- The table for one grid query is produced by exact fraction operations. -/
theorem primrec_natDiamond_raw :
    Primrec₂ (fun W p => (natDiamond W p).toRaw) := by
  have hw : Primrec (fun t : RationalDMBC × ℕ × ℕ => t.1.toRaw) :=
    RationalDMBC.primrec_toRaw.comp fst
  have ha := fst.comp hw
  have hb := fst.comp (snd.comp hw)
  have hc := fst.comp (snd.comp (snd.comp hw))
  have htable := list_map (list_range.comp (nat_mul.comp ha (nat_mul.comp hb hc)))
    (entry_primrec.comp (hw.comp fst) snd).to₂
  refine ((ha.pair (hb.pair (hc.pair htable))).pair
    (((fst.comp snd).pair (const 1)).pair ((snd.comp snd).pair (const 1)))).to₂.of_eq ?_
  intro W ij
  have hnat (n : ℕ) : nonnegRatPair n = (n, 1) := by simp [nonnegRatPair]
  simp only [natDiamond, PrimitiveDiamondNet.toRaw, diamondOfDMBC, hnat]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
  apply List.ext_getElem (by simp [RationalDMBC.toRaw])
  intro k hk hk'
  rw [List.length_ofFn] at hk'
  let xyz := finProdFinEquiv.symm (⟨k, hk'⟩ : Fin (W.a * (W.b * W.c)))
  let yz := finProdFinEquiv.symm xyz.2
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact (congrArg₂ mulPair (lookup W.W_Y xyz.1 yz.1) (lookup W.W_Z xyz.1 yz.2)).trans
    (mulPair_spec (W.W_Y_nonneg _ _) (W.W_Z_nonneg _ _))

lemma computable_width : Computable width := by
  have hr := Primrec.snd.comp RationalDMBC.primrec_toRaw
  have hb := Primrec.fst.comp hr
  have hc := Primrec.fst.comp (Primrec.snd.comp hr)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp hb hc) (Primrec.const 1)).to_comp.of_eq
    fun W => rfl

def dyadicDiamond (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) : PrimitiveDiamondNet :=
  diamondOfDMBC W (p.1 / (2 : ℚ)^s) (p.2 / (2 : ℚ)^s) (by positivity) (by positivity)

@[simp] lemma dyadicDiamond_zero (W : RationalDMBC) (p : ℕ × ℕ) :
    dyadicDiamond W 0 p = natDiamond W p := by
  simp [dyadicDiamond, natDiamond]

open Primrec in
theorem primrec_dyadicDiamond_raw :
    Primrec₂ fun x : RationalDMBC × ℕ => fun p => (dyadicDiamond x.1 x.2 p).toRaw := by
  have hd : Primrec fun t : (RationalDMBC × ℕ) × ℕ × ℕ => 2 ^ t.1.2 :=
    K2.TransferBridge.primrec_nat_pow.comp (const 2) (snd.comp fst)
  have hw := fst.comp (primrec_natDiamond_raw.comp ((fst (β := ℕ)).comp fst) snd)
  refine (hw.pair ((primrec_reduceFrac.comp ((fst.comp snd).pair hd)).pair
    (primrec_reduceFrac.comp ((snd.comp snd).pair hd)))).to₂.of_eq ?_
  intro x p
  rw [reduceFrac_eq_ratToPair _ _ (Nat.two_pow_pos _),
    reduceFrac_eq_ratToPair _ _ (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]
  rfl

def coord (s i : ℕ) : RatRep := ⟨false, i, 2^s - 1⟩

open Primrec in
private lemma primrec_coord : Primrec₂ coord :=
  (RatRep.primrec_mk.comp ((const false).pair (snd.pair
    (nat_sub.comp (K2.TransferBridge.primrec_nat_pow.comp (const 2) fst) (const 1))))).to₂

private lemma coord_value (s i : ℕ) : (coord s i).toReal = i / (2 : ℝ)^s := by
  rw [RatRep.toReal_of_false (by rfl)]
  simp [coord, RatRep.den, Nat.sub_add_cancel Nat.one_le_two_pow]

def point (s : ℕ) (p : ℕ × ℕ) := (coord s p.1, coord s p.2)

def grid (test : ℕ × ℕ → Bool) (s n : ℕ) :=
  ((List.range n).filter fun k => test (Nat.unpair k)).map fun k => point s (Nat.unpair k)

def gridSize (W : RationalDMBC) (s : ℕ) := (width W * 2^s)^2

private lemma computable_grid {α : Type} [Primcodable α] {input : α → RationalDMBC × ℕ}
    (hi : Computable input) {test : α → ℕ × ℕ → Bool} (ht : Computable₂ test) :
    Computable fun x => grid (test x) (input x).2 (gridSize (input x).1 (input x).2) := by
  let step (x : α × ℕ × List (RatRep × RatRep)) :=
    cond (test x.1 (Nat.unpair x.2.1)) (x.2.2 ++ [point (input x.1).2 (Nat.unpair x.2.1)]) x.2.2
  have hmesh := Computable.snd.comp hi
  have hpow := K2.TransferBridge.primrec_nat_pow.to_comp.comp (Computable.const 2) hmesh
  have hs : Computable step := by
    have hp : Computable (fun x : α × ℕ × List (RatRep × RatRep) =>
        Nat.unpair x.2.1) := Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd)
    have hpt := (primrec_coord.to_comp.comp (hmesh.comp Computable.fst)
      (Computable.fst.comp hp)).pair (primrec_coord.to_comp.comp (hmesh.comp Computable.fst)
        (Computable.snd.comp hp))
    exact Computable.cond (ht.comp Computable.fst hp)
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd) hpt)
      (Computable.snd.comp Computable.snd)
  have hb : Computable fun x => gridSize (input x).1 (input x).2 :=
    K2.TransferBridge.primrec_nat_pow.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (computable_width.comp (Computable.fst.comp hi)) hpow)
      (Computable.const 2)
  refine (Computable.nat_rec hb (Computable.const []) hs.to₂).of_eq fun x => ?_
  induction gridSize (input x).1 (input x).2 with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [ih]
    cases h : test x (Nat.unpair n) <;>
      simp [grid, step, List.range_succ, List.filter_append, h]

lemma dyadic_saturation (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) :
    DiamondCapacity (dyadicDiamond W s p) = (p.1 : ℝ) / 2^s + (p.2 : ℝ) / 2^s ↔
      InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) := by
  simpa only [dyadicDiamond, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
    diamond_saturation W (p.1 / (2 : ℚ)^s) (p.2 / (2 : ℚ)^s) (by positivity) (by positivity)

lemma nat_saturation (W : RationalDMBC) (p : ℕ × ℕ) :
    DiamondCapacity (natDiamond W p) = (p.1 : ℝ) + p.2 ↔
      InCapacityRegion W ((p.1 : ℝ), (p.2 : ℝ)) := by
  simpa using dyadic_saturation W 0 p

private lemma round_down (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let d := (2 : ℝ)^s
    (⌊r * d⌋₊ : ℝ) / d ≤ r ∧ |r - (⌊r * d⌋₊ : ℝ) / d| ≤ 1 / d := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  have hl := (div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg hr hd.le))
  refine ⟨hl, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add, ← add_div, le_div_iff₀ hd,
    add_comm]
  exact (Nat.lt_floor_add_one _).le

/-- Rounding down covers the region even while infeasible points are still
waiting for rejection. -/
private theorem grid_cover (W : RationalDMBC) (s : ℕ) (test : ℕ × ℕ → Bool)
    {η : ℝ} (hmesh : 1 / (2 : ℝ)^s ≤ η)
    (keep : ∀ p, Nat.pair p.1 p.2 < gridSize W s →
      InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) → test p = true) :
    ∀ R, InCapacityRegion W R → ∃ q ∈ grid test s (gridSize W s),
      |R.1 - q.1.toReal| ≤ η ∧ |R.2 - q.2.toReal| ≤ η := by
  intro R hR
  let p := (⌊R.1 * 2^s⌋₊, ⌊R.2 * 2^s⌋₊)
  obtain ⟨hx, ex⟩ := round_down s hR.1
  obtain ⟨hy, ey⟩ := round_down s hR.2.1
  have hin : InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) :=
    inCapacityRegion_downward hR (by positivity) (by positivity) hx hy
  have bound {r : ℝ} {a : ℕ} (ha : 0 < a) (h : r ≤ logb 2 (a : ℝ)) :
      ⌊r * 2^s⌋₊ ≤ a * 2^s := by
    have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr ha) (show (a : ℝ) ≤ 2^a by exact_mod_cast Nat.lt_two_pow_self.le)
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (h.trans hlog) (by positivity)
  have hb := bound W.b_pos (inCapacityRegion_le_logb_left hR)
  have hc := bound W.c_pos (inCapacityRegion_le_logb_right hR)
  have hk : Nat.pair p.1 p.2 < gridSize W s := by
    apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
    apply Nat.pow_le_pow_left
    simp only [p, width, Nat.add_mul, Nat.one_mul]
    have := Nat.two_pow_pos s
    omega
  have htest := keep p hk hin
  refine ⟨point s p, List.mem_map.mpr ⟨Nat.pair p.1 p.2, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [List.mem_filter, List.mem_range, Nat.unpair_pair] using And.intro hk htest
  · rw [Nat.unpair_pair]
  · simpa only [point, coord_value] using ex.trans hmesh
  · simpa only [point, coord_value] using ey.trans hmesh

private theorem grid_spec (W : RationalDMBC) (s : ℕ) (test : ℕ × ℕ → Bool)
    {α η : ℝ} (hα : 0 < α) (hmesh : 1 / (2 : ℝ)^s ≤ η) (hloss : 12 * α / log 2 ≤ η)
    (spec : ∀ p, Nat.pair p.1 p.2 < gridSize W s →
      (InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) → test p = true) ∧
      (test p = true → InCapacityRegion W (max 0 ((p.1 : ℝ) / 2^s - 12 * α / log 2),
        max 0 ((p.2 : ℝ) / 2^s - 12 * α / log 2)))) :
    ApproximatesCapacityRegion W (grid test s (gridSize W s)) η := by
  refine ⟨grid_cover W s test hmesh (fun p hp => (spec p hp).1), ?_⟩
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  let p := Nat.unpair k
  obtain ⟨hbound, ht⟩ := List.mem_filter.mp hk
  have hin := (spec p (by rw [Nat.pair_unpair]; exact List.mem_range.mp hbound)).2 ht
  have hi (a : ℝ) (ha : 0 ≤ a) : |max 0 (a - 12 * α / log 2) - a| ≤ η := by
    have hd : 0 < 12 * α / log 2 := div_pos (by positivity) (log_pos (by norm_num))
    have hm := max_le ha (sub_le_self a hd.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith [le_max_right (0 : ℝ) (a - 12 * α / log 2)]
  refine ⟨_, hin, ?_⟩
  simp only [point, coord_value, p]
  exact ⟨hi _ (by positivity), hi _ (by positivity)⟩

/-- Even a one-sided test allowing the explicit `slack W 1` gray zone
would give a forbidden fixed-accuracy Hausdorff approximation. -/
theorem no_cut_filter (test : RationalDMBC → ℕ × ℕ → Bool) (ht : Computable₂ test)
    (keep : ∀ W p, DiamondCapacity (natDiamond W p) = (p.1 : ℝ) + p.2 → test W p = true)
    (close : ∀ W p, test W p = true →
      (p.1 : ℝ) + p.2 ≤ DiamondCapacity (natDiamond W p) + slack W 1) : False := by
  have hd : 0 < 12 * 1 / log 2 := div_pos (by norm_num) (log_pos (by norm_num))
  apply K2.K2_capacity_region_uncomputable (1 + 12 * 1 / log 2) (by positivity)
  refine ⟨_, computable_grid (Computable.id.pair (Computable.const 0)) ht, fun W =>
    grid_spec W 0 (test W) zero_lt_one (by simpa using hd.le) (by linarith) ?_⟩
  intro p _
  simp only [pow_zero, div_one]
  refine ⟨fun h => keep W p ((nat_saturation W p).mpr h), fun h => ?_⟩
  simpa only [Rat.cast_natCast] using near_broadcast (W := W) (c₁ := p.1) (c₂ := p.2)
    (by positivity) (by positivity) zero_lt_one (by
      simpa only [natDiamond, Rat.cast_natCast] using close W p h)

def precision (W : RationalDMBC) : ℕ := 11 + width W * 2

lemma computable_precision : Computable precision :=
  Primrec.nat_add.to_comp.comp (Computable.const 11)
    (Primrec.nat_mul.to_comp.comp computable_width (Computable.const 2))

lemma precision_spec (W : RationalDMBC) :
    2 / (2 : ℝ) ^ precision W ≤ slack W 1 := by
  have hw : 1 ≤ width W := by unfold width; omega
  have hp : (2048 : ℝ) * (width W : ℝ)^2 ≤ 2 ^ precision W := by
    have hx : (width W : ℝ) ≤ 2 ^ width W := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [precision, pow_add, pow_mul]
    norm_num
    gcongr
  have hw' : (1 : ℝ) ≤ width W := by exact_mod_cast hw
  have hsq : (1 : ℝ) ≤ (width W : ℝ)^2 := one_le_pow₀ hw'
  refine le_min ?_ ?_
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ precision W)]
    linarith
  · rw [gap, ← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Impossibility already on integer-budget, product-law instances, at a
single precision computable just from the two output alphabet sizes. -/
theorem no_grid_approximation :
    ¬ ∃ f : RationalDMBC → ℕ × ℕ → ℕ, Computable₂ f ∧
      ∀ W p, |(f W p : ℝ) / 2 ^ precision W - DiamondCapacity (natDiamond W p)| ≤
        (1 : ℝ) / 2 ^ precision W := by
  rintro ⟨f, hf, h⟩
  let test (W : RationalDMBC) (p : ℕ × ℕ) :=
    decide ((p.1 + p.2) * 2 ^ precision W ≤ f W p + 1)
  have ht : Computable₂ test := by
    have hsum : Computable (fun t : RationalDMBC × ℕ × ℕ => t.2.1 + t.2.2) :=
      Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)
    have hl := Primrec.nat_mul.to_comp.comp hsum
      (K2.TransferBridge.primrec_nat_pow.to_comp.comp (Computable.const 2)
        (computable_precision.comp Computable.fst))
    exact (Primrec.nat_le.decide.to_comp.comp hl (Primrec.succ.to_comp.comp hf)).to₂
  have htest (W p) : test W p = true ↔
      (p.1 : ℝ) + p.2 ≤ (f W p : ℝ) / 2 ^ precision W + 1 / 2 ^ precision W := by
    rw [← add_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ precision W)]
    unfold test
    rw [decide_eq_true_eq]
    norm_cast
  refine no_cut_filter test ht ?_ ?_
  · intro W p hp
    apply (htest W p).mpr
    linarith [(abs_le.mp (h W p)).1]
  · intro W p hp
    have hs : 1 / (2 : ℝ) ^ precision W + 1 / 2 ^ precision W ≤ slack W 1 := by
      rw [← add_div, one_add_one_eq_two]
      exact precision_spec W
    linarith [(abs_le.mp (h W p)).2, (htest W p).mp hp]

def signed (q : RawEstimate) : RatRep := ⟨q.1, q.2.1, q.2.2⟩

private lemma signed_value (q : RawEstimate) : (signed q).toReal = estimateValue q := by
  cases h : q.1 <;> simp [signed, RatRep.toReal, RatRep.toRat, RatRep.den, estimateValue, h]

/-! ## A finite, nonadaptive reduction for every dyadic mesh -/

private def doubleChannel (W : RationalDMBC) : RationalDMBC where
  a := W.a * W.a
  b := W.b * W.b
  c := W.c * W.c
  a_pos := Nat.mul_pos W.a_pos W.a_pos
  b_pos := Nat.mul_pos W.b_pos W.b_pos
  c_pos := Nat.mul_pos W.c_pos W.c_pos
  W_Y x y := W.W_Y (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
    W.W_Y (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
  W_Z x z := W.W_Z (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm z).1 *
    W.W_Z (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm z).2
  W_Y_nonneg _ _ := mul_nonneg (W.W_Y_nonneg _ _) (W.W_Y_nonneg _ _)
  W_Z_nonneg _ _ := mul_nonneg (W.W_Z_nonneg _ _) (W.W_Z_nonneg _ _)
  W_Y_sum_one x := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := W.b) (n := W.b)), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ← Finset.mul_sum, W.W_Y_sum_one, mul_one]
  W_Z_sum_one x := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := W.c) (n := W.c)), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ← Finset.mul_sum, W.W_Z_sum_one, mul_one]

private lemma double_product (W : RationalDMBC) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    double (diamondOfDMBC W a b ha hb) =
      diamondOfDMBC (doubleChannel W) (2*a) (2*b) (by positivity) (by positivity) := by
  unfold double diamondOfDMBC doubleChannel
  congr 1
  funext x y z
  exact mul_mul_mul_comm _ _ _ _

private lemma iter_product (W : RationalDMBC) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    double^[k] (diamondOfDMBC W a b ha hb) =
      diamondOfDMBC (doubleChannel^[k] W) (2^k*a) (2^k*b) (by positivity) (by positivity) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, double_product, pow_succ', mul_assoc]

/-- `K` bounds the estimate's additive error. Each extra bit of mesh
precision costs four doublings in the explicit stability modulus. -/
def depth (K : ℕ) (W : RationalDMBC) (s : ℕ) := precision W + (s+5)*4 + K

private lemma computable_depth (K : ℕ) : Computable₂ (depth K) :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (computable_precision.comp Computable.fst) (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 5))
      (Computable.const 4))) (Computable.const K)).to₂

private lemma depth_spec (K : ℕ) (W : RationalDMBC) (s : ℕ) :
    2 * (K : ℝ) ≤ 2 ^ depth K W s * slack W (1 / (2 : ℝ)^(s+5)) := by
  let a := 1 / (2 : ℝ)^(s+5)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 2^(s+5))).mpr
    (one_le_pow₀ (by norm_num))
  have h : 2 / (2 : ℝ)^(precision W + (s+5)*4) ≤ slack W a := by
    calc
      _ = 2 / (2 : ℝ)^precision W * a^4 := by
        rw [pow_add, pow_mul, ← div_div]
        simp only [a, div_eq_mul_inv, one_mul, inv_pow]
      _ ≤ slack W 1 * a^4 := mul_le_mul_of_nonneg_right (precision_spec W) (by positivity)
      _ ≤ _ := by
        refine le_min ((mul_le_of_le_one_left (by positivity : 0 ≤ a^4)
          (min_le_left _ _)).trans (pow_le_of_le_one ha.le ha' (by decide))) ?_
        exact (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) _) (pow_nonneg ha.le 4)).trans_eq
          (by unfold gap; ring)
  have hk : (K : ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(precision W + (s+5)*4))).mp h
  rw [depth, pow_add]
  change _ ≤ _ * slack W a
  linarith only [hk, mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 ^ K)]

def gridQuery (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) : PrimitiveDiamondNet :=
  double^[depth K W s] (dyadicDiamond W s p)

private lemma computable_doubling :
    Computable₂ fun D : PrimitiveDiamondNet => fun k : ℕ => double^[k] D := by
  apply (PrimitiveDiamondNet.computable_iff _).mpr
  have hi : Primrec (fun t : RawDiamond × ℕ => doubleRaw^[t.2] t.1) :=
    Primrec.nat_iterate Primrec.snd Primrec.fst (primrec_doubleRaw.comp Primrec.snd).to₂
  exact (hi.comp ((PrimitiveDiamondNet.primrec_toRaw.comp Primrec.fst).pair Primrec.snd)).to_comp.of_eq
    fun t => (doubling_spec t.1 t.2).1

private lemma computable_dyadic :
    Computable fun t : (RationalDMBC × ℕ) × ℕ × ℕ => dyadicDiamond t.1.1 t.1.2 t.2 :=
  (PrimitiveDiamondNet.computable_iff _).mpr primrec_dyadicDiamond_raw.to_comp

theorem computable_gridQuery_raw (K : ℕ) :
    Computable₂ fun x : RationalDMBC × ℕ => fun p => (gridQuery K x.1 x.2 p).toRaw := by
  exact PrimitiveDiamondNet.primrec_toRaw.to_comp.comp (computable_doubling.comp computable_dyadic
    ((computable_depth K).comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)))

private lemma grouped_product (W : RationalDMBC) {s k : ℕ} (hs : s ≤ k) (p : ℕ × ℕ) :
    double^[k] (dyadicDiamond W s p) =
      natDiamond (doubleChannel^[k] W) (2^(k-s) * p.1, 2^(k-s) * p.2) := by
  have he (i : ℕ) : (2 : ℚ)^k * (i / (2 : ℚ)^s) = ((2^(k-s) * i : ℕ) : ℚ) := by
    push_cast
    rw [pow_sub₀ _ (by norm_num) hs, div_eq_mul_inv]
    ring
  simp only [dyadicDiamond, iter_product, he, natDiamond]

private lemma scaled_cut {s k : ℕ} (hs : s ≤ k) (p : ℕ × ℕ) :
    ((2^(k-s) * (p.1 + p.2) : ℕ) : ℝ) =
      (2 : ℝ)^k * ((p.1 : ℝ) / 2^s + (p.2 : ℝ) / 2^s) := by
  push_cast
  rw [pow_sub₀ _ (by norm_num) hs]
  ring

/-- All queries are themselves products of two rational broadcast marginals
with integer link budgets, not just arbitrary valid joint tables. -/
theorem gridQuery_product (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) :
    ∃ V, gridQuery K W s p =
      natDiamond V (2^(depth K W s - s) * p.1, 2^(depth K W s - s) * p.2) :=
  ⟨_, grouped_product W (show s ≤ depth K W s by unfold depth; omega) p⟩

theorem gridQuery_positiveDyadic (K : ℕ) {W : RationalDMBC} (hw : PositiveDyadic W)
    (s : ℕ) (p : ℕ × ℕ) :
    ∃ V, PositiveDyadic V ∧ gridQuery K W s p =
      natDiamond V (2^(depth K W s - s) * p.1, 2^(depth K W s - s) * p.2) := by
  refine ⟨_, ?_, grouped_product W (show s ≤ depth K W s by unfold depth; omega) p⟩
  induction depth K W s with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨d, hy, hz⟩ := ih
    exact ⟨d+d, fun x y => mul_dyadic (hy _ _) (hy _ _), fun x z => mul_dyadic (hz _ _) (hz _ _)⟩

def accept (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) (q : RawEstimate) :=
  (RatRep.ofNat (2^(depth K W s - s) * (p.1 + p.2))).leBool
    ((signed q).add (RatRep.ofNat K))

/-- Filter only by a comparison of rationals with the scaled cut. -/
def regionEstimate (K : ℕ) (W : RationalDMBC) (s : ℕ) (reply : ℕ × ℕ → RawEstimate) :=
  grid (fun p => accept K W s p (reply p)) s (gridSize W s)

private lemma computable_accept (K : ℕ) :
    Computable₂ fun t : (RationalDMBC × ℕ) × ℕ × ℕ => accept K t.1.1 t.1.2 t.2 := by
  have he : Computable fun t : (RationalDMBC × ℕ) × ℕ × ℕ => depth K t.1.1 t.1.2 - t.1.2 :=
    Primrec.nat_sub.to_comp.comp ((computable_depth K).comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.fst)
  have hr := RatRep.primrec₂_add.to_comp.comp RatRep.primrec_mk.to_comp
    (Computable.const (RatRep.ofNat K))
  have hs := Primrec.nat_mul.to_comp.comp
    (K2.TransferBridge.primrec_nat_pow.to_comp.comp (Computable.const 2) he)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))
  exact (RatRep.primrec₂_leBool.to_comp.comp
    ((RatRep.primrec_ofNat.to_comp.comp hs).comp Computable.fst) (hr.comp Computable.snd)).to₂

theorem computable_regionEstimate (K : ℕ)
    {reply : (RationalDMBC × ℕ) → ℕ × ℕ → RawEstimate} (hf : Computable₂ reply) :
    Computable₂ fun W s => regionEstimate K W s (reply (W,s)) :=
  (computable_grid Computable.id (test := fun x p => accept K x.1 x.2 p (reply x p))
    ((computable_accept K).comp Computable.id hf).to₂).to₂

private lemma mesh_loss (s : ℕ) : 12 * (1 / (2 : ℝ)^(s+5)) / log 2 ≤ 1 / (2 : ℝ)^s := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [pow_add]
  field_simp
  linarith [log_two_gt_d9]

private lemma gridQuery_cut (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) :
    let D := gridQuery K W s p
    (D.c1 : ℝ) + D.c2 = ((2^(depth K W s - s) * (p.1 + p.2) : ℕ) : ℝ) := by
  obtain ⟨V, hV⟩ := gridQuery_product K W s p
  simp only [hV, natDiamond, diamondOfDMBC, Rat.cast_natCast, Nat.mul_add, Nat.cast_add]

private lemma gridQuery_transfer (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) :
    let D := gridQuery K W s p
    (InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) →
      DiamondCapacity D = (D.c1 : ℝ) + D.c2) ∧
    ((D.c1 : ℝ) + D.c2 ≤ DiamondCapacity D + 2 * K → (p.1 : ℝ) / 2^s + p.2 / (2 : ℝ)^s ≤
      DiamondCapacity (dyadicDiamond W s p) + slack W (1 / (2 : ℝ)^(s+5))) := by
  have hs : s ≤ depth K W s := by unfold depth; omega
  dsimp only
  rw [gridQuery_cut, scaled_cut hs, gridQuery, (doubling_spec _ _).2]
  refine ⟨fun hin => by rw [(dyadic_saturation W s p).mpr hin], fun h => ?_⟩
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ depth K W s)).mp
  linarith only [h, depth_spec K W s]

private lemma accept_cut (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) (q : RawEstimate)
    (h : |estimateValue q - DiamondCapacity (gridQuery K W s p)| ≤ K) :
    let D := gridQuery K W s p
    (DiamondCapacity D = (D.c1 : ℝ) + D.c2 → accept K W s p q = true) ∧
    (accept K W s p q = true → (D.c1 : ℝ) + D.c2 ≤ DiamondCapacity D + 2 * K) := by
  dsimp only
  rw [accept, RatRep.leBool_eq_true_iff, RatRep.toReal_ofNat, RatRep.toReal_add,
    signed_value, RatRep.toReal_ofNat, ← gridQuery_cut]
  constructor <;> intro ha <;> linarith only [ha, (abs_le.mp h).1, (abs_le.mp h).2]

private lemma accept_spec (K : ℕ) (W : RationalDMBC) (s : ℕ) (p : ℕ × ℕ) (q : RawEstimate)
    (h : |estimateValue q - DiamondCapacity (gridQuery K W s p)| ≤ K) :
    (InCapacityRegion W ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s) → accept K W s p q = true) ∧
    (accept K W s p q = true → InCapacityRegion W
      (max 0 ((p.1 : ℝ) / 2^s - 12 * (1 / 2^(s+5)) / log 2),
       max 0 ((p.2 : ℝ) / 2^s - 12 * (1 / 2^(s+5)) / log 2))) := by
  obtain ⟨keep, close⟩ := accept_cut K W s p q h
  obtain ⟨yes, near⟩ := gridQuery_transfer K W s p
  refine ⟨keep ∘ yes, fun ha => ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
    near_broadcast (W := W) (c₁ := p.1 / (2 : ℚ)^s) (c₂ := p.2 / (2 : ℚ)^s)
      (by positivity) (by positivity) (show 0 < 1 / (2 : ℝ)^(s+5) by positivity) (by
        simpa only [dyadicDiamond, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
          using near (close ha))

/-- A feasible diagonal rate `i + 1` saturates the rounded query at
`i + 1/2`. Even approximate saturation certifies rate `i` on the original. -/
private lemma rounded_cut (K : ℕ) (W : RationalDMBC) (i : ℕ) :
    let U := rounded W (depth 1 W 1)
    let p := (2*i+1, 2*i+1)
    let D := gridQuery K U 1 p
    (InCapacityRegion W (((i+1 : ℕ) : ℝ), ((i+1 : ℕ) : ℝ)) →
      DiamondCapacity D = (D.c1 : ℝ) + D.c2) ∧
    ((D.c1 : ℝ) + D.c2 ≤ DiamondCapacity D + 2 * K → InCapacityRegion W ((i : ℝ), (i : ℝ))) := by
  intro U p D
  let α := 1 / (2 : ℝ)^(1+5)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1 := by norm_num [α]
  have hd : 12 * α / log 2 ≤ 1 / 2 := by simpa only [pow_one] using mesh_loss 1
  have hk : 2 ≤ (2 : ℝ) ^ depth 1 W 1 * slack W α := by
    simpa only [Nat.cast_one, mul_one] using depth_spec 1 W 1
  obtain ⟨keep, close⟩ := gridQuery_transfer K U 1 p
  constructor
  · intro hr
    have hc := (nat_saturation W (i+1,i+1)).mpr hr
    have hu := (rounded_near_broadcast W hα hα' hk (c₁ := (i+1 : ℕ)) (c₂ := (i+1 : ℕ))
      (by positivity) (by positivity)).1 (by
        rw [Rat.cast_natCast]
        exact hc.symm.le.trans (le_add_of_nonneg_right (slack_pos W hα).le))
    rw [Rat.cast_natCast] at hu
    have hl : (p.1 : ℝ) / 2^1 ≤ max 0 (((i+1 : ℕ) : ℝ) - 12 * α / log 2) := by
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [p]
      push_cast
      linarith only [hd]
    exact keep (inCapacityRegion_downward hu (by positivity) (by positivity) hl hl)
  · intro ht
    have hw := (rounded_near_broadcast W hα hα' hk (c₁ := p.1 / (2 : ℚ)^1)
      (c₂ := p.1 / (2 : ℚ)^1) (by positivity) (by positivity)).2 (by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
        exact close ht)
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hw
    have hl : (i : ℝ) ≤ max 0 ((p.1 : ℝ) / 2^1 - 12 * α / log 2) := by
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [p]
      push_cast
      linarith only [hd]
    exact inCapacityRegion_downward hw (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl hl

/-- The private wires balance the target at `p.1 + p.2 + 1` on both arms.
The query reserves half a bit on each arm for rounding the channel. -/
def balancedPoint (W : RationalDMBC) (p : ℕ × ℕ) : (RationalDMBC × ℕ) × ℕ × ℕ :=
  let V := privateWires W (p.2+1) (p.1+1)
  let b := 2 * (p.1 + p.2) + 1
  ((rounded V (depth 1 V 1), 1), (b,b))

private lemma computable_balancedPoint : Computable₂ balancedPoint := by
  have hy : Computable (fun t : RationalDMBC × ℕ × ℕ => t.2.1) :=
    Computable.fst.comp Computable.snd
  have hz : Computable (fun t : RationalDMBC × ℕ × ℕ => t.2.2) :=
    Computable.snd.comp Computable.snd
  have hb := Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp
    (Computable.const 2) (Primrec.nat_add.to_comp.comp hy hz))
  have hv := computable_privateWires.comp Computable.fst
    ((Primrec.succ.to_comp.comp hz).pair (Primrec.succ.to_comp.comp hy))
  have hu := computable_rounded.comp hv ((computable_depth 1).comp hv (Computable.const 1))
  exact ((hu.pair (Computable.const 1)).pair (hb.pair hb)).to₂

/-- A single query on a positive dyadic product with equal integer budgets. -/
def positiveQuery (K : ℕ) (W : RationalDMBC) (p : ℕ × ℕ) : PrimitiveDiamondNet :=
  let t := balancedPoint W p
  gridQuery K t.1.1 t.1.2 t.2

theorem computable_positiveQuery_raw (K : ℕ) :
    Computable₂ fun W p => (positiveQuery K W p).toRaw :=
  ((computable_gridQuery_raw K).comp (Computable.fst.comp computable_balancedPoint)
    (Computable.snd.comp computable_balancedPoint)).to₂

/-- The two directions are about the actual cut, independently of whether
the machine supplies numerical estimates or just rejects some queries. -/
theorem positiveQuery_spec (K : ℕ) (W : RationalDMBC) (p : ℕ × ℕ) :
    let D := positiveQuery K W p
    (∃ V c, PositiveDyadic V ∧ 0 < c ∧ D = natDiamond V (c,c)) ∧
    (InCapacityRegion W ((p.1 : ℝ), (p.2 : ℝ)) → DiamondCapacity D = (D.c1 : ℝ) + D.c2) ∧
    ((D.c1 : ℝ) + D.c2 ≤ DiamondCapacity D + 2 * K →
      InCapacityRegion W (max 0 ((p.1 : ℝ) - 1), max 0 ((p.2 : ℝ) - 1))) := by
  let V := privateWires W (p.2+1) (p.1+1)
  let b := 2 * (p.1 + p.2) + 1
  obtain ⟨Z, hz, heq⟩ := gridQuery_positiveDyadic K
    (rounded_positiveDyadic V (depth 1 V 1)) 1 (b,b)
  refine ⟨⟨Z, _, hz, by unfold b; positivity, heq⟩, ?_⟩
  have h₀ := privateWires_diagonal W p 0
  simp only [sub_zero, max_eq_right (Nat.cast_nonneg _)] at h₀
  have h₁ := privateWires_diagonal W p 1
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, max_eq_right (Nat.cast_nonneg _)] at h₁
  simp only [← h₀, ← h₁]
  exact rounded_cut K V (p.1+p.2)

/-- Forward decisions at the clipped rates on the original, larger pipes. -/
private lemma capacity_of_clipped (W : RationalDMBC) (p : ℕ × ℕ)
    (h : InCapacityRegion W (max 0 ((p.1 : ℝ) - 1), max 0 ((p.2 : ℝ) - 1))) :
    (p.1 : ℝ) + p.2 ≤ DiamondCapacity (natDiamond W p) + 2 := by
  let q := (p.1 - 1, p.2 - 1)
  have clip (i : ℕ) : ((i-1 : ℕ) : ℝ) = max 0 ((i : ℝ) - 1) := by
    cases i with
    | zero => norm_num
    | succ i => simp
  have hs := (nat_saturation W q).mpr (by simpa only [q, clip] using h)
  have hle : DiamondCapacity (natDiamond W q) ≤ DiamondCapacity (natDiamond W p) := by
    have hq := diamondCapacity_achievable (natDiamond W q)
    apply DiamondAchievable.le_capacity
    refine ⟨hq.1, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hq.2 ε hε
    refine ⟨N, fun n hn hn' => ?_⟩
    obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hM, he⟩ := hN n hn hn'
    refine ⟨M, A, B, ⟨C.enc, C.relay1, C.relay2, C.dec⟩, hm, ha, hb,
      hA.trans ?_, hB.trans ?_, hM, he⟩
    all_goals
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simp only [q, natDiamond, diamondOfDMBC, Rat.cast_natCast]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [hs] at hle
  simp only [q, clip] at hle
  linarith only [hle, le_max_right (0 : ℝ) ((p.1 : ℝ) - 1), le_max_right (0 : ℝ) ((p.2 : ℝ) - 1)]

/-- Pointwise correctness needs accuracy only for the finite list of
queries, not computability or correctness of a global oracle. -/
theorem regionEstimate_spec (K : ℕ) (W : RationalDMBC) (s : ℕ) (reply : ℕ × ℕ → RawEstimate)
    (h : ∀ p, Nat.pair p.1 p.2 < gridSize W s →
      |estimateValue (reply p) - DiamondCapacity (gridQuery K W s p)| ≤ K) :
    ApproximatesCapacityRegion W (regionEstimate K W s reply) (1 / (2 : ℝ)^s) :=
  grid_spec W s _ (by positivity) le_rfl (mesh_loss s) fun p hp =>
    accept_spec K W s p (reply p) (h p hp)

private lemma sum_le_of_cover {W : RationalDMBC} {L : List (RatRep × RatRep)} {ε : ℝ}
    (h : ∀ R, InCapacityRegion W R → ∃ q ∈ L,
      |R.1 - q.1.toReal| ≤ ε ∧ |R.2 - q.2.toReal| ≤ ε) :
    SumCapacity W ≤ (RatRep.maxPairSum L).toReal + 2 * ε := by
  apply csSup_le (sumCapacity_nonempty W)
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨q, hq, h₁, h₂⟩ := h R hR
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2, RatRep.le_toReal_maxPairSum hq]

/-- The largest surviving sum differs from the supremum by at most two
mesh widths. This does not require an optimizer for the broadcast sum. -/
theorem sumEstimate_spec {W : RationalDMBC} {L : List (RatRep × RatRep)} {ε : ℝ}
    (h : ApproximatesCapacityRegion W L ε) :
    |(RatRep.maxPairSum L).toReal - SumCapacity W| ≤ 2 * ε := by
  obtain ⟨p, hp, _⟩ := h.1 _ (zero_mem_capacityRegion W)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [sum_le_of_cover h.1]
  · obtain ⟨q, hq, he⟩ := RatRep.exists_eq_toReal_maxPairSum (List.ne_nil_of_mem hp)
    obtain ⟨R, hR, h₁, h₂⟩ := h.2 q hq
    linarith only [he, (abs_le.mp h₁).1, (abs_le.mp h₂).1, le_sumCapacity hR]

/-- Section 6, allowing divergence outside the integer-budget product family.
Only the composite with the query compiler needs to be total. -/
theorem broadcast_approx_of_product_estimate {ε : ℝ} {f : RawDiamond →. RawEstimate}
    (hf : Partrec f) (h : ∀ W p, ∃ q ∈ f (natDiamond W p).toRaw,
      |estimateValue q - DiamondCapacity (natDiamond W p)| ≤ ε) :
    ∃ g : RationalDMBC → ℕ → List (RatRep × RatRep), Computable₂ g ∧
      ∀ W s, ApproximatesCapacityRegion W (g W s) (1 / (2 : ℝ)^s) ∧
        |(RatRep.maxPairSum (g W s)).toReal - SumCapacity W| ≤ 2 / (2 : ℝ)^s := by
  let K := ⌈ε⌉₊
  have halts (x : RationalDMBC × ℕ) (p : ℕ × ℕ) :
      ∃ q ∈ f (gridQuery K x.1 x.2 p).toRaw,
        |estimateValue q - DiamondCapacity (gridQuery K x.1 x.2 p)| ≤ K := by
    obtain ⟨V, hv⟩ := gridQuery_product K x.1 x.2 p
    rw [hv]
    obtain ⟨q, hq, he⟩ := h V (2^(depth K x.1 x.2 - x.2) * p.1,
      2^(depth K x.1 x.2 - x.2) * p.2)
    exact ⟨q, hq, he.trans (Nat.le_ceil ε)⟩
  choose reply hr he using halts
  have hreply : Computable₂ reply :=
    (hf.comp (computable_gridQuery_raw K)).of_eq_tot (fun t => hr t.1 t.2)
  refine ⟨_, computable_regionEstimate K hreply, fun W s => ?_⟩
  have hg := regionEstimate_spec K W s (reply (W,s)) (fun p _ => he (W,s) p)
  exact ⟨hg, by simpa only [← mul_div_assoc, mul_one] using sumEstimate_spec hg⟩

/-- An ordinary diamond oracle would in fact only be queried at precision
zero on grouped instances. No lower-certificate enumerator is required. -/
theorem broadcast_sum_of_diamondOracle {f : RawDiamond → ℕ → ℕ} (hf : DiamondOracle f) :
    ∃ g : RationalDMBC → ℕ → RatRep, Computable₂ g ∧
      ∀ W m, |(g W m).toReal - SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  have hq : Computable (fun r => (false, f r 0, 0)) :=
    (Computable.const false).pair
      ((hf.1.comp Computable.id (Computable.const 0)).pair (Computable.const 0))
  obtain ⟨g, hg, h⟩ := broadcast_approx_of_product_estimate (ε := 1) hq.partrec (by
    intro W p
    refine ⟨_, Part.mem_some _, ?_⟩
    simpa [estimateValue] using hf.2 (natDiamond W p) 0)
  refine ⟨fun W m => RatRep.maxPairSum (g W (m+1)),
    (RatRep.primrec_maxPairSum.to_comp.comp
      (hg.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))).to₂, fun W m => ?_⟩
  apply (h W (m+1)).2.trans
  have hm : (m : ℝ) + 1 ≤ 2^m := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m)))
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- For the unit mesh, accuracy just on iterated squares of integer
diamonds already contradicts broadcast-region uncomputability. -/
theorem no_amplified_estimate {ε : ℝ} (f : RawDiamond → RawEstimate) (hf : Computable f)
    (h : ∀ W p k, |estimateValue (f (doubleRaw^[k] (natDiamond W p).toRaw)) -
      (2 : ℝ)^k * DiamondCapacity (natDiamond W p)| ≤ ε) : False := by
  let K := ⌈ε⌉₊
  have hg := computable_regionEstimate K (hf.comp (computable_gridQuery_raw K)).to₂
  refine K2.K2_capacity_region_uncomputable 1 zero_lt_one
    ⟨_, hg.comp Computable.id (Computable.const 0), fun W => ?_⟩
  have he := regionEstimate_spec K W 0 (fun p => f (gridQuery K W 0 p).toRaw) (by
    intro p _
    rw [gridQuery, dyadicDiamond_zero, ← (doubling_spec _ _).1, (doubling_spec _ _).2]
    exact (h W p _).trans (Nat.le_ceil ε))
  simpa using he

/-! ## Section 6: one-sided rejection and the two searches -/

open Filter

open Nat.Partrec.Code Encodable in
private lemma bounded_stages {α : Type} [Primcodable α] {P : α → Prop} (h : REPred P) :
    ∃ hit : α → ℕ → Bool, Computable₂ hit ∧ (∀ a n, hit a n = true → P a) ∧
      ∀ a, P a → ∀ᶠ n in atTop, hit a n = true := by
  obtain ⟨c, hc⟩ := exists_code.mp h
  have hdom (a : α) : (c.eval (encode a)).Dom ↔ P a := by
    rw [hc]
    simp only [encodek, Part.coe_some, Part.bind_some]
    exact ⟨fun ⟨ha, _⟩ => ha, fun ha => ⟨ha, trivial⟩⟩
  refine ⟨fun a n => (evaln n c (encode a)).isSome, ?_, ?_, ?_⟩
  · exact (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).to_comp.to₂
  · intro a n he
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    exact (hdom a).mp (Part.dom_iff_mem.mpr ⟨v, evaln_sound hv⟩)
  · intro a ha
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hdom a).mpr ha)
    obtain ⟨n, hn⟩ := evaln_complete.mp hv
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Option.isSome_iff_exists.mpr ⟨v, evaln_mono hm hn⟩

open Encodable in
private lemma re_image {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α]
    {P : α → Prop} (hp : REPred P) {f : α → β} (hf : Computable f) :
    REPred fun b => ∃ a, f a = b ∧ P a := by
  obtain ⟨hit, hh, sound, complete⟩ := bounded_stages hp
  let test (b : β) (u : α × ℕ) := decide (encode (f u.1) = encode b) && hit u.1 u.2
  have ht : Computable₂ test := by
    have ha : Computable (fun x : β × α × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have he := Primrec.eq.decide.to_comp.comp (Computable.encode.comp (hf.comp ha))
      (Computable.encode.comp Computable.fst)
    exact (Primrec.and.to_comp.comp he (hh.comp ha (Computable.snd.comp Computable.snd))).to₂
  refine (MIPRE.REPred.of_computable_exists (test := test) ht).of_eq fun b => ?_
  constructor
  · rintro ⟨⟨a,t⟩, h⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, encode_injective h.1, sound a t h.2⟩
  · rintro ⟨a, rfl, h⟩
    obtain ⟨t, ht⟩ := (complete a h).exists
    exact ⟨(a,t), by simp [test, ht]⟩

private noncomputable def gridRate (s : ℕ) (p : ℕ × ℕ) : ℝ × ℝ :=
  ((p.1 : ℝ) / 2^s, (p.2 : ℝ) / 2^s)

/-- A machine may reject only below the cut, and must reject if the deficit
exceeds `ε`. Its behavior off integer-budget product diamonds is unrestricted. -/
def CutSearch (ε : ℝ) (reject : PrimitiveDiamondNet → Prop) : Prop :=
  REPred reject ∧ ∀ W p,
    (reject (natDiamond W p) → DiamondCapacity (natDiamond W p) < (p.1 : ℝ) + p.2) ∧
    (DiamondCapacity (natDiamond W p) + ε < (p.1 : ℝ) + p.2 → reject (natDiamond W p))

/-- Try all grouping depths after clearing denominators. Any strict deficit
eventually exceeds the fixed tolerance, which need not be computable. -/
private theorem grid_rejections {ε : ℝ} {reject : PrimitiveDiamondNet → Prop}
    (h : CutSearch ε reject) :
    REPred fun x : (RationalDMBC × ℕ) × ℕ × ℕ =>
      ¬ InCapacityRegion x.1.1 (gridRate x.1.2 x.2) := by
  obtain ⟨hit, hh, sound, complete⟩ := bounded_stages h.1
  let test (x : (RationalDMBC × ℕ) × ℕ × ℕ) (kt : ℕ × ℕ) :=
    hit (double^[x.1.2 + kt.1] (dyadicDiamond x.1.1 x.1.2 x.2)) kt.2
  have ht : Computable₂ test :=
    (hh.comp (computable_doubling.comp (computable_dyadic.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)).to₂
  refine (MIPRE.REPred.of_computable_exists (test := test) ht).of_eq ?_
  rintro ⟨⟨W, s⟩, p⟩
  let D := dyadicDiamond W s p
  let cut := (p.1 : ℝ) / 2^s + (p.2 : ℝ) / 2^s
  have hs (k : ℕ) :
      (reject (double^[s+k] D) → (2 : ℝ)^(s+k) * DiamondCapacity D < 2^(s+k) * cut) ∧
      ((2 : ℝ)^(s+k) * DiamondCapacity D + ε < 2^(s+k) * cut → reject (double^[s+k] D)) := by
    have hle := Nat.le_add_right s k
    rw [← (doubling_spec D (s+k)).2, ← scaled_cut hle p, Nat.mul_add, Nat.cast_add]
    unfold D
    rw [grouped_product W hle p]
    exact h.2 _ _
  change (∃ kt, test ((W,s),p) kt = true) ↔ ¬ InCapacityRegion W _
  rw [gridRate, ← dyadic_saturation]
  constructor
  · rintro ⟨⟨k, t⟩, ht⟩ he
    exact ((hs k).1 (sound _ t ht)).ne (congrArg ((2 : ℝ)^(s+k) * ·) he)
  · intro hne
    have hd : DiamondCapacity D < cut := lt_of_le_of_ne (by
      simpa only [D, cut, dyadicDiamond, diamondOfDMBC, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_ofNat] using diamond_capacity_le_sum D) hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / (cut - DiamondCapacity D))
      (by norm_num : (1 : ℝ) < 2)
    have he := (div_lt_iff₀ (sub_pos.mpr hd)).mp
      (hk.trans_le (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left k s)))
    obtain ⟨t, ht⟩ := (complete _ ((hs k).2 (by linarith only [he]))).exists
    exact ⟨(k,t), ht⟩

/-- Every stage gives an upper bound after adding two mesh widths. At some
stage all surviving points are feasible, even though that stage is not known. -/
private theorem survivor_bounds {ε : ℝ} {reject : PrimitiveDiamondNet → Prop}
    (h : CutSearch ε reject) :
    ∃ best : (RationalDMBC × ℕ) → ℕ → RatRep, Computable₂ best ∧ ∀ x,
      (∀ t, SumCapacity x.1 ≤ (best x t).toReal + 2 * (1 / (2 : ℝ)^x.2)) ∧
      ∃ t, (best x t).toReal ≤ SumCapacity x.1 := by
  obtain ⟨hit, hh, sound, complete⟩ := bounded_stages (grid_rejections h)
  let keep (q : (RationalDMBC × ℕ) × ℕ) (p : ℕ × ℕ) := !(hit (q.1,p) q.2)
  let L (q : (RationalDMBC × ℕ) × ℕ) := grid (keep q) q.1.2 (gridSize q.1.1 q.1.2)
  have hk : Computable₂ keep := (Primrec.not.to_comp.comp (hh.comp
    ((Computable.fst.comp Computable.fst).pair Computable.snd)
    (Computable.snd.comp Computable.fst))).to₂
  have hl : Computable L := computable_grid Computable.fst hk
  refine ⟨fun x t => RatRep.maxPairSum (L (x,t)),
    (RatRep.primrec_maxPairSum.to_comp.comp hl).to₂, ?_⟩
  rintro ⟨W, s⟩
  have cover (t : ℕ) := grid_cover W s (keep ((W,s),t)) le_rfl (by
    intro p _ he
    unfold keep
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact fun ht => sound ((W,s),p) t ht he)
  refine ⟨fun t => sum_le_of_cover (cover t), ?_⟩
  have hall : ∀ᶠ t in atTop, ∀ i : Fin (gridSize W s),
      keep ((W,s),t) (Nat.unpair i.val) = true →
        InCapacityRegion W (gridRate s (Nat.unpair i.val)) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : InCapacityRegion W (gridRate s (Nat.unpair i.val))
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [complete ((W,s),Nat.unpair i.val) hi] with t ht
    simp [keep, ht]
  obtain ⟨t, ht⟩ := hall.exists
  obtain ⟨p, hp, _⟩ := cover t _ (zero_mem_capacityRegion W)
  obtain ⟨q, hq, he⟩ := RatRep.exists_eq_toReal_maxPairSum (List.ne_nil_of_mem hp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hi, hkeep⟩ := List.mem_filter.mp hi
  refine ⟨t, he.trans_le ?_⟩
  simpa only [point, coord_value, gridRate] using
    le_sumCapacity (ht ⟨i, List.mem_range.mp hi⟩ hkeep)

/-- Section 6 without an equality oracle or even a two-sided estimate.
Search over pairs (rejection stage, lower certificate), stopping when the
largest surviving grid sum is less than one mesh width above the certificate. -/
theorem broadcast_sum_of_cut_search {ε : ℝ} {reject : PrimitiveDiamondNet → Prop}
    (h : CutSearch ε reject) :
    ∃ g : RationalDMBC → ℕ → RatRep, Computable₂ g ∧ ∀ W s,
      (g W s).toReal ≤ SumCapacity W ∧ SumCapacity W < (g W s).toReal + 3 / (2 : ℝ)^s := by
  obtain ⟨best, hb, bounds⟩ := survivor_bounds h
  let stop (x : RationalDMBC × ℕ) (n : ℕ) :=
    !(((certSumLower x.1 (Nat.unpair n).2).add (coord x.2 1)).leBool (best x (Nat.unpair n).1))
  have hc : Computable₂ stop := by
    have hu : Computable fun t : (RationalDMBC × ℕ) × ℕ => Nat.unpair t.2 :=
      Primrec.unpair.to_comp.comp Computable.snd
    have hl := computable₂_certSumLower.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp hu)
    have hm : Computable fun t : (RationalDMBC × ℕ) × ℕ => coord t.1.2 1 :=
      primrec_coord.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 1)
    exact (Primrec.not.to_comp.comp (RatRep.primrec₂_leBool.to_comp.comp
      (RatRep.primrec₂_add.to_comp.comp hl hm) (hb.comp Computable.fst (Computable.fst.comp hu)))).to₂
  have hstop (x n) : stop x n = true ↔ (best x (Nat.unpair n).1).toReal <
      (certSumLower x.1 (Nat.unpair n).2).toReal + 1 / (2 : ℝ)^x.2 := by
    unfold stop
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, RatRep.leBool_eq_true_iff,
      not_le, RatRep.toReal_add, coord_value, Nat.cast_one]
  have hex (x) : ∃ n, stop x n = true := by
    obtain ⟨t, ht⟩ := (bounds x).2
    obtain ⟨i, hi⟩ := exists_lt_certSumLower x.1
      (sub_lt_self _ (show 0 < 1 / (2 : ℝ)^x.2 by positivity))
    refine ⟨Nat.pair t i, (hstop _ _).mpr ?_⟩
    rw [Nat.unpair_pair]
    exact ht.trans_lt (sub_lt_iff_lt_add.mp hi)
  have hf := Computable.find (P := fun x n => stop x n = true)
    (ComputablePred.computable_iff.mpr ⟨_, hc, rfl⟩) hex
  have hi := Computable.snd.comp (Primrec.unpair.to_comp.comp hf)
  refine ⟨_, (computable₂_certSumLower.comp Computable.fst hi).to₂, fun W s =>
    ⟨certSumLower_le_sumCapacity _ _, ?_⟩⟩
  have ht := (hstop (W,s) _).mp (Nat.find_spec (hex (W,s)))
  have hu := (bounds (W,s)).1 (Nat.unpair (Nat.find (hex (W,s)))).1
  simp only [div_eq_mul_inv, one_mul] at ht hu ⊢
  linarith only [hu, ht]

end Diamond

open Diamond

/-- No semidecider can flag every deficit exceeding a fixed tolerance while
never flagging a saturated cut, even just on integer-budget product diamonds. -/
theorem diamond_no_cut_search_on_products (ε : ℝ) : ¬ ∃ reject, CutSearch ε reject := by
  rintro ⟨reject, hr⟩
  obtain ⟨g, hg, h⟩ := broadcast_sum_of_cut_search hr
  refine K2.K2_sum_capacity_uncomputable 3 (by norm_num)
    ⟨_, hg.comp Computable.id (Computable.const 0), fun W => ?_⟩
  obtain ⟨hl, hu⟩ := h W 0
  norm_num at hu
  rw [id, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem diamond_strict_cut_not_re :
    ¬ REPred fun D : PrimitiveDiamondNet => DiamondCapacity D < (D.c1 : ℝ) + D.c2 := by
  intro hr
  refine diamond_no_cut_search_on_products 0 ⟨_, hr, fun W p => ?_⟩
  simp [natDiamond, diamondOfDMBC]

theorem diamond_not_cutFeasible_not_re : ¬ REPred (fun D => ¬ DiamondCutFeasible D) := by
  intro hr
  refine diamond_strict_cut_not_re (hr.of_eq fun D => ?_)
  rw [DiamondCutFeasible, ← diamond_saturated_iff_achievable]
  exact ⟨lt_of_le_of_ne (diamond_capacity_le_sum D), ne_of_lt⟩

/-- The oracle's strict upper-endpoint comparisons alone would suffice. -/
theorem diamond_numerical_uncomputable_by_cut_search : DiamondNumericalUncomputable :=
  fun ⟨_, hf⟩ => diamond_not_cutFeasible_not_re hf.re_not_cutFeasible

theorem diamond_saturation_undecidable_by_grid : DiamondSaturationUndecidable := by
  rintro ⟨d, hd, h⟩
  let test (W : RationalDMBC) (p : ℕ × ℕ) := d (natDiamond W p).toRaw
  have ht : Computable₂ test := (hd.comp primrec_natDiamond_raw.to_comp).to₂
  have he (W p) : test W p = true ↔ DiamondCapacity (natDiamond W p) = (p.1 : ℝ) + p.2 := by
    simpa only [test, natDiamond, diamondOfDMBC, Rat.cast_natCast] using h (natDiamond W p)
  refine no_cut_filter test ht (fun W p => (he W p).mpr) ?_
  intro W p hp
  rw [(he W p).mp hp]
  exact le_add_of_nonneg_right (slack_pos W zero_lt_one).le

/-- There is no uniform dyadic approximation algorithm for the capacity
of a rational primitive diamond with two separate relays and a single message. -/
theorem diamond_numerical_uncomputable_by_grid : DiamondNumericalUncomputable := by
  rintro ⟨f, hf, h⟩
  exact no_grid_approximation ⟨fun W p => f (natDiamond W p).toRaw (precision W),
    (hf.comp primrec_natDiamond_raw.to_comp (computable_precision.comp Computable.fst)).to₂,
    fun W p => h (natDiamond W p) (precision W)⟩

theorem no_diamond_approximation_scheme_by_grid : NoDiamondApproximationScheme :=
  diamond_numerical_uncomputable_by_grid

/-- Even on positive dyadic products with equal positive integer links, no
semidecider can flag every shortfall above `ε` and never flag a saturated
diamond. It may do anything at smaller positive shortfalls or off-promise. -/
theorem diamond_no_cut_search_on_positive_dyadic (ε : ℝ) :
    ¬ ∃ reject : RawDiamond → Prop, REPred reject ∧ ∀ W, PositiveDyadic W → ∀ c, 0 < c →
      let D := natDiamond W (c,c)
      (reject D.toRaw → DiamondCapacity D < (c : ℝ) + c) ∧
      (DiamondCapacity D + ε < (c : ℝ) + c → reject D.toRaw) := by
  rintro ⟨reject, hr, hs⟩
  let K := ⌈ε⌉₊
  have transfer (W : RationalDMBC) (p : ℕ × ℕ) :
      (reject (positiveQuery K W p).toRaw → DiamondCapacity (natDiamond W p) < (p.1 : ℝ) + p.2) ∧
      (DiamondCapacity (natDiamond W p) + 2 < (p.1 : ℝ) + p.2 →
        reject (positiveQuery K W p).toRaw) := by
    obtain ⟨⟨V, c, hv, hc, he⟩, keep, close⟩ := positiveQuery_spec K W p
    have hcut : ((positiveQuery K W p).c1 : ℝ) + (positiveQuery K W p).c2 = (c : ℝ) + c := by
      simp only [he, natDiamond, diamondOfDMBC, Rat.cast_natCast]
    rw [hcut, he] at keep close
    rw [he]
    obtain ⟨sound, complete⟩ := hs V hv c hc
    have hu : DiamondCapacity (natDiamond W p) ≤ (p.1 : ℝ) + p.2 := by
      simpa only [natDiamond, diamondOfDMBC, Rat.cast_natCast] using
        diamond_capacity_le_sum (natDiamond W p)
    refine ⟨fun h => lt_of_le_of_ne hu fun e => (sound h).ne (keep ((nat_saturation W p).mp e)),
      fun h => complete ?_⟩
    apply lt_of_not_ge
    intro hnear
    have hk : ε ≤ (K : ℝ) := Nat.le_ceil _
    exact h.not_ge (capacity_of_clipped W p (close (by
      linarith only [hnear, hk, Nat.cast_nonneg (α := ℝ) K])))
  -- Enumerate presentations of the input product, not an inverse to its compiler.
  have hq : REPred fun x : RationalDMBC × ℕ × ℕ => reject (positiveQuery K x.1 x.2).toRaw :=
    Partrec.comp hr (computable_positiveQuery_raw K)
  have hf : Computable fun x : RationalDMBC × ℕ × ℕ => natDiamond x.1 x.2 :=
    (PrimitiveDiamondNet.computable_iff _).mpr primrec_natDiamond_raw.to_comp
  let _ : Inhabited RationalDMBC := ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ => 1,
    fun _ _ => 1, fun _ _ => zero_le_one, fun _ _ => zero_le_one, fun _ => by simp, fun _ => by simp⟩⟩
  refine diamond_no_cut_search_on_products 2 ⟨_, re_image hq hf, fun W p => ?_⟩
  constructor
  · rintro ⟨⟨V,q⟩, he, h⟩
    change natDiamond V q = natDiamond W p at he
    have hcut : (q.1 : ℝ) + q.2 = (p.1 : ℝ) + p.2 := by
      simpa only [natDiamond, diamondOfDMBC, Rat.cast_natCast] using
        congrArg (fun D => (D.c1 : ℝ) + D.c2) he
    rw [← he, ← hcut]
    exact (transfer V q).1 h
  · exact fun h => ⟨(W,p), rfl, (transfer W p).2 h⟩

theorem diamond_saturation_undecidable_on_positive_dyadic :
    ¬ ∃ d : RawDiamond →. Bool, Partrec d ∧ ∀ W, PositiveDyadic W → ∀ c, 0 < c →
      ∃ b ∈ d (natDiamond W (c,c)).toRaw,
        b = true ↔ DiamondCapacity (natDiamond W (c,c)) = (c : ℝ) + c := by
  rintro ⟨d, hd, h⟩
  have hp : Partrec₂ fun (_ : RawDiamond) (b : Bool) =>
      bif b then (Part.none : Part Unit) else Part.some () :=
    (Partrec.cond Computable.snd Partrec.none (Computable.const ()).partrec).to₂
  have hr : REPred fun r => false ∈ d r := by
    refine (hd.bind hp).dom_re.of_eq fun r => ?_
    simp only [Part.dom_iff_mem, Part.mem_bind_iff]
    constructor
    · rintro ⟨u,b,hb,hu⟩
      cases b
      · exact hb
      · simp at hu
    · exact fun hb => ⟨(),false,hb,Part.mem_some _⟩
  refine diamond_no_cut_search_on_positive_dyadic 0 ⟨_, hr, fun W hw c hc => ?_⟩
  obtain ⟨b, hb, hs⟩ := h W hw c hc
  have hu : DiamondCapacity (natDiamond W (c,c)) ≤ (c : ℝ) + c := by
    simpa only [natDiamond, diamondOfDMBC, Rat.cast_natCast] using
      diamond_capacity_le_sum (natDiamond W (c,c))
  dsimp only
  rw [add_zero]
  refine ⟨fun hfalse => lt_of_le_of_ne hu fun he =>
    Bool.false_ne_true ((Part.mem_unique hfalse hb).trans (hs.mpr he)), fun hlt => ?_⟩
  rwa [← Bool.eq_false_iff.mpr (mt hs.mp hlt.ne)]

/-- Even for strictly positive dyadic product channels and equal positive
integer budgets, no machine can guarantee a fixed error. Halting is only
required on the promise. -/
theorem diamond_fixed_error_uncomputable_on_positive_dyadic (ε : ℝ) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧ ∀ W, PositiveDyadic W → ∀ c, 0 < c →
      ∃ q ∈ f (natDiamond W (c,c)).toRaw,
        |estimateValue q - DiamondCapacity (natDiamond W (c,c))| ≤ ε := by
  rintro ⟨f, hf, h⟩
  let K := ⌈ε⌉₊
  have halts (W p) : ∃ q ∈ f (positiveQuery K W p).toRaw,
      |estimateValue q - DiamondCapacity (positiveQuery K W p)| ≤ K := by
    obtain ⟨Z, c, hz, hc, heq⟩ := (positiveQuery_spec K W p).1
    rw [heq]
    obtain ⟨q, hq, he⟩ := h Z hz c hc
    exact ⟨q, hq, he.trans (Nat.le_ceil ε)⟩
  choose reply hr he using halts
  have hc : Computable₂ reply :=
    (hf.comp (computable_positiveQuery_raw K)).of_eq_tot fun t => hr t.1 t.2
  let test W p :=
    let t := balancedPoint W p
    accept K t.1.1 t.1.2 t.2 (reply W p)
  have ht : Computable₂ test := ((computable_accept K).comp computable_balancedPoint hc).to₂
  have hl : 0 < log 2 := log_pos (by norm_num)
  have loss : 12 * (log 2 / 12) / log 2 = 1 := by field_simp
  apply K2.K2_capacity_region_uncomputable 1 zero_lt_one
  refine ⟨_, computable_grid (Computable.id.pair (Computable.const 0)) ht, fun W =>
    grid_spec W 0 (test W) (by positivity) (by simp) loss.le ?_⟩
  intro p _
  simp only [pow_zero, div_one, loss]
  let t := balancedPoint W p
  obtain ⟨keep, close⟩ := accept_cut K t.1.1 t.1.2 t.2 (reply W p) (he W p)
  obtain ⟨_, yes, near⟩ := positiveQuery_spec K W p
  exact ⟨keep ∘ yes, near ∘ close⟩

/-- For dyadic output, only precision zero is needed on the grouped
instances. No totalization on inputs outside the promise is necessary. -/
theorem diamond_numerical_uncomputable_on_positive_dyadic :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧ ∀ W, PositiveDyadic W → ∀ c, 0 < c → ∀ m : ℕ,
      ∃ a ∈ f (natDiamond W (c,c)).toRaw m,
        |(a : ℝ) / 2^m - DiamondCapacity (natDiamond W (c,c))| ≤ 1 / (2 : ℝ)^m := by
  rintro ⟨f, hf, h⟩
  have hp : Computable₂ (fun (_ : RawDiamond) (a : ℕ) => (false, a, 0)) :=
    ((Computable.const false).pair (Computable.snd.pair (Computable.const 0))).to₂
  have hg := Partrec.map (hf.comp Computable.id (Computable.const 0)) hp
  refine diamond_fixed_error_uncomputable_on_positive_dyadic 1 ⟨_, hg, fun W hw c hc => ?_⟩
  obtain ⟨a, ha, he⟩ := h W hw c hc 0
  exact ⟨(false, a, 0), Part.mem_map (fun x => (false, x, 0)) ha, by simpa [estimateValue] using he⟩

theorem diamond_fixed_error_uncomputable_on_equal_links (ε : ℝ) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧ ∀ W c, 0 < c →
      ∃ q ∈ f (natDiamond W (c,c)).toRaw,
        |estimateValue q - DiamondCapacity (natDiamond W (c,c))| ≤ ε := by
  rintro ⟨f, hf, h⟩
  exact diamond_fixed_error_uncomputable_on_positive_dyadic ε ⟨f, hf, fun W _ => h W⟩

theorem diamond_numerical_uncomputable_on_equal_links :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧ ∀ W c, 0 < c → ∀ m : ℕ,
      ∃ a ∈ f (natDiamond W (c,c)).toRaw m,
        |(a : ℝ) / 2^m - DiamondCapacity (natDiamond W (c,c))| ≤ 1 / (2 : ℝ)^m := by
  rintro ⟨f, hf, h⟩
  exact diamond_numerical_uncomputable_on_positive_dyadic ⟨f, hf, fun W _ => h W⟩

/-- No partial algorithm can halt and attain a fixed finite error on every
product first hop with nonnegative integer link budgets. -/
theorem diamond_fixed_error_uncomputable_on_products (ε : ℝ) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧ ∀ W p, ∃ q ∈ f (natDiamond W p).toRaw,
      |estimateValue q - DiamondCapacity (natDiamond W p)| ≤ ε := by
  rintro ⟨f, hf, h⟩
  exact diamond_fixed_error_uncomputable_on_equal_links ε ⟨f, hf, fun W c _ => h W (c,c)⟩

/-- No single algorithm achieves even a fixed positive finite additive
accuracy as the alphabet sizes grow. -/
theorem diamond_fixed_error_uncomputable : DiamondCapacityUncomputable := by
  intro ε _ ⟨f, hf, h⟩
  exact diamond_fixed_error_uncomputable_on_products ε
    ⟨_, hf.partrec, fun W p => ⟨_, Part.mem_some _, h (natDiamond W p)⟩⟩

end NetworkCoding

#print axioms NetworkCoding.Diamond.no_grid_approximation
#print axioms NetworkCoding.Diamond.gridQuery_product
#print axioms NetworkCoding.Diamond.gridQuery_positiveDyadic
#print axioms NetworkCoding.Diamond.computable_positiveQuery_raw
#print axioms NetworkCoding.Diamond.positiveQuery_spec
#print axioms NetworkCoding.Diamond.regionEstimate_spec
#print axioms NetworkCoding.Diamond.broadcast_approx_of_product_estimate
#print axioms NetworkCoding.Diamond.broadcast_sum_of_diamondOracle
#print axioms NetworkCoding.Diamond.broadcast_sum_of_cut_search
#print axioms NetworkCoding.diamond_no_cut_search_on_products
#print axioms NetworkCoding.diamond_strict_cut_not_re
#print axioms NetworkCoding.diamond_not_cutFeasible_not_re
#print axioms NetworkCoding.diamond_numerical_uncomputable_by_cut_search
#print axioms NetworkCoding.diamond_saturation_undecidable_by_grid
#print axioms NetworkCoding.diamond_numerical_uncomputable_by_grid
#print axioms NetworkCoding.no_diamond_approximation_scheme_by_grid
#print axioms NetworkCoding.diamond_no_cut_search_on_positive_dyadic
#print axioms NetworkCoding.diamond_saturation_undecidable_on_positive_dyadic
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_positive_dyadic
#print axioms NetworkCoding.diamond_numerical_uncomputable_on_positive_dyadic
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_equal_links
#print axioms NetworkCoding.diamond_numerical_uncomputable_on_equal_links
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_products
#print axioms NetworkCoding.diamond_fixed_error_uncomputable
