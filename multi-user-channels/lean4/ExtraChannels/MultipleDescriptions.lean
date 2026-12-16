module

public import IndexCoding.MainTheorem

/-!
# Pure arc multiple descriptions

One source letter is a vector of independent fair bits. A single encoder sees
the whole block. Each directed arc carries a separately charged description;
the singleton and vertex decoders have no external side information.

For the converse, select one arc word per singleton decoder output,
retaining at least the reciprocal-fiber weighted mass of the successful
inputs. Each common-word class is then a storage set. Normalizing the
fiber sizes gives a finite bound with no overhead at zero error.

Vanishing expected bit distortion is weaker than vanishing block error.
The encoder can also describe a sparse mask of all incorrect bits, paying
for the mask separately on every description that carries it.

On circuit graphs the threshold also holds before removing loops and
coloops: the coordinates deleted by restriction are constant on each
storage set. The checked reduction maps every raw rank table to a
promised query, using the two-arc exchange for malformed inputs.
A single primitive-recursive test characterizes equality on raw queries
by a witness at each precision, even without the lower-bound promise.
-/

@[expose] public section

namespace ExtraChannels

open IndexCoding Finset

variable {v t b m : ℕ} {G : IndexInstance v}

abbrev MDArc (G : IndexInstance v) := (i : Fin v) × ↥(G.side i)

def mdArcCount (G : IndexInstance v) : ℕ := Fintype.card (MDArc G)

/-- `b` common bits and `l e` bits on each arc. Even arcs with the same
target may use different functions of the entire source. -/
structure PureMultipleDescriptions (G : IndexInstance v) (t b : ℕ) (l : MDArc G → ℕ) where
  enc : Tuples v t → Bits b × ((e : MDArc G) → Bits (l e))
  single : (e : MDArc G) → Bits (l e) → Bits t
  joint : (i : Fin v) → Bits b → ((j : ↥(G.side i)) → Bits (l ⟨i, j⟩)) → Bits t

namespace PureMultipleDescriptions

variable {l : MDArc G → ℕ} (C : PureMultipleDescriptions G t b l)

def Success (x : Tuples v t) : Prop :=
  (∀ e, C.single e ((C.enc x).2 e) = x e.2.val) ∧
    ∀ i, C.joint i (C.enc x).1 (fun j => (C.enc x).2 ⟨i, j⟩) = x i

instance (x : Tuples v t) : Decidable (C.Success x) := by
  unfold Success
  infer_instance

def successSet : Finset (Tuples v t) := univ.filter C.Success

@[simp] theorem mem_successSet {x : Tuples v t} : x ∈ C.successSet ↔ C.Success x := by
  simp [successSet]

/-- Probability of any failed reconstruction under the uniform product law. -/
noncomputable def avgError : ℝ :=
  1 - (C.successSet.card : ℝ) / 2 ^ (t * v)

theorem avgError_eq_zero (h : ∀ x, C.Success x) : C.avgError = 0 := by
  have hs : C.successSet = univ := by ext x; simp [h x]
  rw [avgError, hs, card_univ, card_tuples, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity), sub_self]

theorem avgError_eq_zero_iff : C.avgError = 0 ↔ ∀ x, C.Success x := by
  refine ⟨fun h => ?_, C.avgError_eq_zero⟩
  have hc : C.successSet.card = Fintype.card (Tuples v t) := by
    rw [card_tuples]
    have hr := (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ (t * v) ≠ 0)).mp
      (sub_eq_zero.mp h).symm
    exact_mod_cast hr
  intro x
  exact C.mem_successSet.mp (by rw [C.successSet.eq_univ_of_card hc]; exact mem_univ _)

/-- Integer-only test of a supplied block at precision `1 / (p + 1)`.
The length floor makes witnesses at growing precisions use unbounded blocks. -/
def ThresholdWitness (z : Bool) (k p : ℕ) : Prop :=
  0 < t ∧ p ≤ t ∧ (b + ∑ e, l e) * (p + 1) ≤ (k * (p + 1) + 1) * t ∧
    if z then (∀ x, C.Success x) else p * 2 ^ (t * v) ≤ C.successSet.card * (p + 1)

instance (z : Bool) (k p : ℕ) : Decidable (C.ThresholdWitness z k p) := by
  unfold ThresholdWitness
  infer_instance

theorem thresholdWitness_iff (z : Bool) (k p : ℕ) :
    C.ThresholdWitness z k p ↔ 0 < t ∧ p ≤ t ∧
      ((b + ∑ e, l e : ℕ) : ℝ) / t ≤ k + 1 / ((p : ℝ) + 1) ∧
      if z then (∀ x, C.Success x) else C.avgError ≤ 1 / ((p : ℝ) + 1) := by
  refine and_congr_right fun ht => and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [add_div' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, avgError, sub_le_comm]
    rw [sub_div' (by positivity), one_mul, add_sub_cancel_right,
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  · rfl

/-- Send the index broadcast and duplicate the demanded word on each arc. -/
def ofIndex (D : IndexCode G t b) : PureMultipleDescriptions G t b (fun _ => t) where
  enc x := (D.enc x, fun e => x e.2.val)
  single _ := id
  joint := D.dec

theorem ofIndex_success (D : IndexCode G t b) {x : Tuples v t} :
    (ofIndex D).Success x ↔ D.Success x :=
  ⟨fun h => h.2, fun h => ⟨fun _ => rfl, h⟩⟩

noncomputable section

private def fiber (e : MDArc G) (z : Bits t) : Finset (Bits (l e)) :=
  univ.filter fun w => C.single e w = z

private theorem sum_fibers (e : MDArc G) :
    (∑ x : Tuples v t, (C.fiber e (x e.2.val)).card) * 2 ^ t =
      2 ^ (t * v) * 2 ^ l e := by
  let f (z : Bits t) := (C.fiber e z).card
  have hf : ∑ z, f z = 2 ^ l e := by
    unfold f fiber
    rw [← card_eq_sum_card_fiberwise (f := C.single e) (fun _ _ => mem_univ _),
      card_univ, card_bits]
  calc
    _ = ∑ d : Bits t, ∑ x : Tuples v t, f (x e.2.val + d) := by
      have h (d : Bits t) : ∑ x : Tuples v t, f (x e.2.val + d) =
          ∑ x : Tuples v t, f (x e.2.val) :=
        Equiv.sum_comp (Equiv.addRight (fun _ : Fin v => d)) (fun x => f (x e.2.val))
      simp only [h, sum_const, card_univ, card_bits, smul_eq_mul, f, mul_comm]
    _ = ∑ _x : Tuples v t, 2 ^ l e := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addLeft (x e.2.val)) f).trans hf
    _ = _ := by rw [sum_const, smul_eq_mul, card_univ, card_tuples]

private theorem mem_fiber {x : Tuples v t} (hx : x ∈ C.successSet) (e : MDArc G) :
    (C.enc x).2 e ∈ C.fiber e (x e.2.val) :=
  mem_filter.mpr ⟨mem_univ _, (C.mem_successSet.mp hx).1 e⟩

/-- For each requested word keep the heaviest class of arc descriptions.
The weight includes the costs of the arcs still to be selected. -/
private theorem select_arc (e : MDArc G) (S : Finset (Tuples v t)) (hs : S ⊆ C.successSet)
    (w : Tuples v t → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ U ⊆ S, (∀ x ∈ U, ∀ y ∈ U, x e.2.val = y e.2.val → (C.enc x).2 e = (C.enc y).2 e) ∧
      ∑ x ∈ S, w x / (C.fiber e (x e.2.val)).card ≤ ∑ x ∈ U, w x := by
  let T (z : Bits t) := S.filter fun x => x e.2.val = z
  let score (z : Bits t) (u : Bits (l e)) := ∑ x ∈ T z with (C.enc x).2 e = u, w x
  choose f _ hf using fun z => univ.exists_max_image (score z) univ_nonempty
  let U := S.filter fun x => (C.enc x).2 e = f (x e.2.val)
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy h
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, h]
  rw [← sum_fiberwise S (fun x => x e.2.val), ← sum_fiberwise U (fun x => x e.2.val)]
  refine sum_le_sum fun z _ => ?_
  have hU : U.filter (fun x => x e.2.val = z) = (T z).filter (fun x => (C.enc x).2 e = f z) := by
    ext x
    by_cases hx : x e.2.val = z <;> simp [U, T, hx]
  rw [hU]
  calc
    _ = (∑ x ∈ T z, w x) / (C.fiber e z).card := by
      rw [sum_div]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ score z (f z) := by
      have hmap : ∀ x ∈ T z, (C.enc x).2 e ∈ C.fiber e z := by
        intro x hx
        rw [← (mem_filter.mp hx).2]
        exact C.mem_fiber (hs (mem_filter.mp hx).1) e
      refine div_le_of_le_mul₀ (by positivity) (sum_nonneg fun x _ => hw x) ?_
      rw [← sum_fiberwise_of_maps_to hmap, mul_comm]
      simpa only [nsmul_eq_mul] using (C.fiber e z).sum_le_card_nsmul (score z) (score z (f z))
        (fun u _ => hf z u (mem_univ _))

private theorem weighted_bound (E : Finset (MDArc G)) (S : Finset (Tuples v t))
    (hs : S ⊆ C.successSet)
    (hfix : ∀ e ∉ E, ∀ x ∈ S, ∀ y ∈ S, x e.2.val = y e.2.val → (C.enc x).2 e = (C.enc y).2 e) :
    ∑ x ∈ S, ∏ e ∈ E, ((C.fiber e (x e.2.val)).card : ℝ)⁻¹ ≤ (2 : ℝ) ^ b * storageMax G t := by
  induction E using Finset.induction_on generalizing S with
  | empty =>
    have hst (u : Bits b) : StorageSet G (S.filter fun x => (C.enc x).1 = u) := by
      intro x hx y hy i hside
      obtain ⟨hx, hxu⟩ := mem_filter.mp hx
      obtain ⟨hy, hyu⟩ := mem_filter.mp hy
      have hout : (fun j : ↥(G.side i) => (C.enc x).2 ⟨i, j⟩) =
          (fun j => (C.enc y).2 ⟨i, j⟩) :=
        funext fun j => hfix ⟨i, j⟩ (notMem_empty _) x hx y hy (hside j.val j.property)
      rw [← (C.mem_successSet.mp (hs hx)).2 i, ← (C.mem_successSet.mp (hs hy)).2 i,
        hxu, hyu, hout]
    have hc := card_le_mul_card_image_of_maps_to (s := S) (f := fun x => (C.enc x).1)
      (fun _ _ => mem_univ _) (storageMax G t) (fun u _ => (hst u).card_le)
    rw [card_univ, card_bits, mul_comm] at hc
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  | @insert e E he ih =>
    let w (x : Tuples v t) := ∏ d ∈ E, ((C.fiber d (x d.2.val)).card : ℝ)⁻¹
    obtain ⟨U, hU, hu, hw⟩ := C.select_arc e S hs w (fun _ => prod_nonneg fun _ _ => by positivity)
    refine le_trans ?_ (ih U (hU.trans hs) ?_)
    · simpa only [w, prod_insert he, div_eq_mul_inv, mul_comm] using hw
    · intro d hd x hx y hy hxy
      by_cases hde : d = e
      · subst d; exact hu x hx y hy hxy
      · exact hfix d (by simp [hde, hd]) x (hU hx) y (hU hy) hxy

/-- If each positive factor has mean at most one, the reciprocal of
their product has mean at least one. No independence is required. -/
private theorem reciprocal_mean (S : Finset (Tuples v t)) (f : MDArc G → Tuples v t → ℝ)
    (hf : ∀ x ∈ S, ∀ e, 0 < f e x) (hmean : ∀ e, ∑ x ∈ S, f e x ≤ S.card) :
    (S.card : ℝ) ≤ ∑ x ∈ S, ∏ e, (f e x)⁻¹ := by
  have h (x) (hx : x ∈ S) : 1 ≤ (∏ e, (f e x)⁻¹) + ∑ e, (f e x - 1) := by
    have hp : 0 < ∏ e, f e x := prod_pos fun e _ => hf x hx e
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, Real.log_prod (fun e _ => (hf x hx e).ne')] at hi
    rw [prod_inv_distrib]
    linarith only [hi, sum_le_sum (s := univ) fun e _ => Real.log_le_sub_one_of_pos (hf x hx e)]
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_comm] at hs
  refine hs.trans (add_le_of_nonpos_right (sum_nonpos fun e _ => ?_))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  exact sub_nonpos.mpr (hmean e)

/-- At success probability `q`, there is a factor `q` for the common
word and one for each charged arc. At `q = 1` the bound is exact in bits. -/
theorem success_converse :
    (1 - C.avgError) ^ (mdArcCount G + 1) * (2 : ℝ) ^ (t * v + t * mdArcCount G) ≤
      2 ^ (b + ∑ e, l e) * storageMax G t := by
  let q := 1 - C.avgError
  have hq : q = (C.successSet.card : ℝ) / 2 ^ (t * v) := sub_sub_cancel _ _
  change q ^ _ * _ ≤ _
  rcases C.successSet.eq_empty_or_nonempty with h | h
  · simp [hq, h]
  have hpos : 0 < q := by rw [hq]; exact div_pos (Nat.cast_pos.mpr (card_pos.mpr h)) (by positivity)
  let scale (e : MDArc G) := q * 2 ^ t / 2 ^ l e
  let f (e : MDArc G) (x : Tuples v t) : ℝ := scale e * (C.fiber e (x e.2.val)).card
  have hp (x) (hx : x ∈ C.successSet) (e) : 0 < f e x := by
    have := card_pos.mpr ⟨_, C.mem_fiber hx e⟩
    unfold f scale
    positivity
  have hs (e) : ∑ x ∈ C.successSet, f e x ≤ C.successSet.card := by
    have he : (∑ x : Tuples v t, ((C.fiber e (x e.2.val)).card : ℝ)) * 2 ^ t =
        2 ^ (t * v) * 2 ^ l e := by exact_mod_cast C.sum_fibers e
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ C.successSet)
      (fun _ _ _ => by unfold f scale; positivity)).trans_eq ?_
    unfold f scale
    rw [← mul_sum, div_mul_eq_mul_div, mul_assoc, mul_comm ((2 : ℝ) ^ t), he, hq]
    field_simp
  have hw := reciprocal_mean C.successSet f hp hs
  simp only [f, mul_inv, prod_mul_distrib, ← mul_sum] at hw
  rw [prod_inv_distrib, inv_mul_eq_div, le_div_iff₀ (prod_pos fun e _ => by unfold scale; positivity)]
    at hw
  have hb := hw.trans (C.weighted_bound univ C.successSet (Subset.refl _) (by simp))
  have hc : (C.successSet.card : ℝ) = q * 2 ^ (t * v) := by
    rw [hq, div_mul_cancel₀ _ (by positivity)]
  unfold scale at hb
  rw [prod_div_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, ← mul_div_assoc,
    div_le_iff₀ (by positivity), hc, mul_pow, ← pow_mul] at hb
  rw [pow_succ, pow_add, pow_add]
  unfold mdArcCount
  linarith only [hb]

theorem zeroError_converse (hs : ∀ x, C.Success x) :
    2 ^ (t * v + t * mdArcCount G) ≤ 2 ^ (b + ∑ e, l e) * storageMax G t := by
  have h := C.success_converse
  rw [C.avgError_eq_zero hs, sub_zero, one_pow, one_mul] at h
  exact_mod_cast h

theorem finite_converse (he : C.avgError ≤ 1 / 4) :
    2 ^ (t * v + t * mdArcCount G) ≤
      2 ^ (b + (∑ e, l e) + ((mdArcCount G + 2) * mdArcCount G + 1)) * storageMax G t := by
  have hq : (1 : ℝ) / 2 ≤ 1 - C.avgError := by linarith
  have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq (mdArcCount G + 1))
    (by positivity : 0 ≤ (2 : ℝ) ^ (t * v + t * mdArcCount G))).trans C.success_converse
  rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_right_comm,
    ← pow_add] at h
  refine le_trans (b := 2 ^ (b + (∑ e, l e) + (mdArcCount G + 1)) * storageMax G t)
    (by exact_mod_cast h) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
  nlinarith

theorem rate_converse (ht : 0 < t) (he : C.avgError ≤ 1 / 4) :
    BroadcastRate G + mdArcCount G ≤ ((b + ∑ e, l e : ℕ) : ℝ) / t +
      (((mdArcCount G + 2) * mdArcCount G + 1 : ℕ) : ℝ) / t := by
  have hn : (2 : ℝ) ^ (t * v + t * mdArcCount G) ≤
      2 ^ (b + (∑ e, l e) + ((mdArcCount G + 2) * mdArcCount G + 1)) * (storageMax G t : ℝ) := by
    exact_mod_cast C.finite_converse he
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr (storageMax_pos G t).ne'),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  rw [broadcastRate_eq_sub_storageRate]
  refine (add_le_add_left (sub_le_sub_left (storageRate_le G ht) (v : ℝ)) _).trans ?_
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  field_simp
  push_cast at h ⊢
  linarith

end
end PureMultipleDescriptions

/-- Arbitrarily long positive blocks, joint error and sum-rate tolerances
both tending to zero. For `true` all source blocks must be recovered. -/
def MDSumAchievable (G : IndexInstance v) (zeroError : Bool) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ (t b : ℕ) (l : MDArc G → ℕ), 0 < t ∧ T ≤ t ∧
    ((b + ∑ e, l e : ℕ) : ℝ) / t ≤ R + ε ∧ ∃ C : PureMultipleDescriptions G t b l,
      if zeroError then (∀ x, C.Success x) else C.avgError ≤ ε

noncomputable def mdSumRate (G : IndexInstance v) (zeroError : Bool) : ℝ :=
  sInf {R | MDSumAchievable G zeroError R}

open Filter in
theorem md_sumAchievable_nat_iff (G : IndexInstance v) (z : Bool) (k : ℕ) :
    MDSumAchievable G z k ↔ ∀ p : ℕ, ∃ (t b : ℕ) (l : MDArc G → ℕ)
      (C : PureMultipleDescriptions G t b l), C.ThresholdWitness z k p := by
  constructor
  · intro h p
    obtain ⟨t, b, l, ht, hp, hb, C, he⟩ := h (1 / ((p : ℝ) + 1)) (by positivity) p
    exact ⟨t, b, l, C, (C.thresholdWitness_iff z k p).mpr ⟨ht, hp, hb, he⟩⟩
  · intro h ε hε T
    obtain ⟨p, hpT, hp⟩ := ((eventually_ge_atTop T).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)).exists
    obtain ⟨t, b, l, C, hC⟩ := h p
    obtain ⟨ht, hpt, hb, he⟩ := (C.thresholdWitness_iff z k p).mp hC
    refine ⟨t, b, l, ht, hpT.trans hpt, hb.trans (add_le_add le_rfl hp.le), C, ?_⟩
    cases z
    · exact (show C.avgError ≤ 1 / ((p : ℝ) + 1) from he).trans hp.le
    · exact he

theorem md_sumAchievable_iff (G : IndexInstance v) (z : Bool) (R : ℝ) :
    MDSumAchievable G z R ↔ BroadcastRate G + mdArcCount G ≤ R := by
  constructor
  · intro h
    apply le_of_forall_pos_le_add
    intro ε hε
    let K := (mdArcCount G + 2) * mdArcCount G + 1
    obtain ⟨T, hT⟩ := exists_nat_gt ((K : ℝ) / (ε / 2))
    obtain ⟨t, b, l, ht, htT, hb, C, hC⟩ :=
      h (min (ε / 2) (1 / 4)) (by positivity) T
    have he : C.avgError ≤ 1 / 4 := by
      cases z
      · exact le_trans hC (min_le_right _ _)
      · rw [C.avgError_eq_zero hC]; norm_num
    have hs : (K : ℝ) / t ≤ ε / 2 := by
      have hh := hT.le.trans (Nat.cast_le.mpr htT)
      rw [div_le_iff₀ (Nat.cast_pos.mpr ht)]
      rwa [div_le_iff₀ (by positivity), mul_comm] at hh
    exact (C.rate_converse ht he).trans
      ((add_le_add (hb.trans (add_le_add_right (min_le_left _ _) R)) hs).trans_eq (by ring))
  · intro h ε hε T
    have ha : BroadcastAchievable G true (R - mdArcCount G) := by
      rw [broadcastAchievable_iff, ← broadcastRate_eq_sub_storageRate]
      exact le_sub_iff_add_le.mpr h
    obtain ⟨t, b, ht, hT, hb, D, hD⟩ := ha ε hε T
    let C := PureMultipleDescriptions.ofIndex D
    have hC : ∀ x, C.Success x := fun x =>
      (PureMultipleDescriptions.ofIndex_success D).mpr (hD x)
    refine ⟨t, b, fun _ => t, ht, hT, ?_, C, ?_⟩
    · simp only [sum_const, card_univ, smul_eq_mul, Nat.cast_add, Nat.cast_mul, add_div,
        mul_div_cancel_right₀ _ (show (t : ℝ) ≠ 0 by positivity)]
      unfold mdArcCount at hb
      linarith
    · cases z
      · exact (C.avgError_eq_zero hC).trans_le hε.le
      · exact hC

theorem md_sumRate_eq (G : IndexInstance v) (z : Bool) :
    mdSumRate G z = BroadcastRate G + mdArcCount G := by
  simp_rw [mdSumRate, md_sumAchievable_iff]
  exact csInf_Ici

theorem md_sumRate_isLeast (G : IndexInstance v) (z : Bool) :
    IsLeast {R | MDSumAchievable G z R} (mdSumRate G z) := by
  simp_rw [md_sumRate_eq, md_sumAchievable_iff]
  exact isLeast_Ici

theorem md_zeroError_sumRate_eq (G : IndexInstance v) :
    mdSumRate G true = ZeroErrorBroadcastRate G + mdArcCount G := by
  rw [md_sumRate_eq, zeroErrorBroadcastRate_eq_broadcastRate]

/-- Repeat a perfect block separately on the common word and on each
arc. No receiver needs access to any additional description. -/
theorem PureMultipleDescriptions.achievable_of_zeroError {l : MDArc G → ℕ}
    (C : PureMultipleDescriptions G t b l) (ht : 0 < t) (hs : ∀ x, C.Success x) :
    MDSumAchievable G true (((b + ∑ e, l e : ℕ) : ℝ) / t) := by
  intro ε hε T
  let n := T + 1
  let blocks (w : ℕ) : Bits (n * w) ≃ Tuples n w :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl (Fin 2))).trans
      (Equiv.curry (Fin n) (Fin w) (Fin 2))
  let src (x : Tuples v (n * t)) (j : Fin n) : Tuples v t := fun i => blocks t (x i) j
  let D : PureMultipleDescriptions G (n * t) (n * b) (fun e => n * l e) := {
    enc := fun x => ((blocks b).symm fun j => (C.enc (src x j)).1,
      fun e => (blocks (l e)).symm fun j => (C.enc (src x j)).2 e)
    single := fun e y => (blocks t).symm fun j => C.single e (blocks (l e) y j)
    joint := fun i u y => (blocks t).symm fun j =>
      C.joint i (blocks b u j) (fun a => blocks (l ⟨i, a⟩) (y a) j) }
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨_, _, _, Nat.mul_pos hn ht, (Nat.le_succ T).trans (Nat.le_mul_of_pos_right n ht),
    ?_, D, ?_⟩
  · rw [← mul_sum, ← Nat.mul_add, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (show (n : ℝ) ≠ 0 by positivity)]
    exact le_add_of_nonneg_right hε.le
  · change ∀ x, D.Success x
    intro x
    constructor
    · intro e
      apply (blocks t).injective
      funext j
      simp only [D, Equiv.apply_symm_apply]
      exact (hs (src x j)).1 e
    · intro i
      apply (blocks t).injective
      funext j
      simp only [D, Equiv.apply_symm_apply]
      exact (hs (src x j)).2 i

/-- The same optimum is the infimum over individual perfect finite codes.
This does not assert that any block attains the infimum. -/
theorem md_sumRate_isGLB_zeroError_blocks (G : IndexInstance v) (z : Bool) :
    IsGLB {R : ℝ | ∃ (t b : ℕ) (l : MDArc G → ℕ) (C : PureMultipleDescriptions G t b l),
      0 < t ∧ (∀ x, C.Success x) ∧ R = ((b + ∑ e, l e : ℕ) : ℝ) / t} (mdSumRate G z) := by
  rw [md_sumRate_eq]
  constructor
  · rintro _ ⟨t, b, l, C, ht, hs, rfl⟩
    exact (md_sumAchievable_iff G true _).mp (C.achievable_of_zeroError ht hs)
  · intro a ha
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, b, l, ht, _, hb, C, hs⟩ := (md_sumAchievable_iff G true _).mpr le_rfl ε hε 0
    exact (ha ⟨t, b, l, C, ht, hs, rfl⟩).trans hb

/-! ## The unreduced circuit graph -/

namespace MDCore

noncomputable section

variable (M : FiniteMatroid m)

private theorem map_core : univ.map M.coreEmb.toEmbedding = M.core := by
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  exact M.coreEmb_mem i

private def liftInc (p : Incidence M.restrictCore) : Incidence M :=
  ⟨(M.coreEmb p.val.1, p.val.2.map M.coreEmb.toEmbedding), by
    obtain ⟨hc, he⟩ := (mem_incidences _).mp p.property
    exact (mem_incidences M).mpr ⟨M.mem_circuits.mpr
      ((M.restrictCore_isCircuit_iff _).mp (M.restrictCore.mem_circuits.mp hc)),
      mem_map_of_mem _ he⟩⟩

private theorem liftInc_injective : Function.Injective (liftInc M) := by
  intro p q h
  exact Subtype.ext (Prod.ext (M.coreEmb.injective (congrArg (fun r => r.val.1) h))
    (map_inj.mp (congrArg (fun r => r.val.2) h)))

private def loopInc (e : ↥M.loops) : Incidence M :=
  ⟨(e.val, {e.val}), (mem_incidences M).mpr ⟨M.mem_circuits.mpr (by
    have hl : M.rank {e.val} = 0 := M.mem_loops.mp e.property
    refine ⟨by simp [FiniteMatroid.Indep, hl], fun S hS => ?_⟩
    rw [ssubset_singleton_iff.mp hS]
    simp [FiniteMatroid.Indep]), mem_singleton_self _⟩⟩

private theorem core_ne_loop (i : Fin M.core.card) (e : ↥M.loops) : M.coreEmb i ≠ e.val := by
  intro h
  have hi := M.coreEmb_mem i
  rw [h] at hi
  exact (M.mem_core.mp hi).1 (M.mem_loops.mp e.property)

private theorem incidence_cases (p : Incidence M) :
    (∃ q, liftInc M q = p) ∨ ∃ e, loopInc M e = p := by
  obtain ⟨hc, he⟩ := (mem_incidences M).mp p.property
  have hC := M.mem_circuits.mp hc
  by_cases h₂ : 2 ≤ p.val.2.card
  · have hs : p.val.2 ⊆ M.core := fun i hi => M.mem_core.mpr
      ⟨fun hl => M.not_mem_circuit_of_isLoop_of_two_le hl hC h₂ hi,
       fun hcol => M.not_mem_circuit_of_isColoop hcol hC hi⟩
    rw [← map_core M] at hs
    obtain ⟨C, _, hmap⟩ := subset_map_iff.mp hs
    rw [hmap] at he hC
    obtain ⟨i, hi, hei⟩ := mem_map.mp he
    have hq := (mem_incidences M.restrictCore (p := (i, C))).mpr
      ⟨M.restrictCore.mem_circuits.mpr ((M.restrictCore_isCircuit_iff C).mpr hC), hi⟩
    exact Or.inl ⟨⟨_, hq⟩, Subtype.ext (Prod.ext hei hmap.symm)⟩
  · have hs : p.val.2 = {p.val.1} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by rw [card_singleton]; omega)).symm
    have hl := hC.rank_erase he
    rw [hs, erase_singleton, M.rank_empty] at hl
    exact Or.inr ⟨⟨_, M.mem_loops.mpr hl.symm⟩, Subtype.ext (Prod.ext rfl hs.symm)⟩

private theorem count : incidenceCount M = incidenceCount M.restrictCore + M.loops.card := by
  have hb : Function.Bijective (Sum.elim (liftInc M) (loopInc M)) := by
    refine ⟨Sum.elim_injective.mpr ⟨liftInc_injective M, ?_, ?_⟩, ?_⟩
    · exact fun _ _ h => Subtype.ext (congrArg (fun p => p.val.1) h)
    · exact fun p e h => core_ne_loop M p.val.1 e (congrArg (fun q => q.val.1) h)
    · intro p
      rcases incidence_cases M p with ⟨q, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨.inl q, rfl⟩
      · exact ⟨.inr e, rfl⟩
  simpa only [Fintype.card_sum, Incidence, Fintype.card_coe, incidenceCount] using
    (Fintype.card_congr (Equiv.ofBijective _ hb)).symm

private def vertex : Fin (M.core.card + incidenceCount M.restrictCore) →
    Fin (m + incidenceCount M) :=
  vertexEquiv M ∘ Sum.map M.coreEmb (liftInc M) ∘ (vertexEquiv M.restrictCore).symm

private theorem vertex_injective : Function.Injective (vertex M) :=
  (vertexEquiv M).injective.comp
    ((M.coreEmb.injective.sumMap (liftInc_injective M)).comp (vertexEquiv _).symm.injective)

private theorem vertex_main (i) :
    vertex M (main M.restrictCore i) = main M (M.coreEmb i) := by
  simp [vertex, main]

private theorem vertex_share (p) :
    vertex M (share M.restrictCore p) = share M (liftInc M p) := by
  simp [vertex, share]

private theorem side (i j) :
    vertex M j ∈ (circuitGraph M).side (vertex M i) ↔ j ∈ (circuitGraph M.restrictCore).side i := by
  rcases vertex_cases M.restrictCore i with ⟨e, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases vertex_cases M.restrictCore j with ⟨f, rfl⟩ | ⟨q, rfl⟩
  · simp [vertex_main]
  · simp only [vertex_main, vertex_share, side_main, mem_bundle]
    exact M.coreEmb.injective.eq_iff
  · simp only [vertex_main, vertex_share, side_share, mem_union, siblings, mem_erase,
      main_not_mem_bundle, and_false, false_or, mem_mains]
    exact and_congr (not_congr M.coreEmb.injective.eq_iff) (mem_map' M.coreEmb.toEmbedding)
  · simp only [vertex_share, side_share, mem_union, mem_siblings, share_not_mem_mains, or_false]
    exact and_congr (not_congr (liftInc_injective M).eq_iff) M.coreEmb.injective.eq_iff

private theorem loop_side (e : ↥M.loops) :
    (circuitGraph M).side (share M (loopInc M e)) = ∅ := by
  have hs : siblings M (loopInc M e) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hne, hb⟩ := mem_erase.mp hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    rcases incidence_cases M p with ⟨q, rfl⟩ | ⟨d, rfl⟩
    · exact core_ne_loop M q.val.1 e (mem_filter.mp hp).2
    · exact hne (congrArg (fun a => share M (loopInc M a)) (Subtype.ext (mem_filter.mp hp).2))
  rw [side_share, hs]
  simp [loopInc, mains]

/-- A loop share has no inputs, its main sees only that share, and a
coloop main has no inputs. Thus projection to the core loses no rows. -/
private theorem outside {S : Finset (Tuples (m + incidenceCount M) t)}
    (hS : StorageSet (circuitGraph M) S) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (i) (hi : ¬ ∃ j, vertex M j = i) : x i = y i := by
  have hl (e : ↥M.loops) : x (share M (loopInc M e)) = y (share M (loopInc M e)) :=
    hS x hx y hy _ (by rw [loop_side]; simp)
  rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
  · apply hS x hx y hy
    rw [side_main]
    intro i h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    rcases incidence_cases M p with ⟨q, rfl⟩ | ⟨d, rfl⟩
    · exact (hi ⟨main _ q.val.1, (vertex_main M _).trans
        (congrArg (main M) (mem_filter.mp hp).2)⟩).elim
    · exact hl d
  · rcases incidence_cases M p with ⟨q, rfl⟩ | ⟨d, rfl⟩
    · exact (hi ⟨_, vertex_share M q⟩).elim
    · exact hl d

private theorem storage (t : ℕ) :
    storageMax (circuitGraph M) t = storageMax (circuitGraph M.restrictCore) t := by
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_storageMax (circuitGraph M) t
    let f (x : Tuples (m + incidenceCount M) t) := x ∘ vertex M
    have hi : Set.InjOn f ↑S := by
      intro x hx y hy h
      funext i
      by_cases he : ∃ j, vertex M j = i
      · obtain ⟨j, rfl⟩ := he
        exact congrFun h j
      · exact outside M hS hx hy i he
    rw [← hc, ← card_image_of_injOn hi]
    apply StorageSet.card_le
    intro u hu w hw i h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    apply hS x hx y hy (vertex M i)
    intro k hk
    by_cases he : ∃ j, vertex M j = k
    · obtain ⟨j, rfl⟩ := he
      exact h j ((side M i j).mp hk)
    · exact outside M hS hx hy k he
  · obtain ⟨S, hS, hc⟩ := exists_storageMax (circuitGraph M.restrictCore) t
    let f (x : Tuples (M.core.card + incidenceCount M.restrictCore) t) :=
      Function.extend (vertex M) x (fun _ => 0)
    have hf (x i) : f x (vertex M i) = x i := (vertex_injective M).extend_apply _ _ _
    have hi : Function.Injective f := fun x y h => funext fun i =>
      (hf x i).symm.trans ((congrFun h _).trans (hf y i))
    rw [← hc, ← card_image_of_injective S hi]
    apply StorageSet.card_le
    intro u hu w hw i h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    by_cases he : ∃ j, vertex M j = i
    · obtain ⟨j, rfl⟩ := he
      rw [hf, hf]
      apply hS x hx y hy j
      intro k hk
      simpa only [hf] using h _ ((side M j k).mpr hk)
    · simp only [f, Function.extend_apply' _ _ i he]

private theorem deficit :
    BroadcastRate (circuitGraph M) - circuitK M =
      BroadcastRate (circuitGraph M.restrictCore) - circuitK M.restrictCore := by
  have hpart : M.core.card + M.loops.card + M.coloops.card = m := by
    have hd : Disjoint M.core M.loops := disjoint_left.mpr fun _ h hl =>
      (M.mem_core.mp h).1 (M.mem_loops.mp hl)
    have hu : M.core ∪ M.loops = M.coloopsᶜ := by
      ext e
      simp only [mem_union, M.mem_core, M.mem_loops, mem_compl, M.mem_coloops]
      by_cases h : M.IsLoop e
      · simp [h, M.not_isColoop_of_isLoop h]
      · simp [h]
    rw [← card_union_of_disjoint hd, hu, card_compl_add_card, Fintype.card_fin]
  have hr : M.rank univ = M.restrictCore.rank univ + M.coloops.card := by
    change M.rank univ = M.rank (univ.map M.coreEmb.toEmbedding) + _
    rw [map_core]
    simpa only [univ_inter] using M.rank_eq_rank_inter_core_add_coloops univ
  have hn : m + incidenceCount M + circuitK M.restrictCore =
      M.core.card + incidenceCount M.restrictCore + circuitK M := by
    have hle : M.rank univ ≤ m := by simpa using M.rank_le_card univ
    have hle' : M.restrictCore.rank univ ≤ M.core.card := by
      simpa using M.restrictCore.rank_le_card univ
    unfold circuitK
    rw [count]
    omega
  have hs : AsymptoticStorageRate (circuitGraph M) =
      AsymptoticStorageRate (circuitGraph M.restrictCore) := by
    simp only [AsymptoticStorageRate, storage M]
  rw [broadcastRate_eq_sub_storageRate, broadcastRate_eq_sub_storageRate, hs]
  have h := congrArg (Nat.cast : ℕ → ℝ) hn
  simp only [Nat.cast_add] at h ⊢
  linarith

private theorem empty (N : FiniteMatroid m) (hm : m = 0) :
    BroadcastRate (circuitGraph N) = (circuitK N : ℝ) := by
  subst m
  have hv : ((0 + incidenceCount N : ℕ) : ℝ) = 0 := by simp [incidenceCount, incidences]
  have hk : (circuitK N : ℝ) = 0 := by simp [circuitK]
  rw [broadcastRate_eq_sub_storageRate, hk]
  linarith [asymptoticStorageRate_nonneg (circuitGraph N),
    asymptoticStorageRate_le_card (circuitGraph N)]

end
end MDCore

/-- The lower promise and its equality test on the original graph, even
for loops, coloops and the empty matroid. No finite attainment is assumed. -/
theorem md_circuit_threshold_all (M : FiniteMatroid m) (z : Bool) :
    (circuitK M : ℝ) + mdArcCount (circuitGraph M) ≤ mdSumRate (circuitGraph M) z ∧
    (mdSumRate (circuitGraph M) z =
      (circuitK M : ℝ) + mdArcCount (circuitGraph M) ↔ AlmostEntropic M) := by
  rw [md_sumRate_eq, add_le_add_iff_right, add_left_inj, ← sub_nonneg, ← sub_eq_zero,
    MDCore.deficit, sub_nonneg, sub_eq_zero]
  rcases M.core.eq_empty_or_nonempty with he | hn
  · have h := MDCore.empty M.restrictCore (by rw [he, card_empty])
    exact ⟨h.ge, iff_of_true h (M.almostEntropic_of_core_empty he)⟩
  · have h := M.reduced_restrictCore hn
    exact ⟨circuitK_le_broadcastRate _ h,
      (beta_eq_k_iff_almostEntropic _ h).trans M.almostEntropic_iff_restrictCore.symm⟩

theorem md_sumRate_eq_iff_almostEntropic (M : FiniteMatroid m) (z : Bool) :
    mdSumRate (circuitGraph M) z =
      (circuitK M : ℝ) + mdArcCount (circuitGraph M) ↔ AlmostEntropic M :=
  (md_circuit_threshold_all M z).2

/-- At a fixed length the shifted budget is attainable exactly when the
index budget is. This is separate from the asymptotic equivalence above. -/
theorem md_zeroError_circuitK_iff_index (M : FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    (∃ (b : ℕ) (l : MDArc (circuitGraph M) → ℕ)
      (C : PureMultipleDescriptions (circuitGraph M) t b l),
      b + ∑ e, l e ≤ (circuitK M + mdArcCount (circuitGraph M)) * t ∧ ∀ x, C.Success x) ↔
    ∃ D : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, D.Success x := by
  constructor
  · rintro ⟨b, l, C, hb, hs⟩
    apply (zeroError_circuitK_iff_storageMax M hM t).mpr
    refine le_antisymm (storageMax_circuitGraph_le_pow_circuitD M hM t) ?_
    have h := (C.zeroError_converse hs).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
    have he : t * (m + incidenceCount M) + t * mdArcCount (circuitGraph M) =
        (circuitK M + mdArcCount (circuitGraph M)) * t + t * circuitD M := by
      rw [← congrArg (t * ·) (circuitK_add_circuitD M hM)]
      ring
    rw [he, pow_add] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · rintro ⟨D, hD⟩
    exact ⟨_, _, .ofIndex D, by simp [mdArcCount, add_mul],
      fun x => (PureMultipleDescriptions.ofIndex_success D).mpr (hD x)⟩

/-! ## Expected Hamming distortion at target zero -/

abbrev MDDemand (G : IndexInstance v) := MDArc G ⊕ Fin v

namespace PureMultipleDescriptions

noncomputable section

variable {l : MDArc G → ℕ} (C : PureMultipleDescriptions G t b l)

def target : MDDemand G → Fin v := Sum.elim (fun e => e.2.val) id

def estimate (x : Tuples v t) : MDDemand G → Bits t :=
  Sum.elim (fun e => C.single e ((C.enc x).2 e))
    (fun i => C.joint i (C.enc x).1 (fun j => (C.enc x).2 ⟨i, j⟩))

/-- Mean fraction of incorrect bits for this demand under the product source. -/
def distortion (a : MDDemand G) : ℝ :=
  (∑ x, (hammingDist (C.estimate x a) (x (target a)) : ℝ)) / (2 ^ (t * v) * t)

theorem distortion_eq_zero (h : ∀ x, C.Success x) (a : MDDemand G) :
    C.distortion a = 0 := by
  have he (x) : C.estimate x a = x (target a) := by
    cases a with
    | inl e => exact (h x).1 e
    | inr i => exact (h x).2 i
  simp [distortion, he]

private def mask (x : Tuples v t) : Finset (MDDemand G × Fin t) :=
  univ.filter fun p => C.estimate x p.1 p.2 ≠ x (target p.1) p.2

private def flipMask (s : Finset (MDDemand G × Fin t)) (a : MDDemand G) (y : Bits t) : Bits t :=
  fun i => if (a, i) ∈ s then 1 - y i else y i

private theorem flipMask_estimate (x : Tuples v t) (a : MDDemand G) :
    flipMask (C.mask x) a (C.estimate x a) = x (target a) := by
  have bit (u w : Fin 2) : (if u ≠ w then 1 - u else u) = w := by
    fin_cases u <;> fin_cases w <;> decide
  funext i
  simp only [flipMask, mask, mem_filter, mem_univ, true_and, bit]

private def sparse (G : IndexInstance v) (t : ℕ) (ρ : ℝ) :
    Finset (Finset (MDDemand G × Fin t)) :=
  univ.filter fun s => (s.card : ℝ) ≤ ρ * t

/-- Weight each error set by `p ^ card`. The sum over *all* sets is
`(1+p)^(number of bits)`, so sufficiently sparse sets have arbitrarily
small description rate, uniformly in the blocklength. -/
private theorem sparse_bound (G : IndexInstance v) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℕ, (sparse G t ρ).card ≤ 2 ^ ⌈η * t⌉₊ := by
  let n := Fintype.card (MDDemand G)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := η * Real.log 2 / 2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨p, hp, hp'⟩ := exists_between (show (0 : ℝ) < min 1 (c / (n + 1)) by positivity)
  obtain ⟨hp1, hpc⟩ := lt_min_iff.mp hp'
  rw [lt_div_iff₀ (by positivity)] at hpc
  have hn : (n : ℝ) * Real.log (1 + p) ≤ c := by
    have hlog : Real.log (1 + p) ≤ p := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + p by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]
  let ρ := c / -Real.log p
  have hl := neg_pos.mpr (Real.log_neg hp hp1)
  have hρ : ρ * -Real.log p = c := div_mul_cancel₀ _ hl.ne'
  refine ⟨ρ, div_pos hc hl, fun t => ?_⟩
  let S := sparse G t ρ
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp; exact mul_nonneg (div_pos hc hl).le (by positivity)⟩⟩)
  have hw : (S.card : ℝ) * p ^ (ρ * t) ≤ (1 + p) ^ (n * t) := by
    calc
      _ = ∑ _s ∈ S, p ^ (ρ * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ S, p ^ s.card := by
        refine sum_le_sum fun s hs => ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp hp1.le (mem_filter.mp hs).2
      _ ≤ ∑ s ∈ (univ : Finset (MDDemand G × Fin t)).powerset, p ^ s.card :=
        sum_le_sum_of_subset_of_nonneg (fun s _ => mem_powerset.mpr (subset_univ s))
          (fun _ _ _ => by positivity)
      _ = _ := by
        simpa only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, n] using
          (prod_one_add (f := fun _ : MDDemand G × Fin t => p) univ).symm
  have h := Real.log_le_log (mul_pos hS (Real.rpow_pos_of_pos hp _)) hw
  rw [Real.log_mul hS.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp,
    Real.log_pow, Nat.cast_mul] at h
  change S.card ≤ _
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.log_le_log_iff hS (by positivity), Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (η * t)) h2.le)
  have ht := Nat.cast_nonneg (α := ℝ) t
  have hnt := mul_le_mul_of_nonneg_right hn ht
  have hρt := congrArg (fun x : ℝ => x * t) hρ
  unfold c at hnt hρt
  linarith only [h, hnt, hρt]

private theorem mask_sum (ht : 0 < t) {δ : ℝ} (hd : ∀ a, C.distortion a ≤ δ) :
    ∑ x, ((C.mask x).card : ℝ) ≤
      Fintype.card (MDDemand G) * (δ * (2 ^ (t * v) * t)) := by
  simp only [mask, card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  simpa only [hammingDist, card_filter, Nat.cast_sum] using
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (t * v) * t)).mp (hd a)

/-- The common word carries a mask for vertex decoders. Every arc pays
for its own copy for the singleton decoder; no decoder sees the source. -/
private theorem repair (ht : 0 < t) {δ ρ ε : ℝ} (hρ : 0 < ρ)
    (hd : ∀ a, C.distortion a ≤ δ) (hδ : Fintype.card (MDDemand G) * δ ≤ ε * ρ)
    {w : ℕ} (hw : (sparse G t ρ).card ≤ 2 ^ w) :
    ∃ D : PureMultipleDescriptions G t (b + w) (fun e => l e + w), D.avgError ≤ ε := by
  let S := sparse G t ρ
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Bits w)
    (by rw [Fintype.card_coe, card_bits]; exact hw)
  let label (x : Tuples v t) := if h : C.mask x ∈ S then f ⟨_, h⟩ else 0
  let read := Function.extend f (fun s : ↥S => s.val) (fun _ => ∅)
  let join (a : ℕ) : Bits a × Bits w ≃ Bits (a + w) := Fin.appendEquiv a w
  let D : PureMultipleDescriptions G t (b + w) (fun e => l e + w) := {
    enc := fun x => (join b ((C.enc x).1, label x),
      fun e => join (l e) ((C.enc x).2 e, label x))
    single := fun e y => flipMask (read ((join (l e)).symm y).2) (.inl e)
      (C.single e ((join (l e)).symm y).1)
    joint := fun i u y => flipMask (read ((join b).symm u).2) (.inr i)
      (C.joint i ((join b).symm u).1 (fun j => ((join (l ⟨i, j⟩)).symm (y j)).1)) }
  have good (x) (hx : (C.mask x).card ≤ ρ * t) : D.Success x := by
    have hm : C.mask x ∈ S := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hr : read (label x) = C.mask x := by
      unfold label read
      rw [dite_eq_left hm, f.injective.extend_apply]
    constructor
    · intro e
      simp only [D, Equiv.symm_apply_apply, hr]
      exact C.flipMask_estimate x (.inl e)
    · intro i
      simp only [D, Equiv.symm_apply_apply, hr]
      exact C.flipMask_estimate x (.inr i)
  refine ⟨D, ?_⟩
  have hbad : ((D.successSetᶜ).card : ℝ) * (ρ * t) ≤ ε * 2 ^ (t * v) * (ρ * t) := by
    calc
      _ = ∑ _x ∈ D.successSetᶜ, ρ * t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ D.successSetᶜ, ((C.mask x).card : ℝ) := by
        refine sum_le_sum fun x hx => le_of_not_ge fun h => ?_
        exact mem_compl.mp hx (D.mem_successSet.mpr (good x h))
      _ ≤ ∑ x, ((C.mask x).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := (C.mask_sum ht hd).trans (by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hδ (by positivity)).trans_eq (by ring))
  have hb := le_of_mul_le_mul_right hbad (by positivity)
  rw [card_compl, Nat.cast_sub D.successSet.card_le_univ, card_tuples, Nat.cast_pow,
    Nat.cast_ofNat] at hb
  rw [avgError, sub_le_comm, le_div_iff₀ (by positivity)]
  linarith

end
end PureMultipleDescriptions

/-- Each individual demand has expected normalized Hamming loss tending
to zero. A block containing even one wrong bit need not be rare. -/
def MDZeroDistortionAchievable (G : IndexInstance v) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ (t b : ℕ) (l : MDArc G → ℕ), 0 < t ∧ T ≤ t ∧
    ((b + ∑ e, l e : ℕ) : ℝ) / t ≤ R + ε ∧ ∃ C : PureMultipleDescriptions G t b l,
      ∀ a, C.distortion a ≤ ε

noncomputable def mdZeroDistortionSumRate (G : IndexInstance v) : ℝ :=
  sInf {R | MDZeroDistortionAchievable G R}

theorem md_zeroDistortionAchievable_iff (G : IndexInstance v) (R : ℝ) :
    MDZeroDistortionAchievable G R ↔ BroadcastRate G + mdArcCount G ≤ R := by
  constructor
  · intro h
    apply (md_sumAchievable_iff G false R).mp
    intro ε hε T
    let η := ε / (4 * ((mdArcCount G : ℝ) + 1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨ρ, hρ, hcard⟩ := PureMultipleDescriptions.sparse_bound G hη
    let n := Fintype.card (MDDemand G)
    let δ := min (ε / 2) (ε * ρ / (n + 1))
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    obtain ⟨t, b, l, ht, hT, hb, C, hC⟩ := h δ hd (max T N)
    have hδ : (n : ℝ) * δ ≤ ε * ρ := by
      have h' : δ ≤ ε * ρ / (n + 1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h'
      linarith
    obtain ⟨D, he⟩ := C.repair ht hρ hC hδ (hcard t)
    refine ⟨t, _, _, ht, (le_max_left _ _).trans hT, ?_, D, he⟩
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have h1 := (div_lt_iff₀ hη).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hT)))
    have hw : (⌈η * t⌉₊ : ℝ) ≤ 2 * η * t := by
      linarith [Nat.ceil_lt_add_one (mul_nonneg hη.le ht'.le)]
    have hcost : ((mdArcCount G : ℝ) + 1) * (⌈η * t⌉₊ : ℝ) ≤ ε / 2 * t := by
      refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (mdArcCount G : ℝ) + 1)).trans_eq ?_
      unfold η
      field_simp
      ring
    have hr := hb.trans (add_le_add_right (show δ ≤ ε / 2 from min_le_left _ _) R)
    rw [div_le_iff₀ ht'] at hr ⊢
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_add] at hr
    unfold mdArcCount at hcost
    linarith only [hr, hcost]
  · intro h ε hε T
    obtain ⟨t, b, l, ht, hT, hb, C, hC⟩ := (md_sumAchievable_iff G true R).mpr h ε hε T
    exact ⟨t, b, l, ht, hT, hb, C, fun a => (C.distortion_eq_zero hC a).trans_le hε.le⟩

theorem md_zeroDistortion_sumRate_eq (G : IndexInstance v) :
    mdZeroDistortionSumRate G = BroadcastRate G + mdArcCount G := by
  simp_rw [mdZeroDistortionSumRate, md_zeroDistortionAchievable_iff]
  exact csInf_Ici

theorem md_zeroDistortion_sumRate_eq_iff_almostEntropic (M : FiniteMatroid m) :
    mdZeroDistortionSumRate (circuitGraph M) =
      (circuitK M : ℝ) + mdArcCount (circuitGraph M) ↔ AlmostEntropic M := by
  rw [md_zeroDistortion_sumRate_eq, ← md_sumRate_eq _ false]
  exact md_sumRate_eq_iff_almostEntropic M false

/-! ## Effective input and exact threshold reduction -/

/-- Row-major arc incidence specifies the decoder subsets and targets.
The second table lists one rational mass (numerator, positive denominator)
per source letter, in `finFunctionFinEquiv` order. -/
abbrev RawMDTable := RawIndex × List (ℕ × ℕ)

def mdTable (r : RawIndex) : RawMDTable :=
  (r, List.replicate (2 ^ r.1) (1, 2 ^ r.1))

def mdLetterProb (G : IndexInstance v) (x : Bits v) : ℚ :=
  let i := finFunctionFinEquiv x
  let p := (mdTable G.toRaw).2[i.val]'(by
    simpa only [mdTable, List.length_replicate, IndexInstance.toRaw] using i.isLt)
  (p.1 : ℚ) / p.2

theorem mdLetterProb_eq (G : IndexInstance v) (x : Bits v) :
    mdLetterProb G x = 1 / (2 : ℚ) ^ v := by
  simp [mdLetterProb, mdTable, IndexInstance.toRaw]

theorem mdLetterProb_normalized (G : IndexInstance v) :
    (∀ x, 0 < mdLetterProb G x) ∧ ∑ x, mdLetterProb G x = 1 := by
  constructor
  · intro x; rw [mdLetterProb_eq]; positivity
  · simp only [mdLetterProb_eq, sum_const, card_univ, card_bits, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp

/-- The printed one-letter rational law, used independently at every time,
gives precisely the operational joint error. -/
theorem PureMultipleDescriptions.avgError_eq_table {l : MDArc G → ℕ}
    (C : PureMultipleDescriptions G t b l) :
    C.avgError = 1 - ∑ x ∈ C.successSet, ∏ s : Fin t,
      (mdLetterProb G (fun i => x i s) : ℝ) := by
  simp only [avgError, mdLetterProb_eq, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul,
    div_pow, one_pow, ← pow_mul, mul_comm v t, mul_one_div]

theorem PureMultipleDescriptions.distortion_eq_table {l : MDArc G → ℕ}
    (C : PureMultipleDescriptions G t b l) (a : MDDemand G) :
    C.distortion a = (∑ x, (hammingDist (C.estimate x a) (x (target a)) : ℝ) *
      ∏ s : Fin t, (mdLetterProb G (fun i => x i s) : ℝ)) / t := by
  simp only [distortion, mdLetterProb_eq, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow,
    ← pow_mul, mul_comm v t, mul_one_div, ← sum_div, div_div]

open Primrec in
theorem primrec_mdTable : Primrec mdTable := by
  have hp : Primrec (fun r : RawIndex => 2 ^ r.1) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) fst
  have he : Primrec₂ (fun (r : RawIndex) (_ : ℕ) => (1, 2 ^ r.1)) :=
    (pair (const 1) (hp.comp fst)).to₂
  exact pair Primrec.id ((list_map (list_range.comp hp) he).of_eq fun _ => by
    rw [List.map_const', List.length_range])

/-- Check the adjacency matrix and the entire rational law before
constructing the decoder subsets. No graph is substituted on failure. -/
def mdDecode (r : RawMDTable) : Option AnyIndexInstance :=
  if h : IsValidRawIndex r.1 ∧ mdTable r.1 = r then
    some (AnyIndexInstance.equivValidRaw.symm ⟨r.1, h.1⟩) else none

theorem mdDecode_eq_some (r : RawMDTable) (I : AnyIndexInstance) :
    mdDecode r = some I ↔ mdTable I.toRaw = r := by
  constructor
  · unfold mdDecode
    split_ifs with h
    · intro he
      obtain rfl := Option.some.inj he
      exact (congrArg mdTable (IndexInstance.toRaw_ofValidRaw ⟨r.1, h.1⟩)).trans h.2
    · simp
  · rintro rfl
    rw [mdDecode, dite_eq_left ⟨I.2.isValid_toRaw, rfl⟩]
    exact congrArg some (AnyIndexInstance.equivValidRaw.symm_apply_apply I)

open Primrec in
theorem primrec_mdDecode : Primrec mdDecode := by
  have hv : PrimrecPred fun r : RawMDTable => IsValidRawIndex r.1 ∧ mdTable r.1 = r :=
    (primrecPred_isValidRawIndex.comp fst).and (Primrec.eq.comp (primrec_mdTable.comp fst) Primrec.id)
  rw [← Primrec.encode_iff]
  refine (Primrec.encode.comp (Primrec.ite hv (option_some.comp fst) (const none))).of_eq fun r => ?_
  unfold mdDecode
  split_ifs with h
  · rw [Encodable.encode_some, Encodable.encode_some]
    exact congrArg Nat.succ (congrArg Encodable.encode (IndexInstance.toRaw_ofValidRaw ⟨r.1, h.1⟩).symm)
  · rfl

def mdRawArcCount (r : RawIndex) : ℕ :=
  (r.2.map fun b => if b then 1 else 0).sum

open Primrec in
theorem primrec_mdRawArcCount : Primrec mdRawArcCount := by
  have h : Primrec (fun r : RawIndex => r.2.map fun b => if b then 1 else 0) :=
    list_map snd (Primrec.ite (Primrec.eq.comp snd (const true)) (const 1) (const 0)).to₂
  have ha : Primrec₂ (fun (_ : RawIndex) (p : ℕ × ℕ) => p.1 + p.2) :=
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (list_foldr h (const 0) ha).of_eq fun _ => List.sum_eq_foldr.symm

theorem mdRawArcCount_toRaw (G : IndexInstance v) :
    mdRawArcCount G.toRaw = mdArcCount G := by
  unfold mdRawArcCount IndexInstance.toRaw mdArcCount MDArc
  rw [List.map_ofFn, List.sum_ofFn, ← Equiv.sum_comp (finProdFinEquiv (m := v) (n := v)),
    Fintype.sum_prod_type, Fintype.card_sigma]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, decide_eq_true_eq, Fintype.card_coe]
  simp

/-- The threshold is an integer. The shift is computed from the actual
printed graph, including for matroids with an empty reduced core. -/
def rawMatroidToMD (r : RawMatroid) : RawMDTable × ℕ :=
  let p := rawMatroidToRawIndex r
  (mdTable p.1, p.2 + mdRawArcCount p.1)

theorem primrec_indexQueryToMD : Primrec (fun p : RawIndex × ℕ =>
    (mdTable p.1, p.2 + mdRawArcCount p.1)) :=
  (primrec_mdTable.comp Primrec.fst).pair
    (Primrec.nat_add.comp Primrec.snd (primrec_mdRawArcCount.comp Primrec.fst))

theorem primrec_rawMatroidToMD : Primrec rawMatroidToMD :=
  primrec_indexQueryToMD.comp primrec_rawMatroidToRawIndex

theorem computable_rawMatroidToMD : Computable rawMatroidToMD :=
  primrec_rawMatroidToMD.to_comp

/-- Unconditional promise-preserving reduction, on *all* finite rank tables.
The same compiled query works for either error convention. -/
theorem md_threshold_reduction (M : FiniteMatroid m) :
    ∃ (v : ℕ) (G : IndexInstance v) (k : ℕ), 0 < v ∧ 0 < k ∧
      rawMatroidToMD M.toRaw = (mdTable G.toRaw, k) ∧
      ∀ z, (k : ℝ) ≤ mdSumRate G z ∧ (mdSumRate G z = (k : ℝ) ↔ AlmostEntropic M) := by
  obtain ⟨v, G, hv, hk, hg, hle, _, hiff, _⟩ := rawMatroidToRawIndex_spec M
  refine ⟨v, G, (rawMatroidToRawIndex M.toRaw).2 + mdArcCount G, hv,
    Nat.add_pos_left hk _, ?_, fun z => ?_⟩
  · simp only [rawMatroidToMD, hg, mdRawArcCount_toRaw]
  · rw [Nat.cast_add, md_sumRate_eq, add_left_inj]
    exact ⟨add_le_add_left hle _, hiff⟩

/-- Exact threshold as a language of finite inputs. A yes-instance must
encode the prescribed source law and the least asymptotically achievable
sum, not necessarily a sum attained by any one finite code. -/
def MDThreshold (z : Bool) (q : RawMDTable × ℕ) : Prop :=
  0 < q.2 ∧ ∃ I : AnyIndexInstance, mdTable I.toRaw = q.1 ∧
    IsLeast {R | MDSumAchievable I.2 z R} (q.2 : ℝ)

theorem md_threshold_iff (G : IndexInstance v) (z : Bool) {k : ℕ} (hk : 0 < k) :
    MDThreshold z (mdTable G.toRaw, k) ↔ mdSumRate G z = (k : ℝ) := by
  constructor
  · rintro ⟨_, I, h, hmin⟩
    have hraw : I.toRaw = G.toRaw := congrArg Prod.fst h
    have hI : I = (⟨v, G⟩ : AnyIndexInstance) :=
      AnyIndexInstance.equivValidRaw.injective (Subtype.ext hraw)
    subst I
    exact (md_sumRate_isLeast G z).unique hmin
  · intro h
    refine ⟨hk, ⟨v, G⟩, rfl, ?_⟩
    simpa only [h] using md_sumRate_isLeast G z

/-- Under the lower promise, the exact endpoint is equivalent to a family
of finite code tests, not to one perfect block at the target. -/
theorem md_threshold_iff_finite_codes (G : IndexInstance v) (z : Bool) {k : ℕ}
    (hk : 0 < k) (hp : (k : ℝ) ≤ mdSumRate G z) :
    MDThreshold z (mdTable G.toRaw, k) ↔ ∀ p : ℕ, ∃ (t b : ℕ) (l : MDArc G → ℕ)
      (C : PureMultipleDescriptions G t b l), C.ThresholdWitness z k p := by
  rw [md_threshold_iff G z hk, ← md_sumAchievable_nat_iff, md_sumAchievable_iff,
    ← md_sumRate_eq G z]
  exact ⟨Eq.le, fun h => le_antisymm h hp⟩

/-! ## Uniform integer witnesses on rational tables -/

/-- A strict upper bound `k / d` on the operational sum has a finite
storage certificate. Subtraction saturates at zero below the arc cost. -/
def MDStorageWitness (I : AnyIndexInstance) (k d t : ℕ) : Prop :=
  0 < t ∧ 2 ^ (t * I.1 * d) < storageMax I.2 t ^ d * 2 ^ (t * (k - mdRawArcCount I.toRaw * d))

instance (I : AnyIndexInstance) (k d t : ℕ) : Decidable (MDStorageWitness I k d t) := by
  unfold MDStorageWitness
  infer_instance

theorem md_sumRate_lt_iff (I : AnyIndexInstance) (z : Bool) (k d : ℕ) (hd : 0 < d) :
    mdSumRate I.2 z < (k : ℝ) / d ↔ ∃ t, MDStorageWitness I k d t := by
  unfold MDStorageWitness
  rw [← sub_asymptoticStorageRate_lt_iff I.2 _ d hd, md_sumRate_eq,
    broadcastRate_eq_sub_storageRate, AnyIndexInstance.toRaw, mdRawArcCount_toRaw]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases le_total (mdArcCount I.2 * d) k with h | h
  · rw [Nat.cast_sub h, Nat.cast_mul, lt_div_iff₀ hd', lt_div_iff₀ hd', add_mul, lt_sub_iff_add_lt]
  · have ha : (k : ℝ) / d ≤ mdArcCount I.2 :=
      (div_le_iff₀ hd').mpr (by exact_mod_cast h)
    have h0 := sub_nonneg.mpr (asymptoticStorageRate_le_card I.2)
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]
    exact iff_of_false (not_lt.mpr (ha.trans (le_add_of_nonneg_left h0))) (not_lt.mpr h0)

open Primrec in
private theorem primrec_mdStorageWitness {α : Type} [Primcodable α] {I : α → AnyIndexInstance}
    {k d t : α → ℕ} (hI : Primrec I) (hk : Primrec k) (hd : Primrec d) (ht : Primrec t) :
    PrimrecPred (fun x => MDStorageWitness (I x) (k x) (d x) (t x)) := by
  have hr := AnyIndexInstance.primrec_toRaw.comp hI
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hb := nat_sub.comp hk (nat_mul.comp (primrec_mdRawArcCount.comp hr) hd)
  exact (nat_lt.comp (const 0) ht).and (nat_lt.comp
    (hp.comp (const 2) (nat_mul.comp (nat_mul.comp ht (fst.comp hr)) hd))
    (nat_mul.comp (hp.comp (primrec_storageMax.comp hI ht) hd)
      (hp.comp (const 2) (nat_mul.comp ht hb))))

/-- At precision `n`, rule out a strict improvement at width `n` and
certify a strict upper bound `k + 1/(n+1)` at some width `t`. Requiring
all `n` checks both inequalities. Reject malformed graphs and laws. -/
def mdThresholdTest (q : RawMDTable × ℕ) (n t : ℕ) : Bool :=
  ((mdDecode q.1).map fun I =>
    decide (0 < q.2 ∧ ¬ MDStorageWitness I q.2 1 n ∧
      MDStorageWitness I (q.2 * (n + 1) + 1) (n + 1) t)).getD false

open Primrec in
theorem primrec_mdThresholdTest :
    Primrec (fun x : ((RawMDTable × ℕ) × ℕ) × ℕ => mdThresholdTest x.1.1 x.1.2 x.2) := by
  let X := ((RawMDTable × ℕ) × ℕ) × ℕ
  have hq : Primrec (fun x : X => x.1.1) := fst.comp fst
  have hI := primrec_mdDecode.comp (fst.comp hq)
  have hk : Primrec (fun x : X × AnyIndexInstance => x.1.1.1.2) := snd.comp (hq.comp fst)
  have hn : Primrec (fun x : X × AnyIndexInstance => x.1.1.2) := snd.comp (fst.comp fst)
  have hd := nat_add.comp hn (const 1)
  have hp := (nat_lt.comp (const 0) hk).and ((primrec_mdStorageWitness snd hk (const 1) hn).not.and
    (primrec_mdStorageWitness snd (nat_add.comp (nat_mul.comp hk hd) (const 1)) hd (snd.comp fst)))
  exact option_getD.comp (hI.option_map hp.decide.to₂) (const false)

open Filter in
theorem md_threshold_iff_test (q : RawMDTable × ℕ) (z : Bool) :
    MDThreshold z q ↔ ∀ n, ∃ t, mdThresholdTest q n t = true := by
  have upper (I : AnyIndexInstance) (n : ℕ) :
      (∃ t, MDStorageWitness I (q.2 * (n + 1) + 1) (n + 1) t) ↔
        mdSumRate I.2 z < q.2 + 1 / ((n : ℝ) + 1) := by
    rw [← md_sumRate_lt_iff I z _ _ (Nat.succ_pos n)]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · rintro ⟨hk, I, hI, hmin⟩ n
    have hdec := (mdDecode_eq_some q.1 I).mpr hI
    have hr := (md_sumRate_isLeast I.2 z).unique hmin
    have hno : ¬ ∃ u, MDStorageWitness I q.2 1 u := by
      rw [← md_sumRate_lt_iff I z _ _ Nat.one_pos, hr]
      simp
    obtain ⟨t, ht⟩ := (upper I n).mpr (hr.trans_lt (lt_add_of_pos_right _ (by positivity)))
    refine ⟨t, ?_⟩
    simp only [mdThresholdTest, hdec, Option.map_some, Option.getD_some, decide_eq_true_eq]
    exact ⟨hk, fun h => hno ⟨n, h⟩, ht⟩
  · intro h
    unfold mdThresholdTest at h
    cases he : mdDecode q.1 with
    | none => simp [he] at h
    | some I =>
      simp only [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      obtain ⟨_, hk, _⟩ := h 0
      have hlo : (q.2 : ℝ) ≤ mdSumRate I.2 z := by
        by_contra! hlt
        obtain ⟨n, hn⟩ := (md_sumRate_lt_iff I z q.2 1 Nat.one_pos).mp (by simpa using hlt)
        obtain ⟨_, _, hno, _⟩ := h n
        exact hno hn
      have hhi : mdSumRate I.2 z ≤ (q.2 : ℝ) := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
        obtain ⟨t, _, _, ht⟩ := h n
        exact ((upper I n).mp ⟨t, ht⟩).le.trans (add_le_add le_rfl hn.le)
      refine ⟨hk, I, (mdDecode_eq_some _ _).mp he, ?_⟩
      rw [← le_antisymm hhi hlo]
      exact md_sumRate_isLeast I.2 z

/-- One program for both error conventions. Equality means termination
at every precision, not just at one precision chosen by the program. -/
theorem md_threshold_search_program :
    ∃ c : Nat.Partrec.Code, ∀ (q : RawMDTable × ℕ) (z : Bool),
      MDThreshold z q ↔ ∀ n : ℕ, (c.eval (Encodable.encode (q, n))).Dom := by
  let test : (RawMDTable × ℕ) × ℕ → ℕ →. Bool :=
    fun p t => Part.some (mdThresholdTest p.1 p.2 t)
  have hp : Partrec₂ test := primrec_mdThresholdTest.to_comp.partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.rfind hp)
  refine ⟨c, fun q z => (md_threshold_iff_test q z).trans (forall_congr' fun n => ?_)⟩
  have he : c.eval (Encodable.encode (q, n)) = Nat.rfind (test (q, n)) := by
    simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some]
    exact Part.map_id' (fun _ => rfl) _
  rw [he, Nat.rfind_dom]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, Part.mem_some_iff.mpr ht.symm, fun _ => trivial⟩,
    fun ⟨t, ht, _⟩ => ⟨t, (Part.mem_some_iff.mp ht).symm⟩⟩

/-! ## Reduction from almost-entropic recognition -/

theorem rawMatroidToMD_spec (M : FiniteMatroid m) (z : Bool) :
    MDThreshold z (rawMatroidToMD M.toRaw) ↔ AlmostEntropic M := by
  obtain ⟨v, G, k, _, hk, hq, hG⟩ := md_threshold_reduction M
  rw [hq, md_threshold_iff G z hk, (hG z).2]

/-- No undecidability hypothesis: the same map of finite rational tables
reduces almost-entropic recognition to either operational threshold. -/
theorem md_threshold_manyOne (z : Bool) :
    (fun M : AnyFiniteMatroid => AlmostEntropic M.2) ≤₀ MDThreshold z :=
  ⟨_, computable_rawMatroidToMD.comp AnyFiniteMatroid.primrec_toRaw.to_comp,
    fun M => (rawMatroidToMD_spec M.2 z).symm⟩

private theorem md_query_program {f : RawMatroid → RawMDTable × ℕ} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ r : RawMatroid, c.eval (Encodable.encode r) =
      Part.some (Encodable.encode (f r)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨c, fun r => ?_⟩
  simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some]

/-- One machine prints the same rational instance and promised threshold
for exact blocks, vanishing block error and vanishing bit distortion. -/
theorem md_threshold_compiler :
    ∃ c : Nat.Partrec.Code, ∀ {m : ℕ} (M : FiniteMatroid m),
      ∃ (v : ℕ) (G : IndexInstance v) (k : ℕ), 0 < v ∧ 0 < k ∧
        Encodable.encode (mdTable G.toRaw, k) ∈ c.eval (Encodable.encode M.toRaw) ∧
        (∀ z, (k : ℝ) ≤ mdSumRate G z ∧ (mdSumRate G z = (k : ℝ) ↔ AlmostEntropic M)) ∧
        (k : ℝ) ≤ mdZeroDistortionSumRate G ∧
        (mdZeroDistortionSumRate G = (k : ℝ) ↔ AlmostEntropic M) := by
  obtain ⟨c, hc⟩ := md_query_program computable_rawMatroidToMD
  refine ⟨c, fun {m} M => ?_⟩
  obtain ⟨v, G, k, hv, hk, hq, hG⟩ := md_threshold_reduction M
  refine ⟨v, G, k, hv, hk, ?_, hG, ?_⟩
  · rw [hc, hq]
    exact Part.mem_some _
  · simpa only [md_zeroDistortion_sumRate_eq, md_sumRate_eq] using hG false

/-- A partial machine need only halt on valid tables and promised positive
integer lower bounds. Its answer is an encoded Boolean. -/
def MDSolvesThreshold (z : Bool) (d : RawMDTable × ℕ →. ℕ) : Prop :=
  ∀ {v : ℕ} (G : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) ≤ mdSumRate G z →
    ∃ y : Bool, Encodable.encode y ∈ d (mdTable G.toRaw, k) ∧
      (y = true ↔ mdSumRate G z = (k : ℝ))

theorem MDSolvesThreshold.matroid {z : Bool} {d : RawMDTable × ℕ →. ℕ}
    (hs : MDSolvesThreshold z d) (M : FiniteMatroid m) :
    ∃ y : Bool, Encodable.encode y ∈ d (rawMatroidToMD M.toRaw) ∧
      (y = true ↔ AlmostEntropic M) := by
  obtain ⟨v, G, k, _, hk, hq, hG⟩ := md_threshold_reduction M
  obtain ⟨y, hy, he⟩ := hs G k hk (hG z).1
  rw [hq]
  exact ⟨y, hy, he.trans (hG z).2⟩

private theorem md_precompose {f : RawMatroid → RawMDTable × ℕ} (hf : Computable f) :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (c : Nat.Partrec.Code) (r : RawMatroid), (F c).eval (Encodable.encode r) =
        c.eval (Encodable.encode (f r)) := by
  obtain ⟨p, hp⟩ := md_query_program hf
  refine ⟨fun c => c.comp p, Nat.Partrec.Code.primrec₂_comp.comp Primrec.id (Primrec.const p),
    fun c r => ?_⟩
  change (p.eval (Encodable.encode r)).bind c.eval = _
  rw [hp]
  exact Part.bind_some _ _

/-- Uniform program transformation: prepend the same table compiler to
any proposed MD solver. There is no requirement on malformed inputs. -/
theorem md_program_reduction :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (z : Bool) (c : Nat.Partrec.Code),
        MDSolvesThreshold z (fun q => c.eval (Encodable.encode q)) →
        ∀ {m : ℕ} (M : FiniteMatroid m), ∃ y : Bool,
          Encodable.encode y ∈ (F c).eval (Encodable.encode M.toRaw) ∧
          (y = true ↔ AlmostEntropic M) := by
  obtain ⟨F, hF, he⟩ := md_precompose computable_rawMatroidToMD
  refine ⟨F, hF, fun z c hs _ M => ?_⟩
  rw [he]
  exact hs.matroid M

/-- The reduction preserves halting itself. A recognizer need not return
a Boolean or satisfy any condition outside the promised rational inputs. -/
theorem md_semidecision_reduction :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (z : Bool) (c : Nat.Partrec.Code),
        (∀ {v : ℕ} (G : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) ≤ mdSumRate G z →
          ((c.eval (Encodable.encode (mdTable G.toRaw, k))).Dom ↔ mdSumRate G z = (k : ℝ))) →
        ∀ {m : ℕ} (M : FiniteMatroid m),
          ((F c).eval (Encodable.encode M.toRaw)).Dom ↔ AlmostEntropic M := by
  obtain ⟨F, hF, he⟩ := md_precompose computable_rawMatroidToMD
  refine ⟨F, hF, fun z c hs _ M => ?_⟩
  obtain ⟨v, G, k, _, hk, hq, hG⟩ := md_threshold_reduction M
  rw [he, hq, hs G k hk (hG z).1, (hG z).2]

theorem md_decider_to_almostEntropic {z : Bool} {d : RawMDTable × ℕ →. ℕ}
    (hd : Partrec d) (hs : MDSolvesThreshold z d) :
    ComputablePred (fun M : AnyFiniteMatroid => AlmostEntropic M.2) := by
  choose f hf hiff using fun M : AnyFiniteMatroid => hs.matroid M.2
  have hp := hd.comp (computable_rawMatroidToMD.comp AnyFiniteMatroid.primrec_toRaw.to_comp)
  exact ComputablePred.computable_iff.mpr ⟨f, Computable.encode_iff.mp (hp.of_eq_tot hf),
    funext fun M => propext (hiff M).symm⟩

/-- The two promise problems have exactly the same decidability status.
In the reverse direction a threshold at most the arc count is strictly
too small on any nonempty graph. Never query index coding at zero. -/
theorem md_promise_threshold_undecidable_iff_index (z : Bool) :
    (¬ ∃ d, Partrec d ∧ MDSolvesThreshold z d) ↔ IndexThresholdUndecidable := by
  constructor
  · intro h
    rintro ⟨d, hd, hs⟩
    let f (q : RawMDTable × ℕ) :=
      if mdRawArcCount q.1.1 < q.2 then d q.1.1 (q.2 - mdRawArcCount q.1.1) else false
    have hg : Primrec (fun q : RawMDTable × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have ha := primrec_mdRawArcCount.comp hg
    have hf : Computable f := by
      simpa only [f, Bool.cond_decide] using
        (Primrec.nat_lt.comp ha Primrec.snd).decide.to_comp.cond
          (hd.comp hg.to_comp (Primrec.nat_sub.comp Primrec.snd ha).to_comp)
          (Computable.const false)
    apply h
    refine ⟨_, (Computable.encode.comp hf).partrec, fun {v} G k hk hp =>
      ⟨_, Part.mem_some _, ?_⟩⟩
    rw [md_sumRate_eq] at hp ⊢
    simp only [f, mdTable, mdRawArcCount_toRaw]
    split_ifs with hlt
    · rw [hs G _ (Nat.sub_pos_of_lt hlt) (by rw [Nat.cast_sub hlt.le]; linarith),
        Nat.cast_sub hlt.le]
      constructor <;> intro he <;> linarith
    · have hv : 0 < v := by
        by_contra! h0
        obtain rfl := Nat.eq_zero_of_le_zero h0
        simp [mdArcCount, MDArc, hk] at hlt
      have hle : (k : ℝ) ≤ mdArcCount G := Nat.cast_le.mpr (le_of_not_gt hlt)
      exact iff_of_false (by decide) (by linarith [broadcastRate_ge_one G hv])
  · intro h
    rintro ⟨d, hd, hs⟩
    have hb : Partrec₂ (fun (_ : RawIndex × ℕ) (n : ℕ) =>
        (Encodable.decode (α := Bool) n : Part Bool)) :=
      (Computable.decode.comp Computable.snd).ofOption.to₂
    apply indexThresholdUndecidable_iff_promise.mp h
    refine ⟨_, ((hd.comp primrec_indexQueryToMD.to_comp).bind hb).to₂, fun G k hk hp => ?_⟩
    obtain ⟨y, hy, he⟩ := hs G (k + mdArcCount G) (Nat.add_pos_left hk _)
      (by rw [md_sumRate_eq, Nat.cast_add]; exact add_le_add_left hp _)
    refine ⟨y, Part.mem_bind_iff.mpr ⟨Encodable.encode y, ?_, by simp⟩, ?_⟩
    · simpa only [mdRawArcCount_toRaw] using hy
    · rwa [md_sumRate_eq, Nat.cast_add, add_left_inj] at he

theorem md_no_threshold_program_iff_index (z : Bool) :
    (¬ ∃ c : Nat.Partrec.Code, MDSolvesThreshold z (fun q => c.eval (Encodable.encode q))) ↔
      IndexThresholdUndecidable := by
  rw [← md_promise_threshold_undecidable_iff_index z]
  apply not_congr
  constructor
  · rintro ⟨c, hs⟩
    exact ⟨_, Nat.Partrec.Code.eval_part.comp (Computable.const c) Computable.encode, hs⟩
  · rintro ⟨d, hd, hs⟩
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hd
    have he : (fun q => c.eval (Encodable.encode q)) = d := by
      funext q
      simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some]
      exact Part.map_id' (fun _ => rfl) (d q)
    exact ⟨c, he.symm ▸ hs⟩

theorem md_zeroDistortion_no_threshold_program_iff_index :
    (¬ ∃ c : Nat.Partrec.Code, ∀ {v : ℕ} (G : IndexInstance v) (k : ℕ),
      0 < k → (k : ℝ) ≤ mdZeroDistortionSumRate G →
      ∃ y : Bool, Encodable.encode y ∈ c.eval (Encodable.encode (mdTable G.toRaw, k)) ∧
        (y = true ↔ mdZeroDistortionSumRate G = (k : ℝ))) ↔ IndexThresholdUndecidable := by
  simpa only [MDSolvesThreshold, md_sumRate_eq, md_zeroDistortion_sumRate_eq] using
    md_no_threshold_program_iff_index false

/-- The undecidability premise is about matroids only; it is not used in
the rate identities or the effective reduction above. -/
theorem md_promise_threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) (z : Bool) :
    ¬ ∃ d, Partrec d ∧ MDSolvesThreshold z d := by
  rintro ⟨d, hd, hs⟩
  exact almostEntropicUndecidable_iff.mp hAE (md_decider_to_almostEntropic hd hs)

theorem md_no_threshold_program (hAE : AlmostEntropicUndecidable) (z : Bool) :
    ¬ ∃ c : Nat.Partrec.Code, MDSolvesThreshold z (fun q => c.eval (Encodable.encode q)) :=
  (md_no_threshold_program_iff_index z).mpr (threshold_undecidable_of_almostEntropicUndecidable hAE)

theorem md_threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) (z : Bool) :
    ¬ ∃ d : RawMDTable × ℕ → Bool, Computable d ∧
      ∀ {v : ℕ} (G : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) ≤ mdSumRate G z →
        (d (mdTable G.toRaw, k) = true ↔ mdSumRate G z = (k : ℝ)) := by
  rintro ⟨d, hd, hs⟩
  exact md_promise_threshold_undecidable_of_almostEntropicUndecidable hAE z
    ⟨_, (Computable.encode.comp hd).partrec,
      fun G k hk hp => ⟨_, Part.mem_some _, hs G k hk hp⟩⟩

/-! ## Sanity checks -/

/-- A single fair source bit, no arcs: exactly one common bit is needed. -/
theorem md_trivialIndex (z : Bool) : mdSumRate trivialIndex z = 1 := by
  rw [md_sumRate_eq, broadcastRate_trivialIndex]
  simp [mdArcCount, MDArc, trivialIndex]

/-- One-bit witness, an overestimate, an invalid law and a forbidden self-loop. -/
theorem md_threshold_test_toy :
    mdThresholdTest (((1, [false]), [(1, 2), (1, 2)]), 1) 1 1 = true ∧
    mdThresholdTest (((1, [false]), [(1, 2), (1, 2)]), 2) 1 1 = false ∧
    mdThresholdTest (((1, [false]), [(1, 2), (1, 3)]), 1) 1 1 = false ∧
    mdThresholdTest (((1, [true]), [(1, 2), (1, 2)]), 1) 1 1 = false := by decide

/-- Two opposite arcs. The common description is the difference of the
two words; each of the other two descriptions carries one raw word. -/
def mdExchange : IndexInstance 2 where
  side i := univ.erase i
  no_self _ := notMem_erase _ _

def mdExchangeIndexCode (t : ℕ) : IndexCode mdExchange t t where
  enc x := x 0 - x 1
  dec i u w := if h : i = 0 then u + w ⟨1, by subst i; decide⟩
    else w ⟨0, by simp [mdExchange, Ne.symm h]⟩ - u

theorem md_exchange (z : Bool) :
    (∀ t x, (PureMultipleDescriptions.ofIndex (mdExchangeIndexCode t)).Success x) ∧
      mdSumRate mdExchange z = 3 := by
  have hs (t : ℕ) (x : Tuples 2 t) : (mdExchangeIndexCode t).Success x := by
    intro i
    fin_cases i <;> simp [mdExchangeIndexCode]
  refine ⟨fun t x => (PureMultipleDescriptions.ofIndex_success _).mpr (hs t x), ?_⟩
  have ha : BroadcastAchievable mdExchange true 1 := by
    intro ε hε T
    refine ⟨T + 1, T + 1, by omega, by omega, ?_, mdExchangeIndexCode _, hs _⟩
    rw [div_self (by positivity)]
    exact le_add_of_nonneg_right hε.le
  have hb : BroadcastRate mdExchange = 1 :=
    le_antisymm ((broadcastRate_eq_sub_storageRate _).trans_le ha.converse)
      (broadcastRate_ge_one _ (by decide))
  have hc : mdArcCount mdExchange = 2 := by
    simp [mdArcCount, MDArc, mdExchange, Fintype.card_sigma]
  rw [md_sumRate_eq, hb, hc]
  norm_num

/-- On the literal exchange table, 3 is a yes-instance and 2 is a
promised no-instance under either error convention. -/
theorem md_exchange_threshold (z : Bool) (k : ℕ) :
    MDThreshold z (((2, [false, true, true, false]), List.replicate 4 (1, 4)), k) ↔ k = 3 := by
  have htab : mdTable mdExchange.toRaw =
      ((2, [false, true, true, false]), List.replicate 4 (1, 4)) := by decide
  rw [← htab]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [MDThreshold]
  · rw [md_threshold_iff mdExchange z hk, (md_exchange z).2, eq_comm]
    norm_cast

/-! ## Total reduction on raw rank tables -/

def AlmostEntropicRankTable (r : RawMatroid) : Prop :=
  ∃ M : FiniteMatroid r.1, M.toRaw = r ∧ AlmostEntropic M

/-- Invalid tables are negative inputs. Send them to a valid, promised
negative instance rather than relying on a solver's off-promise behavior. -/
def mdCheckedQuery (r : RawMatroid) : RawMDTable × ℕ :=
  if IsValidRawMatroid r then rawMatroidToMD r else (mdTable mdExchange.toRaw, 2)

theorem primrec_mdCheckedQuery : Primrec mdCheckedQuery :=
  Primrec.ite primrecPred_isValidRawMatroid primrec_rawMatroidToMD (Primrec.const _)

theorem md_checked_query_spec (r : RawMatroid) :
    ∃ (v : ℕ) (G : IndexInstance v) (k : ℕ), 0 < v ∧ 0 < k ∧
      mdCheckedQuery r = (mdTable G.toRaw, k) ∧
      ∀ z, (k : ℝ) ≤ mdSumRate G z ∧ (mdSumRate G z = (k : ℝ) ↔ AlmostEntropicRankTable r) := by
  unfold mdCheckedQuery
  split_ifs with h
  · obtain ⟨M, he⟩ := (isValidRawMatroid_iff r).mp h
    have ha : AlmostEntropicRankTable r ↔ AlmostEntropic M := by
      refine ⟨?_, fun hM => ⟨M, he, hM⟩⟩
      rintro ⟨N, hN, hA⟩
      obtain rfl := FiniteMatroid.toRaw_injective (hN.trans he.symm)
      exact hA
    obtain ⟨v, G, k, hv, hk, hq, hG⟩ := md_threshold_reduction M
    rw [he] at hq
    exact ⟨v, G, k, hv, hk, hq, fun z => ⟨(hG z).1, (hG z).2.trans ha.symm⟩⟩
  · have hno : ¬ AlmostEntropicRankTable r := by
      rintro ⟨M, he, _⟩
      exact h ((isValidRawMatroid_iff r).mpr ⟨M, he⟩)
    refine ⟨2, mdExchange, 2, by decide, by decide, rfl, fun z => ?_⟩
    rw [(md_exchange z).2]
    norm_num [hno]

theorem md_raw_threshold_manyOne (z : Bool) :
    AlmostEntropicRankTable ≤₀ MDThreshold z := by
  refine ⟨_, primrec_mdCheckedQuery.to_comp, fun r => ?_⟩
  obtain ⟨v, G, k, _, hk, hq, hG⟩ := md_checked_query_spec r
  rw [hq, md_threshold_iff G z hk, (hG z).2]

/-- Even a partial promise solver yields a machine deciding the entire
rank-table language, with a negative answer on every invalid table. -/
theorem md_raw_program_reduction :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (z : Bool) (c : Nat.Partrec.Code),
        MDSolvesThreshold z (fun q => c.eval (Encodable.encode q)) →
        ∀ r : RawMatroid, ∃ y : Bool,
          Encodable.encode y ∈ (F c).eval (Encodable.encode r) ∧
          (y = true ↔ AlmostEntropicRankTable r) := by
  obtain ⟨F, hF, he⟩ := md_precompose primrec_mdCheckedQuery.to_comp
  refine ⟨F, hF, fun z c hs r => ?_⟩
  obtain ⟨v, G, k, _, hk, hq, hG⟩ := md_checked_query_spec r
  obtain ⟨y, hy, hiff⟩ := hs G k hk (hG z).1
  rw [he, hq]
  exact ⟨y, hy, hiff.trans (hG z).2⟩

/-- One machine always prints a promised rational query. Its yes condition
uses only finite-block tests, at every precision, for either error rule. -/
theorem md_raw_threshold_compiler :
    ∃ c : Nat.Partrec.Code, ∀ r : RawMatroid,
      ∃ (v : ℕ) (G : IndexInstance v) (k : ℕ), 0 < v ∧ 0 < k ∧
        c.eval (Encodable.encode r) = Part.some (Encodable.encode (mdTable G.toRaw, k)) ∧
        ∀ z, (k : ℝ) ≤ mdSumRate G z ∧
          (AlmostEntropicRankTable r ↔ ∀ p : ℕ, ∃ (t b : ℕ) (l : MDArc G → ℕ)
            (C : PureMultipleDescriptions G t b l), C.ThresholdWitness z k p) := by
  obtain ⟨c, hc⟩ := md_query_program primrec_mdCheckedQuery.to_comp
  refine ⟨c, fun r => ?_⟩
  obtain ⟨v, G, k, hv, hk, hq, hG⟩ := md_checked_query_spec r
  refine ⟨v, G, k, hv, hk, by rw [hc, hq], fun z => ⟨(hG z).1, ?_⟩⟩
  rw [← md_threshold_iff_finite_codes G z hk (hG z).1, md_threshold_iff G z hk, (hG z).2]

end ExtraChannels

#print axioms ExtraChannels.PureMultipleDescriptions.avgError_eq_zero_iff
#print axioms ExtraChannels.PureMultipleDescriptions.success_converse
#print axioms ExtraChannels.PureMultipleDescriptions.zeroError_converse
#print axioms ExtraChannels.PureMultipleDescriptions.finite_converse
#print axioms ExtraChannels.md_sumAchievable_nat_iff
#print axioms ExtraChannels.md_sumAchievable_iff
#print axioms ExtraChannels.md_sumRate_eq
#print axioms ExtraChannels.md_sumRate_isLeast
#print axioms ExtraChannels.md_zeroError_sumRate_eq
#print axioms ExtraChannels.PureMultipleDescriptions.achievable_of_zeroError
#print axioms ExtraChannels.md_sumRate_isGLB_zeroError_blocks
#print axioms ExtraChannels.md_sumRate_eq_iff_almostEntropic
#print axioms ExtraChannels.md_circuit_threshold_all
#print axioms ExtraChannels.md_zeroError_circuitK_iff_index
#print axioms ExtraChannels.md_zeroDistortionAchievable_iff
#print axioms ExtraChannels.md_zeroDistortion_sumRate_eq
#print axioms ExtraChannels.md_zeroDistortion_sumRate_eq_iff_almostEntropic
#print axioms ExtraChannels.mdLetterProb_normalized
#print axioms ExtraChannels.PureMultipleDescriptions.avgError_eq_table
#print axioms ExtraChannels.PureMultipleDescriptions.distortion_eq_table
#print axioms ExtraChannels.mdDecode_eq_some
#print axioms ExtraChannels.primrec_mdDecode
#print axioms ExtraChannels.primrec_rawMatroidToMD
#print axioms ExtraChannels.computable_rawMatroidToMD
#print axioms ExtraChannels.md_threshold_reduction
#print axioms ExtraChannels.md_threshold_iff
#print axioms ExtraChannels.md_threshold_iff_finite_codes
#print axioms ExtraChannels.md_sumRate_lt_iff
#print axioms ExtraChannels.primrec_mdThresholdTest
#print axioms ExtraChannels.md_threshold_iff_test
#print axioms ExtraChannels.md_threshold_search_program
#print axioms ExtraChannels.rawMatroidToMD_spec
#print axioms ExtraChannels.md_threshold_manyOne
#print axioms ExtraChannels.md_threshold_compiler
#print axioms ExtraChannels.md_program_reduction
#print axioms ExtraChannels.md_semidecision_reduction
#print axioms ExtraChannels.md_decider_to_almostEntropic
#print axioms ExtraChannels.md_promise_threshold_undecidable_iff_index
#print axioms ExtraChannels.md_no_threshold_program_iff_index
#print axioms ExtraChannels.md_zeroDistortion_no_threshold_program_iff_index
#print axioms ExtraChannels.md_promise_threshold_undecidable_of_almostEntropicUndecidable
#print axioms ExtraChannels.md_no_threshold_program
#print axioms ExtraChannels.md_threshold_undecidable_of_almostEntropicUndecidable
#print axioms ExtraChannels.md_trivialIndex
#print axioms ExtraChannels.md_threshold_test_toy
#print axioms ExtraChannels.md_exchange
#print axioms ExtraChannels.md_exchange_threshold
#print axioms ExtraChannels.primrec_mdCheckedQuery
#print axioms ExtraChannels.md_checked_query_spec
#print axioms ExtraChannels.md_raw_threshold_manyOne
#print axioms ExtraChannels.md_raw_program_reduction
#print axioms ExtraChannels.md_raw_threshold_compiler
