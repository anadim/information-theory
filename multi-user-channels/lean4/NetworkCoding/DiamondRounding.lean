module

public import NetworkCoding.BroadcastLowerCert
public import NetworkCoding.DiamondSaturation

@[expose] public section

/-!
# Strictly positive dyadic first hops

Round each row up on a slightly contracted scale. The resulting law dominates
the original one on every word, up to an exponential factor. In the forward
direction charge that factor to the surprise of each selected relay index.
In reverse charge it to the exponentially small probability of a list miss.
No bound uniform in the blocklength on the total variation of the two word
laws is needed.
-/

namespace NetworkCoding.Diamond

open K2 Finset Real

/-- Both marginal tables have strictly positive entries on one dyadic mesh. -/
def PositiveDyadic (W : RationalDMBC) : Prop :=
  ∃ k : ℕ, (∀ x y, ∃ m : ℕ, 0 < m ∧ W.W_Y x y = (m : ℚ) / 2^k) ∧
    (∀ x z, ∃ m : ℕ, 0 < m ∧ W.W_Z x z = (m : ℚ) / 2^k)

namespace Rounding

variable {b m : ℕ}

def base (m : ℕ) (p : Fin b → ℚ) (i : Fin b) :=
  ⌊((m - b : ℕ) : ℚ) * p i⌋₊ + 1

def units (m : ℕ) (p : Fin b → ℚ) (i : Fin b) :=
  base m p i + if i.val = 0 then m - ∑ j, base m p j else 0

private lemma units_pos (m : ℕ) (p : Fin b → ℚ) (i : Fin b) : 0 < units m p i :=
  Nat.add_pos_left (Nat.succ_pos _) _

lemma sum_units (hb : 0 < b) (hm : b ≤ m) (p : Fin b → ℚ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∑ i, (units m p i : ℚ) / m = 1 := by
  have hf := sum_le_sum (s := univ) fun i _ =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg (m-b)) (hp i))
  rw [← Nat.cast_sum, ← mul_sum, hs, mul_one, Nat.cast_le] at hf
  have h : ∑ i, base m p i ≤ m := by
    simp only [base, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  have h0 (i : Fin b) : i.val = 0 ↔ i = ⟨0, hb⟩ := by rw [Fin.ext_iff]
  rw [← sum_div, ← Nat.cast_sum]
  simp only [units, sum_add_distrib, h0, sum_ite_eq', mem_univ, ite_true,
    Nat.add_sub_of_le h]
  exact div_self (Nat.cast_ne_zero.mpr (hb.trans_le hm).ne')

def scale (W : RationalDMBC) (k : ℕ) := 2 ^ (width W + k)

lemma width_le (W : RationalDMBC) (k : ℕ) : width W ≤ scale W k :=
  (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le

open BroadcastLowerCert in
private def rawBase (b m : ℕ) (table : List (ℕ × ℕ)) (x i : ℕ) :=
  let q := getPairD table (x * b + i)
  (m - b) * q.1 / q.2 + 1

open Primrec in
private lemma primrec_sum {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → ℕ}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec fun x => ∑ i ∈ range (k x), f x i := by
  refine (nat_rec' hk (const 0) (h := fun x t => t.2 + f x t.1)
    (nat_add.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂).of_eq fun x => ?_
  induction k x with
  | zero => simp
  | succ n ih => simp [sum_range_succ, ih]

open Primrec BroadcastLowerCert in
private lemma primrec_table {α : Type} [Primcodable α] {a b m : α → ℕ}
    {table : α → List (ℕ × ℕ)} (ha : Primrec a) (hb : Primrec b) (hm : Primrec m)
    (ht : Primrec table) (hm' : ∀ x, 0 < m x) (P : ∀ x, Fin (a x) → Fin (b x) → ℚ)
    (hp : ∀ x i j, 0 ≤ P x i j)
    (hP : ∀ x i j, getPairD (table x) (i.val * b x + j.val) = ratToPair (P x i j)) :
    Primrec fun x => List.ofFn (fun k : Fin (a x * b x) =>
      let ij := finProdFinEquiv.symm k
      ratToPair ((units (m x) (P x ij.1) ij.2 : ℚ) / m x)) := by
  have hx := nat_div.comp (snd (α := α) (β := ℕ)) (hb.comp fst)
  have hy := nat_mod.comp (snd (α := α) (β := ℕ)) (hb.comp fst)
  have hrow : Primrec₂ fun t : α × ℕ =>
      rawBase (b t.1) (m t.1) (table t.1) (t.2 / b t.1) := by
    have hi := nat_add.comp ((nat_mul.comp hx (hb.comp fst)).comp fst) snd
    have hq := primrec₂_getPairD.comp (ht.comp (fst.comp fst)) hi
    exact (succ.comp (nat_div.comp (nat_mul.comp
      ((nat_sub.comp hm hb).comp (fst.comp fst)) (fst.comp hq)) (snd.comp hq))).to₂
  have hs := primrec_sum (hb.comp fst) hrow
  have hr := Primrec.ite (Primrec.eq.comp hy (const 0)) (nat_sub.comp (hm.comp fst) hs) (const 0)
  have he := primrec_reduceFrac.comp ((nat_add.comp (hrow.comp .id hy) hr).pair (hm.comp fst))
  refine (list_map (list_range.comp (nat_mul.comp ha hb)) he.to₂).of_eq fun x => ?_
  apply List.ext_getElem (by simp)
  intro k _ hk
  rw [List.length_ofFn] at hk
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let ij := finProdFinEquiv.symm (⟨k,hk⟩ : Fin (a x * b x))
  let f := rawBase (b x) (m x) (table x) ij.1.val
  have hf (j : Fin (b x)) : f j.val = base (m x) (P x ij.1) j := by
    let q := nonnegRatPair (P x ij.1 j)
    simp only [f, rawBase, hP, base]
    change (m x - b x) * q.1 / q.2 + 1 = _
    rw [← Nat.floor_div_eq_div (K := ℚ), Nat.cast_mul, mul_div_assoc]
    rw [show (q.1 : ℚ) / q.2 = P x ij.1 j from nonnegRatPair_div (hp _ _ _)]
  change reduceFrac (f ij.2.val + (if ij.2.val = 0 then m x - ∑ j ∈ range (b x), f j else 0),
    m x) = ratToPair ((units (m x) (P x ij.1) ij.2 : ℚ) / m x)
  rw [← Fin.sum_univ_eq_sum_range, reduceFrac_eq_ratToPair _ _ (hm' x)]
  simp only [hf, units]

end Rounding

open Rounding

/-- Reserve one unit per output letter, round down the rest, and put any
unallocated units on the first letter. -/
def rounded (W : RationalDMBC) (k : ℕ) : RationalDMBC where
  a := W.a
  b := W.b
  c := W.c
  a_pos := W.a_pos
  b_pos := W.b_pos
  c_pos := W.c_pos
  W_Y x y := (units (scale W k) (W.W_Y x) y : ℚ) / scale W k
  W_Z x z := (units (scale W k) (W.W_Z x) z : ℚ) / scale W k
  W_Y_nonneg _ _ := by positivity
  W_Z_nonneg _ _ := by positivity
  W_Y_sum_one x := sum_units W.b_pos ((show W.b ≤ width W by unfold width; omega).trans
    (width_le W k)) (W.W_Y x) (W.W_Y_nonneg x) (W.W_Y_sum_one x)
  W_Z_sum_one x := sum_units W.c_pos ((show W.c ≤ width W by unfold width; omega).trans
    (width_le W k)) (W.W_Z x) (W.W_Z_nonneg x) (W.W_Z_sum_one x)

theorem rounded_positiveDyadic (W : RationalDMBC) (k : ℕ) : PositiveDyadic (rounded W k) := by
  refine ⟨width W + k, fun x y => ⟨_, units_pos (scale W k) (W.W_Y x) y, ?_⟩,
    fun x z => ⟨_, units_pos (scale W k) (W.W_Z x) z, ?_⟩⟩ <;>
    simp only [rounded, scale, Nat.cast_pow, Nat.cast_ofNat]

open Primrec in
theorem computable_rounded : Computable₂ rounded := by
  refine ((RationalDMBC.computable_iff (fun t : RationalDMBC × ℕ => rounded t.1 t.2)).mpr ?_).to₂
  have hw : Primrec (fun t : RationalDMBC × ℕ => t.1.toRaw) :=
    RationalDMBC.primrec_toRaw.comp fst
  have ha := fst.comp hw
  have hb := fst.comp (snd.comp hw)
  have hc := fst.comp (snd.comp (snd.comp hw))
  have ht := snd.comp (snd.comp (snd.comp hw))
  have hm : Primrec (fun t : RationalDMBC × ℕ => scale t.1 t.2) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2)
      (nat_add.comp (succ.comp (nat_add.comp hb hc)) snd)
  have hm' (t : RationalDMBC × ℕ) : 0 < scale t.1 t.2 := Nat.two_pow_pos _
  have hY := primrec_table ha hb hm (fst.comp ht) hm' (fun t => t.1.W_Y)
    (fun t => t.1.W_Y_nonneg) (fun t => BroadcastLowerCert.getPairD_toRaw_Y t.1)
  have hZ := primrec_table ha hc hm (snd.comp ht) hm' (fun t => t.1.W_Z)
    (fun t => t.1.W_Z_nonneg) (fun t => BroadcastLowerCert.getPairD_toRaw_Z t.1)
  exact (ha.pair (hb.pair (hc.pair (hY.pair hZ)))).to_comp

namespace Rounding

open K2.BoolAndTransfer (FinDist)

variable {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq J] {n : ℕ}

private lemma lower {b : ℕ} {W : RationalDMBC} {k : ℕ} {s : ℝ}
    (hb : b ≤ width W) (hs : s ≤ 1) (hk : 2 ≤ (2 : ℝ)^k * s)
    (p : Fin b → ℚ) (i : Fin b) (hp : 0 ≤ p i) :
    exp (-s) * (p i : ℝ) ≤ (((units (scale W k) p i : ℚ) / scale W k : ℚ) : ℝ) := by
  let m := scale W k
  have hm : 0 < m := Nat.two_pow_pos _
  have hbm : b ≤ m := hb.trans (width_le W k)
  have hsize : 2 * (b : ℝ) ≤ m * s := by
    have hw : (b : ℝ) ≤ 2 ^ width W := by exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    dsimp only [m, scale]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hk (by positivity))
  have hexp : exp (-s) * m ≤ ((m - b : ℕ) : ℝ) := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), Nat.cast_sub hbm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp s)
      (sub_nonneg.mpr (Nat.cast_le.mpr hbm)))
    linarith only [hsize, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hup : ((m-b : ℕ) : ℚ) * p i ≤ (units m p i : ℚ) := by
    refine (Nat.lt_floor_add_one _).le.trans ?_
    rw [units, Nat.cast_add, base, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (Nat.cast_pos.mpr hm),
    mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hexp (Rat.cast_nonneg.mpr hp)).trans (by exact_mod_cast hup)

private def Under (s : ℝ) (P U : Fin n → FinDist Y) : Prop :=
  ∀ i y, exp (-s) * (P i).p y ≤ (U i).p y

private lemma under_self {s : ℝ} (hs : 0 ≤ s) (P : Fin n → FinDist Y) : Under s P P :=
  fun i y => mul_le_of_le_one_left ((P i).nonneg y) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))

private lemma under_event {s : ℝ} {P U : Fin n → FinDist Y} (h : Under s P U)
    (f : Word Y n → J) (j : J) :
    exp (-(n * s)) * ((FinDist.pi P).map f).p j ≤ ((FinDist.pi U).map f).p j := by
  simp only [FinDist.map, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hm := prod_le_prod₀ (s := univ)
    (fun i _ => mul_nonneg (exp_pos (-s)).le ((P i).nonneg (v i))) (fun i _ => h i (v i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul,
    mul_neg] at hm
  exact hm

/-- A common upper law absorbs the likelihood loss on the source index
and the target miss event separately. It need not dominate in reverse. -/
private theorem transfer_reader [DecidableEq Y] {W : RationalDMBC} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hn : 4 / ε ≤ n * gap W α)
    (hc : Fintype.card Y ≤ width W) (f : Word Y n → J) :
    ∃ R : Reader (Word Y n) J, ∀ (P Q U : Fin n → FinDist Y) (j : J),
      Under (slack W α) P U → Under (slack W α) Q U →
      0 < ((FinDist.pi P).map f).p j →
      -log (((FinDist.pi P).map f).p j) ≤ 3 * (n * slack W α) →
      ((FinDist.pi Q).map (R.miss j (n * α))).p true ≤ ε / 2 := by
  have hw : (0 : ℝ) < width W := by unfold width; positivity
  obtain ⟨R, hr⟩ := reader_tail hα hw (Nat.cast_le.mpr hc) n f
  refine ⟨R, fun P Q U j hp hq hj he => ?_⟩
  have hs : (n : ℝ) * slack W α ≤ n * gap W α / 4 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)
  have hu := under_event hp f j
  have hpos := mul_pos (exp_pos (-(n * slack W α))) hj
  have hl := log_le_log hpos hu
  rw [log_mul (exp_pos _).ne' hj.ne', log_exp] at hl
  have hmiss := hr U j (hpos.trans_le hu)
    (show -log (((FinDist.pi U).map f).p j) ≤ n * gap W α by linarith only [hl, he, hs])
  calc
    _ ≤ exp (-(n * gap W α / 2)) := by
      apply (mul_le_mul_iff_right₀ (exp_pos (-(n * slack W α)))).mp
      rw [← exp_add]
      refine ((under_event hq _ _).trans hmiss).trans (exp_le_exp.mpr ?_)
      change -(n * gap W α) ≤ _
      linarith only [hs, mul_nonneg (Nat.cast_nonneg n) (gap_pos W hα).le]
    _ ≤ _ := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      rw [div_le_iff₀ hε] at hn
      linarith only [hn, mul_le_mul_of_nonneg_right (add_one_le_exp (n * gap W α / 2)) hε.le,
        hε]

end Rounding

/-- The same coordinate loss suffices in either direction, even for rows
that originally contained zero probabilities. -/
theorem rounded_near_broadcast (W : RationalDMBC) {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1) (hk : 2 ≤ (2 : ℝ)^k * slack W α)
    {c₁ c₂ : ℚ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    let V := rounded W k
    let R := (max 0 ((c₁ : ℝ) - 12 * α / log 2), max 0 ((c₂ : ℝ) - 12 * α / log 2))
    ((c₁ : ℝ) + c₂ ≤ DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) + slack W α →
      InCapacityRegion V R) ∧
    ((c₁ : ℝ) + c₂ ≤ DiamondCapacity (diamondOfDMBC V c₁ c₂ h₁ h₂) + slack W α →
      InCapacityRegion W R) := by
  intro V R
  have hs := (slack_pos W hα).le
  have hs' : slack W α ≤ 1 := (min_le_left _ _).trans hα'
  have hb : W.b ≤ width W := by unfold width; omega
  have hc : W.c ≤ width W := by unfold width; omega
  have dy {n : ℕ} (x : Word (Fin W.a) n) :
      Under (slack W α) (lawY W x) (lawY V x) :=
    fun i y => lower hb hs' hk (W.W_Y (x i)) y (W.W_Y_nonneg _ _)
  have dz {n : ℕ} (x : Word (Fin W.a) n) :
      Under (slack W α) (lawZ W x) (lawZ V x) :=
    fun i z => lower hc hs' hk (W.W_Z (x i)) z (W.W_Z_nonneg _ _)
  have hy : Fintype.card (Fin W.b) ≤ width W := by simpa using hb
  have hz : Fintype.card (Fin W.c) ≤ width W := by simpa using hc
  constructor
  · intro h
    refine near_broadcast_of_readers h₁ h₂ hα h ?_
    intro ε hε n M A B C hm ha hb he hn hg
    let K : Via V h₁ h₂ n M A B := ⟨C.enc, C.relay1, C.relay2, C.dec⟩
    obtain ⟨E, hE, hp⟩ := many_pairs C hm ha hb he
    obtain ⟨Y, hY⟩ := transfer_reader hα hε hn hy C.relay1
    obtain ⟨Z, hZ⟩ := transfer_reader hα hε hn hz C.relay2
    refine ⟨K, E, hE, ⟨Y, fun e h => ?_⟩, ⟨Z, fun e h => ?_⟩⟩
    · obtain ⟨hj, hl⟩ := (hp e h).1
      exact hY _ _ _ e.1 (dy (send C e)) (under_self hs _) hj (hl.trans hg)
    · obtain ⟨hj, hl⟩ := (hp e h).2
      exact hZ _ _ _ e.2 (dz (send C e)) (under_self hs _) hj (hl.trans hg)
  · intro h
    refine near_broadcast_of_readers (W := V) h₁ h₂ hα h ?_
    intro ε hε n M A B C hm ha hb he hn hg
    let K : Via W h₁ h₂ n M A B := ⟨C.enc, C.relay1, C.relay2, C.dec⟩
    obtain ⟨E, hE, hp⟩ := many_pairs C hm ha hb he
    obtain ⟨Y, hY⟩ := transfer_reader (W := W) hα hε hn hy C.relay1
    obtain ⟨Z, hZ⟩ := transfer_reader (W := W) hα hε hn hz C.relay2
    refine ⟨K, E, hE, ⟨Y, fun e h => ?_⟩, ⟨Z, fun e h => ?_⟩⟩
    · obtain ⟨hj, hl⟩ := (hp e h).1
      exact hY _ _ _ e.1 (under_self hs _) (dy (send K e)) hj (hl.trans hg)
    · obtain ⟨hj, hl⟩ := (hp e h).2
      exact hZ _ _ _ e.2 (under_self hs _) (dz (send K e)) hj (hl.trans hg)

lemma mul_dyadic {x y : ℚ} {k : ℕ}
    (hx : ∃ m : ℕ, 0 < m ∧ x = (m : ℚ) / 2^k)
    (hy : ∃ m : ℕ, 0 < m ∧ y = (m : ℚ) / 2^k) :
    ∃ m : ℕ, 0 < m ∧ x*y = (m : ℚ) / 2^(k+k) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a*b, Nat.mul_pos ha hb, by rw [Nat.cast_mul, pow_add, mul_div_mul_comm]⟩

theorem PositiveDyadic.joint {W : RationalDMBC} (hW : PositiveDyadic W)
    {c₁ c₂ : ℚ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    ∃ k : ℕ, ∀ x y z, ∃ m : ℕ, 0 < m ∧
      (diamondOfDMBC W c₁ c₂ h₁ h₂).W x y z = (m : ℚ) / 2^k := by
  obtain ⟨k, hy, hz⟩ := hW
  exact ⟨k+k, fun x y z => mul_dyadic (hy x y) (hz x z)⟩

end NetworkCoding.Diamond

#print axioms NetworkCoding.Diamond.rounded_positiveDyadic
#print axioms NetworkCoding.Diamond.computable_rounded
#print axioms NetworkCoding.Diamond.rounded_near_broadcast
#print axioms NetworkCoding.Diamond.PositiveDyadic.joint
