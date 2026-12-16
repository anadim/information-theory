module

public import K2.Defs
public import NetworkCoding.Defs
public import NetworkCoding.DiamondCoupling

@[expose] public section

/-! The fresh-output entropy estimate for actual reliable diamond codes.
The uniform message indexes the channel input; repeated encoder words are
allowed. The old relay decisions and the new observations are conditionally
independent given that word. -/

noncomputable section

namespace NetworkCoding

open K2 K2.BoolAndTransfer Real Finset

/-- The first hop uses the conditional product of the two broadcast marginals. -/
def diamondOfDMBC (W : K2.RationalDMBC) (c₁ c₂ : ℚ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    PrimitiveDiamondNet where
  a := W.a
  b := W.b
  c := W.c
  a_pos := W.a_pos
  b_pos := W.b_pos
  c_pos := W.c_pos
  W x y z := W.W_Y x y * W.W_Z x z
  W_nonneg x y z := mul_nonneg (W.W_Y_nonneg _ _) (W.W_Z_nonneg _ _)
  W_sum_one x := by simp_rw [← mul_sum, W.W_Z_sum_one, mul_one, W.W_Y_sum_one]
  c1 := c₁
  c2 := c₂
  c1_nonneg := h₁
  c2_nonneg := h₂

namespace Diamond

variable {W : RationalDMBC} {c₁ c₂ : ℚ} {h₁ : 0 ≤ c₁} {h₂ : 0 ≤ c₂}
  {n M A B : ℕ}

lemma product_block (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (x : Word (Fin W.a) n) (y : Word (Fin W.b) n) (z : Word (Fin W.c) n) :
    (diamondOfDMBC W c₁ c₂ h₁ h₂).blockProb x y z = W.blockProbJoint x y z := by
  simp [PrimitiveDiamondNet.blockProb, diamondOfDMBC, RationalDMBC.blockProbJoint,
    RationalDMBC.probJoint, RationalDMBC.probY, RationalDMBC.probZ]

def lawY (W : RationalDMBC) (x : Word (Fin W.a) n) (i : Fin n) : FinDist (Fin W.b) :=
  ⟨W.probY (x i), W.probY_nonneg _, W.sum_probY _⟩

def lawZ (W : RationalDMBC) (x : Word (Fin W.a) n) (i : Fin n) : FinDist (Fin W.c) :=
  ⟨W.probZ (x i), W.probZ_nonneg _, W.sum_probZ _⟩

abbrev Via (W : RationalDMBC) {c₁ c₂ : ℚ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (n M A B : ℕ) := DiamondCode (diamondOfDMBC W c₁ c₂ h₁ h₂) n M A B

def send (C : Via W h₁ h₂ n M A B) (e : Fin A × Fin B) : Word (Fin W.a) n :=
  C.enc (C.dec e.1 e.2)

def massY (C : Via W h₁ h₂ n M A B) (e : Fin A × Fin B) : ℝ :=
  ((FinDist.pi (lawY W (send C e))).map C.relay1).p e.1

def massZ (C : Via W h₁ h₂ n M A B) (e : Fin A × Fin B) : ℝ :=
  ((FinDist.pi (lawZ W (send C e))).map C.relay2).p e.2

private lemma on_fibers {Y Z : Type} [Fintype Y] [Fintype Z]
    (f : Y → Fin A) (g : Z → Fin B) (P : Fin A × Fin B → FinDist Y)
    (Q : Fin A × Fin B → FinDist Z) :
    (∑ p : Y × Z, (P (f p.1, g p.2)).p p.1 * (Q (f p.1, g p.2)).p p.2) =
      ∑ e, ((P e).map f).p e.1 * ((Q e).map g).p e.2 := by
  rw [← sum_fiberwise univ (fun p : Y × Z => (f p.1, g p.2))]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  have h : univ.filter (fun p : Y × Z => (f p.1, g p.2) = (a,b)) =
      (univ.filter fun y => f y = a) ×ˢ (univ.filter fun z => g z = b) := by
    ext p; simp
  rw [h, sum_product]
  simp only [FinDist.map, sum_mul_sum]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [(mem_filter.mp hy).2, (mem_filter.mp hz).2]

/-- Sum over the destination decisions first. Each pair of indices contributes
its probability for exactly the source word chosen by its decision. -/
lemma sum_success (C : Via W h₁ h₂ n M A B) :
    ∑ m, C.successProb m = ∑ e : Fin A × Fin B, massY C e * massZ C e := by
  refine Eq.trans ?_ (on_fibers (Y := Word (Fin W.b) n) (Z := Word (Fin W.c) n)
    C.relay1 C.relay2 (fun e => FinDist.pi (lawY W (send C e)))
    (fun e => FinDist.pi (lawZ W (send C e))))
  unfold DiamondCode.successProb
  rw [sum_comm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_ite_eq]
  exact (product_block (W := W) h₁ h₂ (C.enc _) y z).trans (W.blockProbJoint_eq_mul _ _ _)

lemma success_mass (C : Via W h₁ h₂ n M A B) (hm : 0 < M) (he : C.avgError ≤ 1 / 4) :
    (3 : ℝ) * M / 4 ≤ ∑ e, massY C e * massZ C e := by
  rw [← sum_success C]
  have hs : (3 : ℝ) / 4 ≤ C.avgSuccess := by unfold DiamondCode.avgError at he; linarith
  rw [DiamondCode.avgSuccess, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < M)] at hs
  linarith

def HasReaders (C : Via W h₁ h₂ n M A B) (r ε : ℝ) : Prop :=
  ∃ E : Finset (Fin A × Fin B), M ≤ 2 * E.card ∧
    (∃ R : Reader (Word (Fin W.b) n) (Fin A), ∀ e ∈ E,
      ((FinDist.pi (lawY W (send C e))).map (R.miss e.1 r)).p true ≤ ε / 2) ∧
    (∃ R : Reader (Word (Fin W.c) n) (Fin B), ∀ e ∈ E,
      ((FinDist.pi (lawZ W (send C e))).map (R.miss e.2 r)).p true ≤ ε / 2)

private lemma miss_weight (p : Fin M → FinDist (Fin A)) (q : Fin M → FinDist (Fin B))
    (d : Fin A × Fin B → Fin M) (u : Fin M → Fin A → ℝ) (v : Fin M → Fin B → ℝ)
    (hu : ∀ m a, 0 ≤ u m a) (hv : ∀ m b, 0 ≤ v m b) :
    (∑ e, (p (d e)).p e.1 * (q (d e)).p e.2 * (u (d e) e.1 + v (d e) e.2)) ≤
      (∑ m, ∑ a, (p m).p a * u m a) + ∑ m, ∑ b, (q m).p b * v m b := by
  let cost (m : Fin M) (e : Fin A × Fin B) :=
    (p m).p e.1 * (q m).p e.2 * (u m e.1 + v m e.2)
  calc
    _ ≤ ∑ e, ∑ m, cost m e := sum_le_sum fun e _ => single_le_sum (fun m _ =>
      mul_nonneg (mul_nonneg ((p m).nonneg _) ((q m).nonneg _))
        (add_nonneg (hu m _) (hv m _))) (mem_univ (d e))
    _ = _ := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [cost, mul_add, sum_add_distrib]
      congr 1
      · simp only [← sum_mul, ← mul_sum, FinDist.sum_eq_one, mul_one]
      · rw [sum_comm]
        simp only [← sum_mul, FinDist.sum_eq_one, one_mul]

variable [NeZero M]

def sentY (C : Via W h₁ h₂ n M A B) (m : Fin M) := lawY W (C.enc m)
def sentZ (C : Via W h₁ h₂ n M A B) (m : Fin M) := lawZ W (C.enc m)

private def joint (C : Via W h₁ h₂ n M A B) : FinDist (Fin M × Fin A × Fin B) :=
  (FinDist.uniform (Fin M)).bindJoint fun m =>
    ((FinDist.pi (sentY C m)).map C.relay1).prod ((FinDist.pi (sentZ C m)).map C.relay2)

private lemma relay_error (C : Via W h₁ h₂ n M A B) :
    (∑ x, if C.dec x.2.1 x.2.2 ≠ x.1 then (joint C).p x else 0) = C.avgError := by
  have h : (∑ x, if C.dec x.2.1 x.2.2 = x.1 then (joint C).p x else 0) = C.avgSuccess := by
    rw [Fintype.sum_prod_type_right, DiamondCode.avgSuccess, sum_success, mul_sum]
    apply sum_congr rfl
    intro e _
    dsimp only
    rw [Fintype.sum_ite_eq]
    simp only [joint, FinDist.bindJoint, FinDist.uniform, Fintype.card_fin, FinDist.prod]
    rfl
  rw [DiamondCode.avgError, ← h, ← (joint C).sum_eq_one, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : C.dec x.2.1 x.2.2 = x.1 <;> simp [hx]

private lemma prior_snd {X J : Type} [Fintype X] [Fintype J]
    (μ : FinDist X) (P : X → FinDist J) : (μ.bindJoint P).swap.snd = μ := by
  ext x
  change (∑ j, μ.p x * (P x).p j) = _
  rw [← mul_sum, FinDist.sum_eq_one, mul_one]

/-- Fano's inequality at the destination controls both old conditional
entropies, since the relay indices are independent given the message. -/
theorem relay_fano (C : Via W h₁ h₂ n M A B) (ha : 0 < A) (hb : 0 < B) :
    Hcond (indexLaw (FinDist.uniform (Fin M)) (sentY C) C.relay1) +
    Hcond (indexLaw (FinDist.uniform (Fin M)) (sentZ C) C.relay2) ≤
      1 + logb 2 (A : ℝ) + logb 2 (B : ℝ) - (1 - C.avgError) * logb 2 (M : ℝ) := by
  have hj : Hcond (joint C).swap =
      Hcond (indexLaw (FinDist.uniform (Fin M)) (sentY C) C.relay1) +
      Hcond (indexLaw (FinDist.uniform (Fin M)) (sentZ C) C.relay2) := by
    simp only [joint, indexLaw, cond_kernel, H_prod, mul_add, sum_add_distrib]
  have hf := fano_ineq (joint C) (fun e => C.dec e.1 e.2)
  dsimp only at hf
  rw [relay_error, Fintype.card_fin, Hcond] at hf
  have hcap := H_le_logb_card (joint C).snd
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    logb_mul (by positivity) (by positivity)] at hcap
  have hm : (joint C).swap.snd = FinDist.uniform (Fin M) := prior_snd _ _
  rw [← hj, Hcond, H_swap, hm, H_uniform, Fintype.card_fin]
  linarith [h2_le_one (C.avgError_nonneg (NeZero.pos M)) C.avgError_le_one]

/-- Equation (5) in uniform little-o form. The error and rate tolerances
do not depend on the blocklength, index alphabets, or code. -/
theorem fresh_relay_sublinear (W : RationalDMBC) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {n M A B : ℕ} [NeZero M]
      (C : Via W h₁ h₂ n M A B), N ≤ n → 0 < n → 0 < A → 0 < B →
      logb 2 (A : ℝ) ≤ n * (c₁ : ℝ) → logb 2 (B : ℝ) ≤ n * (c₂ : ℝ) →
      (c₁ : ℝ) + c₂ - δ ≤ logb 2 (M : ℝ) / n → C.avgError ≤ δ →
      Hcond (freshLaw (FinDist.uniform (Fin M)) (sentY C) C.relay1) ≤ n * ε ∧
      Hcond (freshLaw (FinDist.uniform (Fin M)) (sentZ C) C.relay2) ≤ n * ε := by
  obtain ⟨dy, hy, hY⟩ := fresh_entropy_sublinear (Fin W.b) hε
  obtain ⟨dz, hz, hZ⟩ := fresh_entropy_sublinear (Fin W.c) hε
  let s := (c₁ : ℝ) + c₂
  have hs : 0 ≤ s := add_nonneg (Rat.cast_nonneg.mpr h₁) (Rat.cast_nonneg.mpr h₂)
  let δ := min 1 (min dy dz / (2+s))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (lt_min hy hz) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨δ, hδ, N, ?_⟩
  intro n M A B _ C hn hn' ha hb hA hB hM he
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have h1 := (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hδ' : δ * (2+s) ≤ min dy dz := (le_div_iff₀ (by positivity : 0 < 2+s)).mp
    (min_le_right _ _)
  have hrate : (1 - δ) * ((s - δ) * n) ≤ (1 - C.avgError) * logb 2 (M : ℝ) := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hnp).mp hM)
      (sub_nonneg.mpr (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (logb_nonneg (by norm_num) hm))
  have hi := relay_fano C ha hb
  have hcost : 1 + logb 2 (A : ℝ) + logb 2 (B : ℝ) -
      (1 - C.avgError) * logb 2 (M : ℝ) ≤ n * min dy dz := by
    have hh := mul_le_mul_of_nonneg_left hδ' hnp.le
    dsimp only [s] at hh hrate
    linarith [show 0 ≤ (n : ℝ) * δ^2 by positivity]
  have hsum := hi.trans hcost
  constructor
  · apply hY
    exact (le_add_of_nonneg_right (Hcond_nonneg _)).trans (hsum.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hnp.le))
  · apply hZ
    exact (le_add_of_nonneg_left (Hcond_nonneg _)).trans (hsum.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hnp.le))

open Asymptotics Filter Topology in
/-- Equation (5) along any reliable sequence approaching the cut, including
subsequences of blocklengths and varying message and index alphabets. -/
theorem fresh_relay_isLittleO {length messages a b : ℕ → ℕ} [∀ k, NeZero (messages k)]
    (C : ∀ k, Via W h₁ h₂ (length k) (messages k) (a k) (b k))
    (hn : Tendsto length atTop atTop)
    (hlinks : ∀ k, 0 < a k ∧ 0 < b k ∧
      logb 2 (a k : ℝ) ≤ length k * (c₁ : ℝ) ∧ logb 2 (b k : ℝ) ≤ length k * (c₂ : ℝ))
    (hrate : Tendsto (fun k => logb 2 (messages k : ℝ) / length k) atTop (𝓝 ((c₁ : ℝ) + c₂)))
    (herr : Tendsto (fun k => (C k).avgError) atTop (𝓝 0)) :
    (fun k => Hcond (freshLaw (FinDist.uniform (Fin (messages k))) (sentY (C k)) (C k).relay1))
      =o[atTop] (fun k => (length k : ℝ)) ∧
    (fun k => Hcond (freshLaw (FinDist.uniform (Fin (messages k))) (sentZ (C k)) (C k).relay2))
      =o[atTop] (fun k => (length k : ℝ)) := by
  rw [isLittleO_iff, isLittleO_iff]
  constructor
  all_goals
    intro ε hε
    obtain ⟨δ, hδ, N, hN⟩ := fresh_relay_sublinear W h₁ h₂ hε
    filter_upwards [hn.eventually (eventually_ge_atTop N), hn.eventually (eventually_gt_atTop 0),
      hrate.eventually (lt_mem_nhds (sub_lt_self _ hδ)), herr.eventually (gt_mem_nhds hδ)]
      with k hk hk' hr he
    obtain ⟨ha, hb, hA, hB⟩ := hlinks k
    have h := hN (C k) hk hk' ha hb hA hB hr.le he.le
    rw [Real.norm_of_nonneg (Hcond_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm ε]
  · exact h.1
  · exact h.2

/-- Keep pairs for which both fresh posterior lists are reliable. Weight
each pair by its probability on the input chosen by the destination decision.
This counts only correct decisions and does not require an injective encoder. -/
theorem readers_of_entropy (C : Via W h₁ h₂ n M A B) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (he : C.avgError ≤ 1 / 4)
    (hy : Hcond (freshLaw (FinDist.uniform (Fin M)) (sentY C) C.relay1) ≤ r * (ε / 16))
    (hz : Hcond (freshLaw (FinDist.uniform (Fin M)) (sentZ C) C.relay2) ≤ r * (ε / 16)) :
    HasReaders C r ε := by
  obtain ⟨Y, hY⟩ := fresh_list _ _ _ hr hy
  obtain ⟨Z, hZ⟩ := fresh_list _ _ _ hr hz
  let p m := (FinDist.pi (sentY C m)).map C.relay1
  let q m := (FinDist.pi (sentZ C m)).map C.relay2
  let u m a := ((FinDist.pi (sentY C m)).map (Y.miss a r)).p true
  let v m b := ((FinDist.pi (sentZ C m)).map (Z.miss b r)).p true
  let d (e : Fin A × Fin B) := C.dec e.1 e.2
  let w e := massY C e * massZ C e
  have hu (m a) : 0 ≤ u m a := FinDist.nonneg _ _
  have hv (m b) : 0 ≤ v m b := FinDist.nonneg _ _
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  simp only [FinDist.uniform, Fintype.card_fin, ← mul_sum, inv_mul_le_iff₀ hm] at hY hZ
  have hcost : (∑ e, w e * (u (d e) e.1 + v (d e) e.2)) ≤
      (M : ℝ) * (ε / 16) + M * (ε / 16) :=
    (miss_weight p q d u v hu hv).trans (add_le_add hY hZ)
  let good e := u (d e) e.1 ≤ ε / 2 ∧ v (d e) e.2 ≤ ε / 2
  have step (e) : w e * (ε / 2) ≤ w e * (u (d e) e.1 + v (d e) e.2) +
      if good e then ε / 2 else 0 := by
    have hw : 0 ≤ w e := mul_nonneg (FinDist.nonneg _ _) (FinDist.nonneg _ _)
    split_ifs with h
    · have hw' : w e ≤ 1 := (mul_le_of_le_one_right
        (FinDist.nonneg _ _) (FinDist.le_one _ _)).trans (FinDist.le_one _ _)
      exact le_add_of_nonneg_of_le (mul_nonneg hw (add_nonneg (hu _ _) (hv _ _)))
        (mul_le_of_le_one_left (half_pos hε).le hw')
    · rw [add_zero]
      apply mul_le_mul_of_nonneg_left _ hw
      exact le_of_not_gt fun hlt => h ⟨by linarith [hv (d e) e.2], by linarith [hu (d e) e.1]⟩
  have hsum := sum_le_sum (s := univ) fun e _ => step e
  rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have hmass : (3 : ℝ) * M / 4 ≤ ∑ e, w e := success_mass C (NeZero.pos M) he
  have hcount : (M : ℝ) ≤ 2 * ((univ.filter good).card : ℝ) :=
    (mul_le_mul_iff_left₀ hε).mp (by
      linarith only [hsum, hcost, mul_le_mul_of_nonneg_right hmass hε.le])
  exact ⟨univ.filter good, by exact_mod_cast hcount, ⟨Y, fun _ h => (mem_filter.mp h).2.1⟩,
    ⟨Z, fun _ h => (mem_filter.mp h).2.2⟩⟩

end Diamond

end NetworkCoding

#print axioms NetworkCoding.Diamond.fresh_relay_sublinear
#print axioms NetworkCoding.Diamond.fresh_relay_isLittleO
#print axioms NetworkCoding.Diamond.readers_of_entropy

end
