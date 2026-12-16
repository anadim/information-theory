import MimoAllSNR.LineSweep
import MimoAllSNR.ScaledNewton

/-! `paper/paper.tex` (1)–(2), with no independence requirement on the current word.
We keep the original signs: the diagonal of the error matrix is `xᵢ dᵢ`,
which reduces to `dᵢ` after truth alignment. -/

noncomputable section

open Finset Matrix

namespace MimoAllSNR.Tail

abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

variable {p n k L : ℕ}

def signs (x : Word p) : Fin p → ℝ := fun i => sign (x i)

def euclid (v : Fin p → ℝ) : Vec p := WithLp.toLp 2 v

theorem euclid_sq (v : Fin p → ℝ) : ‖euclid v‖ ^ 2 = ∑ i, (v i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem signs_sq (x : Word p) : ‖euclid (signs x)‖ ^ 2 = p := by
  simp [euclid_sq, signs]

def discrepancy (x : Word p) (m : Fin p → ℝ) : Fin p → ℝ :=
  (1 / 2 : ℝ) • (signs x - m)

theorem discrepancy_apply (x : Word p) (m : Fin p → ℝ) (i : Fin p) :
    discrepancy x m i = (sign (x i) - m i) / 2 := by
  simp [discrepancy, signs, div_eq_mul_inv, mul_comm]

theorem hamming_le_discrepancy (x : Word p) (m : Fin p → ℝ) :
    (hammingDist x (rounding m) : ℝ) ≤ 4 * ‖euclid (discrepancy x m)‖ ^ 2 := by
  rw [hammingDist, ← sum_boole, euclid_sq, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [discrepancy_apply]
  by_cases hi : 0 ≤ m i
  · cases hx : x i <;> simp [sign, rounding, hi] <;> nlinarith
  · cases hx : x i <;> simp [sign, rounding, hi] <;> nlinarith

theorem discrepancy_large_of_error {x : Word p} {m : Fin p → ℝ} (h : rounding m ≠ x) :
    1 / 2 ≤ ‖euclid (discrepancy x m)‖ := by
  have hh : (1 : ℝ) ≤ hammingDist x (rounding m) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr (Ne.symm h))
  nlinarith [hamming_le_discrepancy x m, norm_nonneg (euclid (discrepancy x m))]

theorem discrepancy_large_of_failed_half {x : Word p} {m : Fin p → ℝ}
    (h : k / 2 < hammingDist x (rounding m)) :
    (k : ℝ) / 8 ≤ ‖euclid (discrepancy x m)‖ ^ 2 := by
  have hk : (k : ℝ) < 2 * hammingDist x (rounding m) := by
    exact_mod_cast (show k < 2 * hammingDist x (rounding m) by omega)
  linarith [hamming_le_discrepancy x m]

def moment (m : Fin p → ℝ) (X : Mat p p) : Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
  fromBlocks X (replicateCol Unit m) (replicateRow Unit m) 1

theorem moment_psd_iff (m : Fin p → ℝ) (X : Mat p p) :
    (moment m X).PosSemidef ↔ (X - vecMulVec m m).PosSemidef := by
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  simpa [moment, vecMulVec_eq Unit] using
    (PosDef.fromBlocks₂₂ X (replicateCol Unit m)
      (PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef))

def energy (B : Mat n p) (Y : Mat p p) : ℝ := (B * Y * Bᵀ).trace

theorem energy_nonneg (B : Mat n p) {Y : Mat p p} (h : Y.PosSemidef) :
    0 ≤ energy B Y := by
  simpa [energy] using (h.mul_mul_conjTranspose_same B).trace_nonneg

theorem energy_rankOne (B : Mat n p) (d : Fin p → ℝ) :
    energy B (vecMulVec d d) = ‖B.toEuclideanLin (euclid d)‖ ^ 2 := by
  rw [energy, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, trace_vecMulVec,
    EuclideanSpace.real_norm_sq_eq]
  exact sum_congr rfl fun _ _ => (sq _).symm

def objective (B : Mat n p) (y : Vec n) (m : Fin p → ℝ) (X : Mat p p) : ℝ :=
  let C := fromCols B (replicateCol Unit (fun i => -y i))
  (C * moment m X * Cᵀ).trace

theorem objective_eq (B : Mat n p) (y : Vec n) (m : Fin p → ℝ) (X : Mat p p) :
    objective B y m X =
      ‖B.toEuclideanLin (euclid m) - y‖ ^ 2 + energy B (X - vecMulVec m m) := by
  let u := Sum.elim m (1 : Unit → ℝ)
  let C := fromCols B (replicateCol Unit (fun i => -y i))
  have hm : moment m X = vecMulVec u u + fromBlocks (X - vecMulVec m m) 0 0 0 := by
    ext (i | i) (j | j) <;> simp [moment, u, vecMulVec_apply]
  have hu : C *ᵥ u = fun i => (B.toEuclideanLin (euclid m) - y) i := by
    rw [show C *ᵥ u = _ from fromCols_mulVec_sumElim _ _ m (1 : Unit → ℝ)]
    ext i
    change (B *ᵥ m) i + _ = (B *ᵥ m) i - y i
    simp [mulVec, dotProduct, sub_eq_add_neg]
  change (C * moment m X * Cᵀ).trace = _
  rw [hm, Matrix.mul_add, Matrix.add_mul, trace_add, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    trace_vecMulVec, hu, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · exact sum_congr rfl fun _ _ => (sq _).symm
  · simp only [C, energy, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]

structure Feasible (a : Word p) (k : ℕ) (m : Fin p → ℝ) (X : Mat p p) : Prop where
  psd : (moment m X).PosSemidef
  diag : ∀ i, X i i = 1
  budget : (p : ℝ) - ∑ i, sign (a i) * m i ≤ 3 * k

theorem sign_disagreement (a x : Word p) :
    (p : ℝ) - ∑ i, sign (a i) * signs x i = 2 * hammingDist x a := by
  have hc : (p : ℝ) = ∑ _ : Fin p, (1 : ℝ) := by simp
  rw [hc, ← sum_sub_distrib, hammingDist, ← sum_boole, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases ha : a i <;> cases hx : x i <;> norm_num [signs, sign, ha, hx]

theorem true_lift_feasible {x a : Word p} (h : hammingDist x a ≤ k) :
    Feasible a k (signs x) (vecMulVec (signs x) (signs x)) := by
  constructor
  · rw [moment_psd_iff, sub_self]
    exact PosSemidef.zero
  · intro i
    rw [vecMulVec_apply, ← sq]
    exact sign_sq _
  · rw [sign_disagreement]
    have hh : (hammingDist x a : ℝ) ≤ k := by exact_mod_cast h
    linarith

theorem true_lift_cost (B : Mat n p) (y : Vec n) (x : Word p) :
    objective B y (signs x) (vecMulVec (signs x) (signs x)) =
      ‖y - B.toEuclideanLin (signal x)‖ ^ 2 := by
  rw [objective_eq, norm_sub_rev]
  simp only [energy, sub_self, Matrix.mul_zero, Matrix.zero_mul, trace_zero, add_zero]
  rfl

def centered (x : Word p) (m : Fin p → ℝ) (X : Mat p p) : Mat p p :=
  vecMulVec (discrepancy x m) (discrepancy x m) + (1 / 4 : ℝ) • (X - vecMulVec m m)

theorem centered_apply (x : Word p) (m : Fin p → ℝ) (X : Mat p p) (i j : Fin p) :
    centered x m X i j =
      (X i j - sign (x i) * m j - m i * sign (x j) + sign (x i) * sign (x j)) / 4 := by
  simp only [centered, Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, discrepancy_apply]
  ring

theorem centered_diag (x : Word p) (m : Fin p → ℝ) {X : Mat p p} (h : ∀ i, X i i = 1)
    (i : Fin p) : centered x m X i i = sign (x i) * discrepancy x m i := by
  rw [centered_apply, h, discrepancy_apply]
  nlinarith [sign_sq (x i)]

variable {a x : Word p} {m : Fin p → ℝ} {X : Mat p p}

theorem Feasible.entry_bound (hf : Feasible a k m X) (i : Fin p) : |m i| ≤ 1 := by
  have h := ((moment_psd_iff _ _).mp hf.psd).diag_nonneg (i := i)
  rw [Matrix.sub_apply, hf.diag, vecMulVec_apply] at h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem Feasible.trace_bound (hf : Feasible a k m X) (ha : hammingDist x a ≤ k) :
    (centered x m X).trace ≤ 5 * k / 2 := by
  have h : (centered x m X).trace ≤
      ∑ i, ((if x i ≠ a i then (1 : ℝ) else 0) + (1 - sign (a i) * m i) / 2) := by
    refine sum_le_sum fun i _ => ?_
    change centered x m X i i ≤ _
    rw [centered_diag _ _ hf.diag, discrepancy_apply]
    have hi := abs_le.mp (hf.entry_bound i)
    cases hx : x i <;> cases ha' : a i <;> norm_num [sign] <;> linarith
  rw [sum_add_distrib, sum_boole, ← Finset.sum_div, sum_sub_distrib] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hh : ((univ.filter fun i => x i ≠ a i).card : ℝ) ≤ k := by exact_mod_cast ha
  linarith [hf.budget]

theorem Feasible.centered_psd (hf : Feasible a k m X) (x : Word p) :
    (centered x m X - vecMulVec (discrepancy x m) (discrepancy x m)).PosSemidef := by
  rw [centered, add_sub_cancel_left]
  exact ((moment_psd_iff _ _).mp hf.psd).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

theorem trace_ge_sq {d : Fin p → ℝ} {Y : Mat p p}
    (h : (Y - vecMulVec d d).PosSemidef) : ‖euclid d‖ ^ 2 ≤ Y.trace := by
  rw [euclid_sq]
  refine sum_le_sum fun i _ => ?_
  have hi := h.diag_nonneg (i := i)
  rw [Matrix.sub_apply, vecMulVec_apply] at hi
  exact (sq (d i)).le.trans (sub_nonneg.mp hi)

theorem discrepancy_channel (B : Mat n p) (x : Word p) (m : Fin p → ℝ) (y : Vec n) :
    B.toEuclideanLin (euclid (discrepancy x m)) = (1 / 2 : ℝ) •
      ((y - B.toEuclideanLin (euclid m)) - (y - B.toEuclideanLin (signal x))) := by
  change B.toEuclideanLin ((1 / 2 : ℝ) • (signal x - euclid m)) = _
  rw [map_smul, map_sub]
  congr 1
  abel

theorem Feasible.energy_bound (hf : Feasible a k m X) (B : Mat n p) (y : Vec n)
    {u : ℝ} (hcost : objective B y m X ≤ u ^ 2)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ^ 2 ≤ u ^ 2) :
    energy B (centered x m X) ≤ u ^ 2 := by
  have hc := energy_nonneg B ((moment_psd_iff _ _).mp hf.psd)
  rw [objective_eq, norm_sub_rev] at hcost
  have h : energy B (centered x m X) =
      ‖B.toEuclideanLin (euclid (discrepancy x m))‖ ^ 2 +
      (1 / 4 : ℝ) * energy B (X - vecMulVec m m) := by
    rw [← energy_rankOne]
    simp only [energy, centered, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_add, trace_smul, smul_eq_mul]
  rw [h, discrepancy_channel B x m y, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  let r := y - B.toEuclideanLin (euclid m)
  let s := y - B.toEuclideanLin (signal x)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le r s) 2
  nlinarith [sq_nonneg (‖r‖ - ‖s‖)]

/-- The statistical event in (2), without the separate `s₂` test. Its quantifiers
do not mention the decoder, the current word, or the solver. -/
def ShrinkingWitness (B : Mat n p) (x : Word p) (k : ℕ) (u : ℝ) : Prop :=
  ∃ (d : Fin p → ℝ) (Y : Mat p p),
    (Y - vecMulVec d d).PosSemidef ∧ (∀ i, Y i i = sign (x i) * d i) ∧
    k / (8 : ℝ) ≤ ‖euclid d‖ ^ 2 ∧ ‖euclid d‖ ^ 2 ≤ Y.trace ∧
    Y.trace ≤ 3 * k ∧ energy B Y ≤ u ^ 2

structure ApproximateStep (B : Mat n p) (y : Vec n) (ε : ℝ) (a : Word p) (k : ℕ)
    (m : Fin p → ℝ) (X : Mat p p) : Prop extends Feasible a k m X where
  optimal : ∀ m' X', Feasible a k m' X' → objective B y m X ≤ objective B y m' X' + ε

/-- Existence needs no closure assumption: the prescribed objective tolerance is positive. -/
theorem exists_approximateStep (B : Mat n p) (y : Vec n) {ε : ℝ} (he : 0 < ε)
    (a : Word p) (k : ℕ) :
    ∃ v : (Fin p → ℝ) × Mat p p, ApproximateStep B y ε a k v.1 v.2 := by
  let S := {c : ℝ | ∃ m X, Feasible a k m X ∧ objective B y m X = c}
  have hn : S.Nonempty := ⟨_, _, _, true_lift_feasible (x := a) (by simp), rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, X, h, rfl⟩
    rw [objective_eq]
    exact add_nonneg (sq_nonneg _) (energy_nonneg B ((moment_psd_iff _ _).mp h.psd))
  obtain ⟨_, ⟨m, X, h, rfl⟩, hu⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
  refine ⟨(m, X), h, fun m' X' h' => hu.le.trans ?_⟩
  exact add_le_add_left (csInf_le hb ⟨m', X', h', rfl⟩) _

def sdpStep (B : Mat n p) (y : Vec n) {ε : ℝ} (he : 0 < ε) (a : Word p) (k : ℕ) :=
  Classical.choose (exists_approximateStep B y he a k)

theorem halving_or_witness {B : Mat n p} {y : Vec n} {u ε : ℝ}
    (ha : hammingDist x a ≤ k) (hs : ApproximateStep B y ε a k m X)
    (he : 0 ≤ ε) (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ^ 2 + ε ≤ u ^ 2) :
    hammingDist x (rounding m) ≤ k / 2 ∨ ShrinkingWitness B x k u := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  by_contra! herr
  have hc := hs.optimal _ _ (true_lift_feasible ha)
  rw [true_lift_cost] at hc
  have hf := hs.toFeasible
  have hpsd := hf.centered_psd x
  exact h ⟨_, _, hpsd, centered_diag x m hf.diag, discrepancy_large_of_failed_half herr,
    trace_ge_sq hpsd, (hf.trace_bound ha).trans (by linarith),
    hf.energy_bound B y (hc.trans hnoise) (by linarith)⟩

/-! ### Halving and the terminal bucket list -/

def shrink (step : Word p → ℕ → (Fin p → ℝ) × Mat p p) (L : ℕ) (a : Word p) (k : ℕ) :
    Word p :=
  if k ≤ L / 4 then a else shrink step L (rounding (step a k).1) (k / 2)
termination_by k
decreasing_by omega

theorem shrink_correct {B : Mat n p} {y : Vec n} {u ε : ℝ}
    (step : Word p → ℕ → (Fin p → ℝ) × Mat p p)
    (solver : ∀ b j, L / 4 < j → j ≤ p → hammingDist x b ≤ j →
      ApproximateStep B y ε b j (step b j).1 (step b j).2)
    (he : 0 ≤ ε) (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ^ 2 + ε ≤ u ^ 2)
    (good : ∀ j, L / 4 < j → j ≤ p → ¬ShrinkingWitness B x j u)
    (hk : k ≤ p) (ha : hammingDist x a ≤ k) :
    hammingDist x (shrink step L a k) ≤ L / 4 := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rw [shrink]
    split
    · omega
    · have hj : L / 4 < k := by omega
      exact ih (k / 2) (by omega) (by omega)
        ((halving_or_witness ha (solver a k hj hk ha) he hnoise).resolve_right (good k hj hk))

def selections (L : ℕ) : Finset (Finset (Fin L)) := powersetCard (L / 4) univ

theorem selections_count (L : ℕ) : (selections L).card ≤ 2 ^ L := by
  rw [selections, powersetCard_eq_filter]
  exact (card_filter_le _ _).trans (by simp)

theorem pow_clog_lt_twice {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  by_cases h : n ≤ 1
  · rw [Nat.clog_of_right_le_one h, pow_zero]
    omega
  have hc := Nat.clog_pos (by decide : 1 < 2) (lt_of_not_ge h)
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (lt_of_not_ge h)
  rw [← Nat.succ_pred_eq_of_pos hc, pow_succ]
  omega

def smallBucketCount (n : ℕ) : ℕ := max 4 (1 + Nat.clog 2 (Nat.clog 2 n))

theorem bucket_counts_fit (hn : 12 ≤ n) :
    3 * Nat.clog 2 n ≤ n ∧ 3 * smallBucketCount n ≤ n := by
  have hp (k : ℕ) (hk : 4 ≤ k) : 3 * (k + 1) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have hc : Nat.clog 2 n ≤ n / 3 := Nat.clog_le_of_le_pow (by
    have := hp (n / 3) (by omega)
    omega)
  have hq : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hq' : Nat.clog 2 (Nat.clog 2 n) ≤ Nat.clog 2 n - 1 :=
    Nat.clog_le_of_le_pow (by have := (Nat.clog 2 n - 1).lt_two_pow_self; omega)
  unfold smallBucketCount
  omega

theorem small_selections_count (n : ℕ) :
    (selections (smallBucketCount n)).card ≤ max 16 (4 * Nat.clog 2 n) := by
  refine (selections_count _).trans ?_
  unfold smallBucketCount
  rcases le_total (1 + Nat.clog 2 (Nat.clog 2 n)) 4 with h | h
  · rw [max_eq_left h]
    exact le_max_left _ _
  · rw [max_eq_right h, pow_add, pow_one]
    have hc : 0 < Nat.clog 2 n := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.clog_zero_right] at h
      omega
    exact le_max_of_le_right (by have := pow_clog_lt_twice hc; omega)

def freeSet (bucket : Fin p → Fin L) (S : Finset (Fin L)) : Finset (Fin p) :=
  univ.filter fun i => bucket i ∈ S

theorem bucket_cover (bucket : Fin p → Fin L) (ha : hammingDist x a ≤ L / 4) :
    ∃ S ∈ selections L, ∀ i, i ∉ freeSet bucket S → x i = a i := by
  let errors := univ.filter fun i => x i ≠ a i
  have hm : (errors.image bucket).card ≤ L / 4 := card_image_le.trans ha
  obtain ⟨S, he, hS, hc⟩ := exists_subsuperset_card_eq (errors.image bucket).subset_univ hm
    (by simp; omega)
  refine ⟨S, mem_powersetCard.mpr ⟨hS, hc⟩, fun i hi => ?_⟩
  by_contra h
  exact hi (mem_filter.mpr ⟨mem_univ _, he (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))⟩)

def balanced (p : ℕ) (hL : 0 < L) (i : Fin p) : Fin L := ⟨i.val % L, Nat.mod_lt _ hL⟩

theorem balanced_width (hL : 0 < L) (j : Fin L) :
    (univ.filter fun i : Fin p => balanced p hL i = j).card ≤ p / L + 1 := by
  rw [← card_range (p / L + 1)]
  refine card_le_card_of_injOn (fun i => i.val / L) ?_ ?_
  · exact fun i _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  · intro i hi i' hi' h
    have hm : i.val % L = i'.val % L :=
      congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
    change i.val / L = i'.val / L at h
    apply Fin.ext
    rw [← Nat.mod_add_div i.val L, ← Nat.mod_add_div i'.val L, hm, h]

theorem free_width (hL : 0 < L) (hp : p ≤ n) (hn : 3 * L ≤ n)
    {S : Finset (Fin L)} (hS : S ∈ selections L) :
    (freeSet (balanced p hL) S).card ≤ n / 3 := by
  rw [freeSet, ← sum_card_fiberwise_eq_card_filter]
  refine (sum_le_sum fun j _ => balanced_width hL j).trans ?_
  rw [sum_const, smul_eq_mul, (mem_powersetCard.mp hS).2]
  have h := Nat.mul_le_mul_right (p / L + 1) (Nat.mul_div_le L 4)
  have h' := Nat.mul_div_le p L
  rw [Nat.mul_assoc, Nat.mul_add L, Nat.mul_one] at h
  omega

def subchannel (B : Mat n p) (s : Finset (Fin p)) : Mat n s.card :=
  B.submatrix id fun j => (s.equivFin.symm j).val

def remainingData (B : Mat n p) (y : Vec n) (a : Word p) (s : Finset (Fin p)) : Vec n :=
  y - euclid (fun i => ∑ j ∈ sᶜ, B i j * sign (a j))

def restrictWord (s : Finset (Fin p)) (x : Word p) : Word s.card :=
  fun j => x (s.equivFin.symm j).val

def completeWord (a : Word p) (s : Finset (Fin p)) (b : Word s.card) : Word p :=
  fun i => if h : i ∈ s then b (s.equivFin ⟨i, h⟩) else a i

theorem complete_restrict (s : Finset (Fin p)) (ha : ∀ i, i ∉ s → x i = a i) :
    completeWord a s (restrictWord s x) = x := by
  funext i
  by_cases hi : i ∈ s
  · simp [completeWord, restrictWord, hi]
  · simp [completeWord, hi, ha i hi]

theorem remaining_residual (B : Mat n p) (y : Vec n) (s : Finset (Fin p))
    (ha : ∀ i, i ∉ s → x i = a i) :
    remainingData B y a s - (subchannel B s).toEuclideanLin (signal (restrictWord s x)) =
      y - B.toEuclideanLin (signal x) := by
  ext i
  let f := fun j => B i j * sign (x j)
  have hc : (∑ j ∈ sᶜ, B i j * sign (a j)) = ∑ j ∈ sᶜ, f j :=
    sum_congr rfl fun j hj => by simp [f, ha j (mem_compl.mp hj)]
  have hs : (∑ j : Fin s.card, f (s.equivFin.symm j).val) = ∑ j ∈ s, f j := by
    rw [s.equivFin.symm.sum_comp (fun j : s => f j.val), univ_eq_attach, sum_attach]
  change y i - (∑ j ∈ sᶜ, B i j * sign (a j)) -
    (∑ j : Fin s.card, f (s.equivFin.symm j).val) = y i - ∑ j, f j
  rw [hc, hs, sub_sub, add_comm, sum_add_sum_compl]

def terminalList (B : Mat n p) (y : Vec n) : Finset (Word p) :=
  if hp : 2 ≤ p then signSweep (leastSquares B.toEuclideanLin y) (sweepDirection B hp)
  else univ

theorem card_terminalList (B : Mat n p) (y : Vec n) : (terminalList B y).card ≤ p + 1 := by
  unfold terminalList
  split
  · exact card_signSweep _ _
  · have : p ≤ 1 := by omega
    interval_cases p <;> simp [Word]

theorem measurable_terminalList {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Mat n p}
    {y : Ω → Vec n} (hB : Measurable B) (hy : Measurable y) :
    Measurable fun t => terminalList (B t) (y t) := by
  by_cases hp : 2 ≤ p
  · simp only [terminalList, dite_eq_left hp]
    have hz := (measurable_leastSquares (n := n) (p := p)).comp (hB.prodMk hy)
    have hv := (measurable_sweepDirection (n := n) hp).comp hB
    exact measurable_signSweep hz hv
  · simp only [terminalList, dite_eq_right hp]
    exact measurable_const

theorem terminal_exact (B : Mat n p) (y : Vec n) (x : Word p) {u : ℝ}
    (hn : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (hg : 2 ≤ p → 4 * u < B.toEuclideanLin.singularValues (p - 2)) :
    x ∈ terminalList B y := by
  unfold terminalList
  split
  · rename_i hp
    exact sweep_subset_signSweep _ _ (implemented_sweep_exact _ hp x y hn (hg hp))
  · exact mem_univ _

def bucketList (B : Mat n p) (y : Vec n) (a : Word p) (bucket : Fin p → Fin L) :
    Finset (Word p) :=
  (selections L).biUnion fun S =>
    let s := freeSet bucket S
    (terminalList (subchannel B s) (remainingData B y a s)).image (completeWord a s)

theorem card_bucketList (B : Mat n p) (y : Vec n) (a : Word p) (bucket : Fin p → Fin L) :
    (bucketList B y a bucket).card ≤ (selections L).card * (p + 1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun S _ => card_image_le.trans ((card_terminalList _ _).trans ?_)
  exact Nat.add_le_add_right (by simpa using (freeSet bucket S).card_le_univ) 1

theorem measurable_bucketList {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Mat n p}
    {y : Ω → Vec n} {a : Ω → Word p} (hB : Measurable B) (hy : Measurable y)
    (ha : Measurable a) (bucket : Fin p → Fin L) :
    Measurable fun t => bucketList (B t) (y t) (a t) bucket := by
  let table := fun t S =>
    let s := freeSet bucket S
    (terminalList (subchannel (B t) s) (remainingData (B t) (y t) (a t) s)).image
      (completeWord (a t) s)
  have ht : Measurable table := by
    refine Measurable.of_eval fun S => ?_
    let s := freeSet bucket S
    have hsub : Measurable fun t => subchannel (B t) s :=
      Matrix.measurable_iff.mpr fun _ _ => hB.eval_matrix
    have hrem : Measurable fun t => remainingData (B t) (y t) (a t) s := by
      have hs : Measurable fun t i => ∑ j ∈ sᶜ, B t i j * sign (a t j) :=
        Measurable.of_eval fun _ => Finset.measurable_sum _ fun j _ =>
          hB.eval_matrix.mul ((measurable_of_finite fun b : Word p => sign (b j)).comp ha)
      exact hy.sub ((show Measurable (euclid (p := n)) by unfold euclid; fun_prop).comp hs)
    exact (measurable_of_finite fun b : Word p × Finset (Word s.card) =>
      b.2.image (completeWord b.1 s)).comp (ha.prodMk (measurable_terminalList hsub hrem))
  exact (measurable_of_finite fun f : Finset (Fin L) → Finset (Word p) =>
    (selections L).biUnion f).comp ht

theorem bucket_exact (B : Mat n p) (y : Vec n) (bucket : Fin p → Fin L)
    (ha : hammingDist x a ≤ L / 4) {u : ℝ} (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (gaps : ∀ S ∈ selections L, let s := freeSet bucket S
      2 ≤ s.card → 4 * u < (subchannel B s).toEuclideanLin.singularValues (s.card - 2)) :
    x ∈ bucketList B y a bucket := by
  obtain ⟨S, hS, hout⟩ := bucket_cover bucket ha
  let s := freeSet bucket S
  refine mem_biUnion.mpr ⟨S, hS, mem_image.mpr ⟨restrictWord s x, ?_, complete_restrict s hout⟩⟩
  refine terminal_exact _ _ _ ?_ (gaps S hS)
  rw [remaining_residual _ _ _ hout]
  exact hnoise

def moderateBranch (B : Mat n p) (y : Vec n) {ρ : ℝ} (hρ : 0 < ρ) (a : Word p)
    (bucket : Fin p → Fin L) : Finset (Word p) :=
  terminalList B y ∪ bucketList B y
    (shrink (sdpStep B y (one_div_pos.mpr hρ)) L a p) bucket

/-- A missed list forces a small second singular value *and* either a
relaxation witness at some stage or a bad free submatrix. -/
theorem moderate_exact (B : Mat n p) (y : Vec n) {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 ≤ u)
    (x a : Word p) (bucket : Fin p → Fin L)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ^ 2 + 1 / ρ ≤ u ^ 2)
    (good : B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u →
      (∀ k, L / 4 < k → k ≤ p → ¬ShrinkingWitness B x k u) ∧
      ∀ S ∈ selections L, let s := freeSet bucket S
        2 ≤ s.card → 4 * u < (subchannel B s).toEuclideanLin.singularValues (s.card - 2)) :
    x ∈ moderateBranch B y hρ a bucket := by
  have he := one_div_pos.mpr hρ
  have hn : ‖y - B.toEuclideanLin (signal x)‖ ≤ u :=
    le_of_sq_le_sq (by linarith) hu
  apply mem_union.mpr
  rcases le_or_gt (B.toEuclideanLin.singularValues (p - 2)) (4 * u) with h | h
  · right
    refine bucket_exact B y bucket ?_ hn (good h).2
    refine shrink_correct _ (fun b j _ _ _ => ?_) he.le hnoise (good h).1 le_rfl ?_
    · exact Classical.choose_spec (exists_approximateStep B y he b j)
    · simpa using (hammingDist_le_card_fintype (x := x) (y := a))
  · exact Or.inl (terminal_exact _ _ _ hn fun _ => h)

def ModerateObstruction (B : Mat n p) (x : Word p) (bucket : Fin p → Fin L) (u : ℝ) : Prop :=
  B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧
    ((∃ k, L / 4 < k ∧ k ≤ p ∧ ShrinkingWitness B x k u) ∨
      ∃ S ∈ selections L, let s := freeSet bucket S
        2 ≤ s.card ∧ (subchannel B s).toEuclideanLin.singularValues (s.card - 2) ≤ 4 * u)

theorem pinned_moderate_exact (A : Mat (3 + p) (3 + p)) (y : Vec (3 + p)) (x : Word (3 + p))
    {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 ≤ u) (a : Word 3 → Word p) (bucket : Fin p → Fin L)
    (noise : ‖y - A.toEuclideanLin (signal x)‖ ^ 2 + 1 / ρ ≤ u ^ 2)
    (good : ¬ModerateObstruction (A.submatrix id (Fin.natAdd 3))
      (fun j => x (Fin.natAdd 3 j)) bucket u) :
    x ∈ pinUnion (fun c => moderateBranch (A.submatrix id (Fin.natAdd 3)) (pinData A y c)
      hρ (a c) bucket) := by
  apply mem_pinUnion
  refine moderate_exact _ _ hρ hu _ _ _ ?_ ?_
  · rw [show (A.submatrix id (Fin.natAdd 3)).toEuclideanLin = freeChannel A from rfl,
      true_pins_residual]
    exact noise
  · intro h
    constructor
    · exact fun j hj hj' hw => good ⟨h, Or.inl ⟨j, hj, hj', hw⟩⟩
    · exact fun S hS hs => lt_of_not_ge fun hw => good ⟨h, Or.inr ⟨S, hS, hs, hw⟩⟩

/-! ### The shifted feasibility problem in `cubic`, §§1–4 -/

open MimoAllSNR.ScaledNewton

abbrev Lift (p : ℕ) := Sq (Option (Fin p))

def estimate (T : Lift p) : Fin p → ℝ := fun i => T (some i) none

theorem sign_entries (x : Word p) : Signs (signs x) := by
  intro i
  cases hi : x i <;> simp [signs, sign, hi]

theorem signs_hamming (x a : Word p) : hammingDist (signs x) (signs a) = hammingDist x a := by
  have h (i : Fin p) : signs x i ≠ signs a i ↔ x i ≠ a i := by
    cases hx : x i <;> cases ha : a i <;> norm_num [signs, sign, hx, ha]
  simp only [hammingDist, h]

namespace Shifted

section Bounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem normSq_sub (v w : ι → ℝ) :
    normSq (v - w) ≤ 2 * (normSq v + normSq w) := by
  have h := normSq_nonneg (v + w)
  simp only [normSq, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  linarith

private theorem normSq_smul (a : ℝ) (v : ι → ℝ) : normSq (a • v) = a ^ 2 * normSq v := by
  rw [normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  rfl

private theorem cauchy (v w : ι → ℝ) : (v ⬝ᵥ w) ^ 2 ≤ normSq v * normSq w := by
  simpa only [normSq, dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ v w

private theorem dual_bound {A : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, normSq (A *ᵥ v) ≤ C * normSq v) (w : κ → ℝ) :
    normSq (Aᵀ *ᵥ w) ≤ C * normSq w := by
  let v := Aᵀ *ᵥ w
  have he : v ⬝ᵥ Aᵀ *ᵥ w = A *ᵥ v ⬝ᵥ w :=
    (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)
  have hsq : normSq v ^ 2 ≤ C * normSq v * normSq w := by
    refine (le_trans ?_ ((cauchy (A *ᵥ v) w).trans (mul_le_mul_of_nonneg_right
      (h v) (normSq_nonneg _))))
    exact (congrArg (· ^ 2) he).le
  rcases (normSq_nonneg v).eq_or_lt with hv | hv
  · exact hv.ge.trans (mul_nonneg hC (normSq_nonneg _))
  · exact (mul_le_mul_iff_right₀ hv).mp (by linarith only [hsq])

theorem psd_factor {P : Sq ι} (hp : P.PosSemidef) : ∃ U : Sq ι, P = U * Uᵀ := by
  classical
  open scoped MatrixOrder in
    have hs := (CFC.sqrt_nonneg P).posSemidef.isHermitian
    exact ⟨CFC.sqrt P, by rw [(isHermitian_iff_isSymm.mp hs).eq, CFC.sqrt_mul_sqrt_self P hp.nonneg]⟩

private theorem congruence_psd {P : Sq ι} (hp : P.PosSemidef) (A : Matrix κ ι ℝ) :
    (A * P * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hp.mul_mul_conjTranspose_same A

private theorem trace_gram (A : Matrix κ ι ℝ) :
    (A * Aᵀ).trace = ∑ j, normSq (A.col j) := by
  rw [trace_mul_comm]
  rfl

private theorem transport_trace {A : Matrix κ ι ℝ} {R P : Sq ι} {C : ℝ}
    (h : ∀ v, normSq (A *ᵥ v) ≤ C * normSq (R *ᵥ v)) (hp : P.PosSemidef) :
    (A * P * Aᵀ).trace ≤ C * (whiten R P).trace := by
  obtain ⟨U, rfl⟩ := psd_factor hp
  rw [whiten, ← Matrix.mul_assoc A, Matrix.mul_assoc (A * U), ← transpose_mul,
    ← Matrix.mul_assoc R, Matrix.mul_assoc (R * U), ← transpose_mul,
    trace_gram, trace_gram, Finset.mul_sum]
  simp only [col_mul_eq_mulVec_col]
  exact sum_le_sum fun i _ => h (U.col i)

private theorem column_bound {P : Sq ι} (hp : P.PosSemidef) (R : Sq ι) (i : ι) :
    normSq (R *ᵥ P.col i) ≤ (whiten R P).trace * P i i := by
  obtain ⟨U, rfl⟩ := psd_factor hp
  rw [whiten, ← Matrix.mul_assoc, Matrix.mul_assoc (R * U), ← transpose_mul,
    col_mul_eq_mulVec_col, mulVec_mulVec, trace, Finset.sum_mul]
  exact sum_le_sum fun j _ => by
    simpa only [sq] using! cauchy ((R * U) j) (Uᵀ.col i)

end Bounds

def F (x : Word p) : Matrix (Fin p) (Option (Fin p)) ℝ :=
  appendMinus (1 : Mat p p) (signs x)

def errorPart (x : Word p) (U : Lift p) : Mat p p := (1 / 4 : ℝ) • (F x * U * (F x)ᵀ)

theorem error_diag (x : Word p) {T : Lift p} (hs : Tᵀ = T) (hd : T.diag = 1) (i : Fin p) :
    errorPart x T i i = sign (x i) * discrepancy x (estimate T) i := by
  have h₁ : T (some i) (some i) = 1 := congrFun hd (some i)
  have h₂ : T none none = 1 := congrFun hd none
  have h₃ : T none (some i) = T (some i) none := congrFun (congrFun hs (some i)) none
  simp [errorPart, F, appendMinus, mul_apply, Fintype.sum_option, Matrix.one_apply,
    h₁, h₂, h₃, discrepancy_apply, estimate, signs]
  nlinarith [sign_sq (x i)]

theorem error_vector (x : Word p) {T : Lift p} (hd : T.diag = 1) :
    discrepancy x (estimate T) = (-(1 / 2) : ℝ) • (F x *ᵥ T.col none) := by
  have h₀ : T.col none none = 1 := congrFun hd none
  rw [F, appendMinus_mulVec, one_mulVec, h₀, one_smul, neg_smul, ← smul_neg, neg_sub]
  rfl

variable {B : Mat n p} {y : Vec n} {u z r : ℝ} {R X : Lift p}

theorem normSq_euclid (v : Fin p → ℝ) : normSq v = ‖euclid v‖ ^ 2 := by
  rw [euclid_sq]
  simp only [normSq, dotProduct, sq]

theorem trial_bounds (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hk : 0 < k) (hr : 0 < r) (v : Option (Fin p) → ℝ) :
    normSq (B *ᵥ (v ∘ some) - v none • (fun i => y i)) ≤ r ^ 2 * normSq (R *ᵥ v) ∧
    normSq (v ∘ some - v none • signs a) ≤ 4 * k * normSq (R *ᵥ v) ∧
    v none ^ 2 ≤ normSq (R *ᵥ v) := by
  have he : normSq (R *ᵥ v) = v ⬝ᵥ trialGram B (fun i => y i) (signs a) r k *ᵥ v := by
    rw [normSq, ← dotProduct_transpose_mulVec, mulVec_mulVec, hR]
  rw [he, trialGram_form]
  have hc := div_nonneg (normSq_nonneg (B *ᵥ (v ∘ some) - v none • (fun i => y i)))
    (sq_nonneg r)
  have hd := div_nonneg (normSq_nonneg (v ∘ some - v none • signs a))
    (show (0 : ℝ) ≤ 4 * k by positivity)
  refine ⟨?_, ?_, by linarith [sq_nonneg (v none)]⟩
  · rw [mul_comm (r ^ 2), ← div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (v none)]
  · rw [mul_comm (4 * (k : ℝ)), ← div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (v none)]

theorem F_bound (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hk : 0 < k) (hr : 0 < r) (ha : hammingDist x a ≤ k) (v : Option (Fin p) → ℝ) :
    normSq (F x *ᵥ v) ≤ 16 * k * normSq (R *ᵥ v) := by
  obtain ⟨_, hv, he⟩ := trial_bounds hR hk hr v
  have hd : normSq (signs x - signs a) ≤ 4 * k := by
    rw [signs_normSq (sign_entries x) (sign_entries a), signs_hamming]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)
  rw [F, appendMinus_mulVec, one_mulVec,
    show v ∘ some - v none • signs x =
      (v ∘ some - v none • signs a) - v none • (signs x - signs a) by rw [smul_sub]; abel]
  refine (normSq_sub _ _).trans ?_
  rw [normSq_smul]
  linarith [mul_le_mul he hd (normSq_nonneg _) (normSq_nonneg _)]

theorem BF_bound (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hk : 0 < k) (hr : 0 < r) (hru : r ≤ 2 * u)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u) (v : Option (Fin p) → ℝ) :
    normSq ((B * F x) *ᵥ v) ≤ 10 * u ^ 2 * normSq (R *ᵥ v) := by
  obtain ⟨hv, _, he⟩ := trial_bounds hR hk hr v
  have hd : normSq (B *ᵥ signs x - (fun i => y i)) ≤ u ^ 2 := by
    rw [normSq_euclid]
    rw [norm_sub_rev] at hnoise
    exact pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  rw [← mulVec_mulVec, F, appendMinus_mulVec, one_mulVec, mulVec_sub, mulVec_smul,
    show B *ᵥ (v ∘ some) - v none • (B *ᵥ signs x) =
      (B *ᵥ (v ∘ some) - v none • (fun i => y i)) -
      v none • (B *ᵥ signs x - (fun i => y i)) by rw [smul_sub]; abel]
  refine (normSq_sub _ _).trans ?_
  rw [normSq_smul]
  linarith [mul_le_mul he hd (normSq_nonneg _) (normSq_nonneg _),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hru 2) (normSq_nonneg (R *ᵥ v))]

private theorem last_le_trace {P : Lift p}
    (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k) (hp : P.PosSemidef) :
    P none none ≤ (whiten R P).trace := by
  rw [trial_trace hR]
  exact le_add_of_nonneg_left (add_nonneg
    (div_nonneg (congruence_psd hp _).trace_nonneg (sq_nonneg _))
    (div_nonneg (congruence_psd hp _).trace_nonneg (by positivity)))

private theorem signed_column_bound {P N : Lift p}
    (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hp : P.PosSemidef) (hn : N.PosSemidef) (ht : (whiten R (P + N)).trace ≤ 7) :
    normSq (R *ᵥ (P - N).col none) ≤ 98 := by
  have hp₀ : 0 ≤ (whiten R P).trace := (congruence_psd hp R).trace_nonneg
  have hn₀ : 0 ≤ (whiten R N).trace := (congruence_psd hn R).trace_nonneg
  have hp' := (column_bound hp R none).trans
    (mul_le_mul_of_nonneg_left (last_le_trace hR hp) hp₀)
  have hn' := (column_bound hn R none).trans
    (mul_le_mul_of_nonneg_left (last_le_trace hR hn) hn₀)
  have he : (whiten R P).trace + (whiten R N).trace ≤ 7 := by
    simpa only [whiten, Matrix.mul_add, Matrix.add_mul, trace_add] using ht
  change normSq (R *ᵥ (P.col none - N.col none)) ≤ _
  rw [mulVec_sub]
  refine (normSq_sub _ _).trans ?_
  nlinarith [mul_nonneg hp₀ hn₀, pow_le_pow_left₀ (add_nonneg hp₀ hn₀) he 2]

theorem negative_bound (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hk : 0 < k) (hr : 0 < r) (ha : hammingDist x a ≤ k)
    (hc : z ≤ shiftCap (Option (Fin p))) (v : Fin p → ℝ) :
    v ⬝ᵥ errorPart x (whiten R⁻¹ (z • 1)) *ᵥ v ≤ 4 * k / (p + 1) * normSq v := by
  let A := F x * R⁻¹
  have hu := isUnit_of_factor (trialGram_posDef B (fun i => y i) (signs a)
    (by exact_mod_cast hk : (0 : ℝ) < k)) hR
  have hA (w) : normSq (A *ᵥ w) ≤ 16 * k * normSq w := by
    have h := F_bound hR hk hr ha (R⁻¹ *ᵥ w)
    rwa [mulVec_mulVec, mulVec_mulVec, R.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hu),
      one_mulVec] at h
  have he : errorPart x (whiten R⁻¹ (z • 1)) = ((1 / 4 : ℝ) * z) • (A * Aᵀ) := by
    simp [errorPart, whiten, A, Matrix.mul_assoc, smul_smul]
  simp only [shiftCap, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hc
  rw [he, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    ← dotProduct_transpose_mulVec]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (dual_bound (by positivity) hA v) (normSq_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The signed version of (2). Only the two parts are PSD. In particular
the difference is not assumed to dominate the rank-one error vector. -/
def Witness (B : Mat n p) (x : Word p) (k : ℕ) (u : ℝ) : Prop :=
  ∃ (d : Fin p → ℝ) (P N : Mat p p), P.PosSemidef ∧ N.PosSemidef ∧
    (∀ i, (P - N) i i = sign (x i) * d i) ∧
    (k : ℝ) / 8 ≤ ‖euclid d‖ ^ 2 ∧ ‖euclid d‖ ^ 2 ≤ 392 * k ∧
    ‖B.toEuclideanLin (euclid d)‖ ^ 2 ≤ 245 * u ^ 2 ∧
    (P + N).trace ≤ 28 * k ∧ energy B (P + N) ≤ 35 * u ^ 2 / 2 ∧
    ∀ v : Fin p → ℝ, v ⬝ᵥ N *ᵥ v ≤ 4 * k / (p + 1) * normSq v

/-- The original PSD obstruction is a special case, not conversely.
Domination of `ddᵀ` supplies the vector residual bound in this case. -/
theorem Witness.of_shrinking (h : ShrinkingWitness B x k u) : Witness B x k u := by
  obtain ⟨d, Y, hY, hd, hl, hu, ht, he⟩ := h
  have hp : (vecMulVec d d).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star d
  have hpos : Y.PosSemidef := by simpa using hY.add hp
  have hb := energy_nonneg B hY
  rw [energy, Matrix.mul_sub, Matrix.sub_mul, trace_sub] at hb
  change 0 ≤ energy B Y - energy B (vecMulVec d d) at hb
  rw [energy_rankOne] at hb
  refine ⟨d, Y, 0, hpos, PosSemidef.zero, by simpa using hd, hl, by linarith,
    by linarith [sq_nonneg u], by rw [add_zero]; linarith,
    by rw [add_zero]; linarith [sq_nonneg u], fun v => ?_⟩
  rw [zero_mulVec, dotProduct_zero]
  exact mul_nonneg (by positivity) (normSq_nonneg _)

/-- Also covers premature successes: the actual residual need not be below
the trial radius. Only `r ≤ 2u` and the certificate for this trial are used. -/
theorem halving_or_witness (hR : Rᵀ * R = trialGram B (fun i => y i) (signs a) r k)
    (hc : Certificate (frame R) X z) (hk : 0 < k) (hr : 0 < r) (hru : r ≤ 2 * u)
    (ha : hammingDist x a ≤ k) (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u) :
    let T := whiten R⁻¹ (X - z • 1)
    hammingDist x (rounding (estimate T)) ≤ k / 2 ∨ Witness B x k u := by
  intro T
  refine or_iff_not_imp_left.mpr fun herr => ?_
  obtain ⟨hX, hz, hcap, hd, ht⟩ := hc
  let U := whiten R⁻¹ X
  let V := whiten R⁻¹ (z • 1)
  have hu := isUnit_of_factor (trialGram_posDef B (fun i => y i) (signs a)
    (by exact_mod_cast hk : (0 : ℝ) < k)) hR
  have hU : U.PosSemidef := congruence_psd hX.posSemidef _
  have hV : V.PosSemidef := congruence_psd (PosSemidef.one.smul hz.le) _
  have he : T = U - V := by simp only [T, U, V, whiten, Matrix.mul_sub, Matrix.sub_mul]
  have hsym : Tᵀ = T := by
    rw [he, transpose_sub, (isHermitian_iff_isSymm.mp hU.isHermitian).eq,
      (isHermitian_iff_isSymm.mp hV.isHermitian).eq]
  have hdiag : T.diag = 1 := by
    simp only [moments, frame, transpose_transpose] at hd
    exact hd
  have htrace : (whiten R (U + V)).trace ≤ 7 := by
    have hd' : (1 : ℝ) ≤ Fintype.card (Option (Fin p)) := by simp
    have hm := (le_div_iff₀ (by positivity)).mp hcap
    have hz' := mul_le_mul_of_nonneg_left hd' hz.le
    rw [show whiten R (U + V) = whiten R U + whiten R V by
      simp only [whiten, Matrix.mul_add, Matrix.add_mul]]
    unfold U V
    rw [whiten_unwhiten hu, whiten_unwhiten hu, trace_add, trace_smul, trace_one, smul_eq_mul]
    linarith
  have hcol : normSq (R *ᵥ T.col none) ≤ 98 := by
    rw [he]
    exact signed_column_bound hR hU hV htrace
  have hsum : errorPart x U + errorPart x V =
      (1 / 4 : ℝ) • (F x * (U + V) * (F x)ᵀ) := by
    simp only [errorPart, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hF := F_bound hR hk hr ha
  have hBF := BF_bound hR hk hr hru hnoise
  refine ⟨discrepancy x (estimate T), errorPart x U, errorPart x V,
    (congruence_psd hU _).smul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    (congruence_psd hV _).smul (by norm_num : (0 : ℝ) ≤ 1 / 4), ?_,
    discrepancy_large_of_failed_half (lt_of_not_ge herr), ?_, ?_, ?_, ?_,
    negative_bound hR hk hr ha hcap⟩
  · have hsub : errorPart x U - errorPart x V = errorPart x T := by
      simp only [he, errorPart, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    rw [hsub]
    exact error_diag x hsym hdiag
  · rw [← normSq_euclid, error_vector x hdiag, normSq_smul]
    linarith [(hF (T.col none)).trans (mul_le_mul_of_nonneg_left hcol (by positivity))]
  · change ‖euclid (B *ᵥ discrepancy x (estimate T))‖ ^ 2 ≤ _
    rw [← normSq_euclid, error_vector x hdiag, mulVec_smul, normSq_smul, mulVec_mulVec]
    linarith [(hBF (T.col none)).trans (mul_le_mul_of_nonneg_left hcol (by positivity))]
  · rw [hsum, trace_smul, smul_eq_mul]
    linarith [(transport_trace hF (hU.add hV)).trans
      (mul_le_mul_of_nonneg_left htrace (by positivity))]
  · have henergy : energy B (errorPart x U + errorPart x V) =
        (1 / 4 : ℝ) * (B * F x * (U + V) * (B * F x)ᵀ).trace := by
      simp only [energy, hsum, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
        transpose_mul, Matrix.mul_assoc]
    rw [henergy]
    linarith [(transport_trace hBF (hU.add hV)).trans
      (mul_le_mul_of_nonneg_left htrace (by positivity))]

/-! ### Capped Newton trials and the two-counter loop (`cubic`, §§3–4) -/

def radius (n : ℕ) (ρ : ℝ) (j : ℕ) : ℝ := Real.sqrt (2 ^ j * (n : ℝ)) / Real.sqrt ρ

def radiusCap (n : ℕ) : ℕ := 8 * Nat.clog 2 n

def noiseRadius (n : ℕ) (ρ w : ℝ) : ℝ := (Real.sqrt n + w) / Real.sqrt ρ

theorem radius_next (n : ℕ) (ρ : ℝ) (j : ℕ) : radius n ρ (j + 1) ≤ 2 * radius n ρ j := by
  rw [radius, radius, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity), pow_succ]
  exact ⟨by positivity, by nlinarith [show 0 ≤ (2 : ℝ) ^ j * n by positivity]⟩

theorem radius_last {w ρ : ℝ} (hn : w ^ 2 ≤ (n : ℝ) ^ 9) :
    w / Real.sqrt ρ ≤ radius n ρ (radiusCap n) := by
  refine div_le_div_of_nonneg_right (le_of_sq_le_sq ?_ (by positivity)) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), radiusCap, Nat.mul_comm 8, pow_mul]
  have h : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
  rw [show (n : ℝ) ^ 9 = (n : ℝ) ^ 8 * n from pow_succ _ _] at hn
  exact hn.trans (by gcongr)

def weightLimit (p : ℕ) :=
  2 * (Fintype.card (Option (Fin p)) : ℝ) * barrier (Option (Fin p))

def halt (V : Lift p) (i : ℕ) : Prop :=
  ¬frobSq (seed V) ≤ (301 / 100) ^ 2 ∨ (path V i).z ≤ shiftCap (Option (Fin p)) ∨
    weightLimit p < pathWeight (Option (Fin p)) i

theorem halt_exists (V : Lift p) : ∃ i, halt V i := by
  let I := Option (Fin p)
  have hμ : 0 < barrier I / startShift I := by unfold barrier startShift; positivity
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1 + increment I by unfold increment barrier; simp only [lt_add_iff_pos_right]; positivity)
  obtain ⟨j, hj⟩ := (ht.eventually (Filter.eventually_gt_atTop (weightLimit p /
    (barrier I / startShift I)))).exists
  exact ⟨j, Or.inr (Or.inr ((div_lt_iff₀' hμ).mp hj))⟩

abbrev Iterations (p : ℕ) := {i : ℕ // ∀ j < i, pathWeight (Option (Fin p)) j ≤ weightLimit p}

def stop (V : Lift p) : Iterations p := by
  classical
  exact ⟨Nat.find (halt_exists V), fun j hj => le_of_not_gt fun h =>
    Nat.find_min (halt_exists V) hj (Or.inr (Or.inr h))⟩

theorem stop_spec (V : Lift p) : halt V (stop V).val := by
  classical
  exact Nat.find_spec (halt_exists V)

def reply (R : Lift p) (i : ℕ) : Option (Word p) := by
  classical
  let Z := path (frame R) i
  exact if frobSq (seed (frame R)) ≤ (301 / 100) ^ 2 ∧ Z.z ≤ shiftCap (Option (Fin p)) then
    some (rounding (estimate (whiten R⁻¹ (Z.X - Z.z • 1)))) else none

/-- A rejected trial proves the current radius is too small. An accepted trial
can occur before the true residual is reached, so only the soundness direction
of the path theorem is used in that case. -/
theorem reply_spec {i : ℕ} (hR : Rᵀ * R = trialGram B (fun j => y j) (signs a) r k)
    (tr : halt (frame R) i)
    (hk : 0 < k) (hr : 0 < r) (hru : r ≤ 2 * u) (ha : hammingDist x a ≤ k)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u) (good : ¬Witness B x k u) :
    match reply R i with
    | none => r < ‖y - B.toEuclideanLin (signal x)‖
    | some b => hammingDist x b ≤ k / 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := frame_isUnit (isUnit_of_factor (trialGram_posDef _ _ _ hk') hR)
  unfold reply
  dsimp only
  by_cases h : frobSq (seed (frame R)) ≤ (301 / 100) ^ 2 ∧
      (path (frame R) i).z ≤ shiftCap (Option (Fin p))
  · rw [ite_eq_left h]
    have hc := path_centered hV h.1 i
    have hc' := (scaled_feasibility_iff _ _ _).mpr
      ⟨hc.1.1, hc.1.2.1, h.2, _, hc.1.2.2.le, hc.2.1⟩
    exact (halving_or_witness hR hc' hk hr hru ha hnoise).resolve_right good
  · rw [ite_eq_right h]
    change r < _
    by_contra! hn
    have hres : normSq (B *ᵥ signs x - (fun j => y j)) ≤ r ^ 2 := by
      rw [normSq_euclid]
      rw [norm_sub_rev] at hn
      exact pow_le_pow_left₀ (norm_nonneg _) hn _
    obtain ⟨_, hm, ht⟩ := word_comparator hR (sign_entries x) (sign_entries a) hr hk' hres
      (by rw [signs_hamming]; exact_mod_cast ha)
    rw [wordLift, whiten_rankOne] at hm ht
    have hf : frobSq (seed (frame R)) ≤ (301 / 100) ^ 2 :=
      (valid_initial_norm (solve_spec (initialGram_posDef hV) 1) hm ht).trans (by norm_num)
    apply h
    refine ⟨hf, ?_⟩
    rcases tr with ht' | ht' | ht'
    · exact (ht' hf).elim
    · exact ht'
    · exact (valid_trial_stops hV hm ht ht'.le).2.2.1

variable (B : Mat n p) (y : Vec n) (ρ : ℝ)

def call (a : Word p) (k j : ℕ) (hk : 0 < k) : Option (Word p) × Iterations p :=
  let R := (factor_of_posDef (trialGram_posDef B (fun i => y i) (signs a) (r := radius n ρ j)
    (show (0 : ℝ) < k by exact_mod_cast hk))).choose
  let t := stop (frame R)
  (reply R t.val, t)

theorem call_spec (hn : 0 < n) (hρ : 0 < ρ) {j : ℕ} (hk : 0 < k)
    (hr : radius n ρ j ≤ 2 * u) (ha : hammingDist x a ≤ k)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u) (good : ¬Witness B x k u) :
    match (call B y ρ a k j hk).1 with
    | none => radius n ρ j < ‖y - B.toEuclideanLin (signal x)‖
    | some b => hammingDist x b ≤ k / 2 := by
  let t := factor_of_posDef (trialGram_posDef B (fun i => y i) (signs a) (r := radius n ρ j)
    (show (0 : ℝ) < k by exact_mod_cast hk))
  exact reply_spec t.choose_spec.2 (stop_spec _) hk (by unfold radius; positivity) hr ha hnoise good

def run : ℕ → Word p → ℕ → ℕ → Word p × List (Iterations p)
  | 0, a, _, _ => (a, [])
  | f + 1, a, k, j =>
    if h : smallBucketCount n / 4 < k ∧ j ≤ radiusCap n then
      let t := call B y ρ a k j (by omega)
      let out := match t.1 with
        | none => run f a k (j + 1)
        | some b => run f b (k / 2) j
      (out.1, t.2 :: out.2)
    else (a, [])

private theorem half_count (hk : 1 < k) : Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) hk]
  have := Nat.clog_mono_right 2 (show k / 2 ≤ (k + 2 - 1) / 2 by omega)
  omega

/-- Each list entry is the actual path length, including for a rejected trial. -/
theorem run_count (f : ℕ) (a : Word p) (k j : ℕ) :
    (run B y ρ f a k j).2.length ≤ radiusCap n + 1 - j + Nat.clog 2 k := by
  induction f generalizing a k j with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    rw [run]
    split
    · rename_i h
      have hk : 1 < k := by unfold smallBucketCount at h; omega
      dsimp only
      cases (call B y ρ a k j (by omega)).1 with
      | none =>
        exact (Nat.add_le_add_right (ih a k (j + 1)) 1).trans (by omega)
      | some b =>
        exact (Nat.add_le_add_right (ih b (k / 2) j) 1).trans (by have := half_count hk; omega)
    · exact Nat.zero_le _

theorem run_correct (hdim : p + 3 = n) (hρ : 0 < ρ)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (hcap : ‖y - B.toEuclideanLin (signal x)‖ ≤ radius n ρ (radiusCap n))
    (good : ∀ l, smallBucketCount n / 4 < l → l ≤ p → ¬Witness B x l u)
    {f j : ℕ} (hf : radiusCap n + 1 - j + Nat.clog 2 k ≤ f)
    (hj : j ≤ radiusCap n) (hr : radius n ρ j ≤ 2 * u)
    (hk : k ≤ p) (ha : hammingDist x a ≤ k) :
    hammingDist x (run B y ρ f a k j).1 ≤ smallBucketCount n / 4 := by
  induction f generalizing a k j with
  | zero => omega
  | succ f ih =>
    rw [run]
    split
    · rename_i h
      have hk' : 1 < k := by unfold smallBucketCount at h; omega
      have hc := call_spec B y ρ (by omega) hρ (show 0 < k by omega) hr ha hnoise (good k h.1 hk)
      dsimp only
      cases he : (call B y ρ a k j (by omega)).1 with
      | none =>
        rw [he] at hc
        change radius n ρ j < _ at hc
        have hj' : j < radiusCap n := lt_of_le_of_ne hj (fun h' => by
          rw [h'] at hc
          exact hc.not_ge hcap)
        exact ih (by omega) hj' ((radius_next n ρ j).trans
          (mul_le_mul_of_nonneg_left (hc.le.trans hnoise) (by norm_num))) hk ha
      | some b =>
        rw [he] at hc
        have ht := half_count hk'
        exact ih (by omega) hj hr (by omega) hc
    · rename_i h
      change hammingDist x a ≤ _
      omega

def partition (p n : ℕ) : Fin p → Fin (smallBucketCount n) :=
  balanced p (by unfold smallBucketCount; omega)

def branch (a : Word p) : Finset (Word p) :=
  terminalList B y ∪ bucketList B y (run B y ρ (9 * Nat.clog 2 n + 1) a p 0).1 (partition p n)

def Obstruction (B : Mat n p) (x : Word p) (u : ℝ) : Prop :=
  B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧
    ((∃ k, smallBucketCount n / 4 < k ∧ k ≤ p ∧ Witness B x k u) ∨
      ∃ S ∈ selections (smallBucketCount n), let s := freeSet (partition p n) S
        2 ≤ s.card ∧ (subchannel B s).toEuclideanLin.singularValues (s.card - 2) ≤ 4 * u)

theorem branch_exact (hdim : p + 3 = n) (hρ : 0 < ρ) (x a : Word p)
    (hnoise : ‖y - B.toEuclideanLin (signal x)‖ ≤ u)
    (hfloor : radius n ρ 0 ≤ u)
    (hcap : ‖y - B.toEuclideanLin (signal x)‖ ≤ radius n ρ (radiusCap n))
    (good : ¬Obstruction B x u) : x ∈ branch B y ρ a := by
  rcases lt_or_ge (4 * u) (B.toEuclideanLin.singularValues (p - 2)) with h | h
  · exact mem_union_left _ (terminal_exact _ _ _ hnoise fun _ => h)
  refine mem_union_right _ (bucket_exact _ _ _ ?_ hnoise ?_)
  · refine run_correct B y ρ hdim hρ hnoise hcap
      (fun k hl hk hw => good ⟨h, Or.inl ⟨k, hl, hk, hw⟩⟩) ?_ (Nat.zero_le _) ?_ le_rfl ?_
    · unfold radiusCap
      have := Nat.clog_mono_right 2 (show p ≤ n by omega)
      omega
    · linarith [(norm_nonneg _).trans hnoise]
    · simpa using (hammingDist_le_card_fintype (x := x) (y := a))
  · exact fun S hS hs => lt_of_not_ge fun hb => good ⟨h, Or.inr ⟨S, hS, hs, hb⟩⟩

def pinned (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (a : Word 3 → Word p) :
    Finset (Word (3 + p)) :=
  pinUnion fun c => branch (A.submatrix id (Fin.natAdd 3)) (pinData A v c) ρ (a c)

theorem card_pinned (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (a : Word 3 → Word p) :
    (pinned ρ A v a).card ≤ 8 * ((1 + max 16 (4 * Nat.clog 2 (3 + p))) * (p + 1)) := by
  refine card_pinUnion _ fun c => ?_
  rw [add_mul, one_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_terminalList _ _)
    ((card_bucketList _ _ _ _).trans (Nat.mul_le_mul_right _ (small_selections_count _))))

theorem pinned_exact (A : Mat (3 + p) (3 + p)) (v : Vec (3 + p)) (a : Word 3 → Word p)
    (x : Word (3 + p)) (hρ : 0 < ρ) {w : ℝ} (hw : w ^ 2 ≤ ((3 + p : ℕ) : ℝ) ^ 9)
    (hnoise : ‖v - A.toEuclideanLin (signal x)‖ = w / Real.sqrt ρ)
    (good : ¬Obstruction (A.submatrix id (Fin.natAdd 3))
      (fun j => x (Fin.natAdd 3 j)) (noiseRadius (3 + p) ρ w)) :
    x ∈ pinned ρ A v a := by
  have hw₀ : 0 ≤ w / Real.sqrt ρ := hnoise ▸ norm_nonneg _
  have hn := true_pins_residual A v x
  rw [← hn] at hnoise
  refine mem_pinUnion _ _ (branch_exact _ _ _ (by omega) hρ _ _ ?_ ?_
    (hnoise.le.trans (radius_last hw)) good)
  · exact hnoise.le.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · simp only [radius, pow_zero, one_mul, noiseRadius, add_div]
    exact le_add_of_nonneg_right hw₀

/-! ### Measurability of the actual adaptive trials -/

local instance matrixSecondCountable (ι : Type*) [Fintype ι] :
    SecondCountableTopology (Sq ι) := inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))

section MeasurablePath

variable {ι Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_transpose {A : Ω → Sq ι} (ha : Measurable A) :
    Measurable fun t => (A t)ᵀ := Matrix.measurable_iff.mpr fun _ _ => ha.eval_matrix

variable [Fintype ι]

private theorem measurable_mv {A : Ω → Sq ι} {b : Ω → ι → ℝ}
    (ha : Measurable A) (hb : Measurable b) : Measurable fun t => A t *ᵥ b t := by
  refine Measurable.of_eval fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun _ _ => ha.eval_matrix.mul hb.eval

private theorem measurable_frob {A : Ω → Sq ι} (ha : Measurable A) :
    Measurable fun t => frobSq (A t) := by
  have hf : Continuous (frobSq (ι := ι)) := by unfold frobSq; fun_prop
  exact hf.measurable.comp ha

variable [DecidableEq ι]

private theorem measurable_synth {V : Ω → Sq ι} {q : Ω → ι → ℝ}
    (hv : Measurable V) (hq : Measurable q) : Measurable fun t => synth (V t) (q t) := by
  have hd : Measurable (fun t => diagonal (q t)) :=
    (show Continuous (diagonal (n := ι) (α := ℝ)) by fun_prop).measurable.comp hq
  exact measurable_matrix_product (measurable_matrix_product hv hd) (measurable_transpose hv)

private theorem measurable_seed {V : Ω → Sq ι} (hv : Measurable V) :
    Measurable fun t => seed (V t) := by
  have hg := measurable_matrix_product (measurable_transpose hv) hv
  have hi : Measurable fun t => initialGram (V t) :=
    Matrix.measurable_iff.mpr fun _ _ => hg.eval_matrix.mul hg.eval_matrix
  exact measurable_synth hv (measurable_mv (measurable_matrix_inverse.comp hi) measurable_const)

private theorem measurable_multiplier {V : Ω → Sq ι} {Z : Ω → Block ι} (hv : Measurable V)
    (hx : Measurable fun t => (Z t).X) (hz : Measurable fun t => (Z t).z)
    (hs : Measurable fun t => (Z t).s) (μ : ℝ) :
    Measurable fun t => multiplier (V t) (Z t) μ := by
  have hG := measurable_matrix_product (measurable_transpose hv) hv
  have hc : Measurable fun t => coeff (V t) := by
    refine Measurable.of_eval fun i => ?_
    cases i
    · exact measurable_const
    · exact hG.eval_matrix
  have hXV := measurable_matrix_product hx hv
  have hT := measurable_matrix_product (measurable_transpose hXV) hXV
  have hU := measurable_matrix_product (measurable_matrix_product (measurable_transpose hv) hx) hv
  have hcore : Measurable fun t => core (V t) (Z t) := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    cases i <;> cases j
    · exact (measurable_frob hx).add (hs.pow_const 2)
    · exact hT.eval_matrix
    · exact hT.eval_matrix
    · exact hU.eval_matrix.pow_const 2
  have hN : Measurable fun t => newtonMatrix (V t) (Z t) := by
    have ho : Measurable fun t => vecMulVec (coeff (V t)) (coeff (V t)) :=
      Matrix.measurable_iff.mpr fun _ _ => hc.eval.mul hc.eval
    exact hcore.add ((hz.pow_const 2).smul ho)
  have hr : Measurable fun t => newtonRhs (V t) (Z t) μ :=
    measurable_const.add ((measurable_const.mul (hz.pow_const 2)).smul hc)
  exact measurable_mv (measurable_matrix_inverse.comp hN) hr

private theorem measurable_path {V : Ω → Sq ι} (hv : Measurable V) (j : ℕ) :
    (Measurable fun t => (path (V t) j).X) ∧ (Measurable fun t => (path (V t) j).z) ∧
      (Measurable fun t => (path (V t) j).s) := by
  induction j with
  | zero =>
    have hw := measurable_seed hv
    have ht : Measurable fun t => (seed (V t)).trace :=
      (show Continuous (Matrix.trace (n := ι) (R := ℝ)) by fun_prop).measurable.comp hw
    simp only [path, startPoint]
    exact ⟨hw.add measurable_const, measurable_const, measurable_const.sub ht⟩
  | succ j ih =>
    obtain ⟨hx, hz, hs⟩ := ih
    let μ := pathWeight ι (j + 1)
    let q := fun t => multiplier (V t) (path (V t) j) μ
    have hq : Measurable q :=
      measurable_multiplier (Z := fun t => path (V t) j) hv hx hz hs μ
    have hq₀ : Measurable fun t => q t none := hq.eval
    have hq' : Measurable fun t => q t ∘ some := Measurable.of_eval fun _ => hq.eval
    have hD : Measurable fun t => (dual (V t) μ (q t)).X :=
      (measurable_synth hv hq').add (hq₀.smul measurable_const)
    have hc : Measurable fun t => coeff (V t) := by
      refine Measurable.of_eval fun i => ?_
      cases i
      · exact measurable_const
      · exact (measurable_matrix_product (measurable_transpose hv) hv).eval_matrix
    have ha : Measurable fun t => q t ⬝ᵥ coeff (V t) :=
      Finset.measurable_sum _ fun _ _ => hq.eval.mul hc.eval
    have hdz : Measurable fun t => (dual (V t) μ (q t)).z := measurable_const.add ha.neg
    simp only [path, newtonStep, afterStep, displacement, sandwich]
    exact ⟨hx.add (hx.sub (measurable_matrix_product (measurable_matrix_product hx hD) hx)),
      hz.add (hz.sub ((hz.pow_const 2).mul hdz)), hs.add (hs.sub ((hs.pow_const 2).mul hq₀))⟩

end MeasurablePath

section MeasurableTrial

local instance optionMeasurable (p : ℕ) : MeasurableSpace (Option (Word p)) := ⊤

local instance optionSingleton (p : ℕ) : MeasurableSingletonClass (Option (Word p)) :=
  ⟨fun _ => trivial⟩

private theorem measurable_frame : Measurable (frame (ι := Option (Fin p))) :=
  measurable_transpose measurable_matrix_inverse

private theorem measurable_stop :
    Measurable fun R : Lift p => (stop (frame R)).val := by
  classical
  have hf := measurable_frame (p := p)
  have hs := measurable_frob (measurable_seed hf)
  refine measurable_find (fun R => halt_exists (frame R)) fun j => ?_
  exact (measurableSet_le hs measurable_const).compl.union
    ((measurableSet_le (measurable_path hf j).2.1 measurable_const).union
      (Measurable.setOf measurable_const))

private theorem measurable_stopped_reply :
    Measurable fun R : Lift p => reply R (stop (frame R)).val := by
  classical
  have hf := measurable_frame (p := p)
  have hs := measurable_frob (measurable_seed hf)
  have hpath := measurable_path hf
  refine measurable_switch measurable_stop (fun j R => reply R j) fun j => ?_
  obtain ⟨hx, hz, _⟩ := hpath j
  have hw : Measurable fun R : Lift p =>
      (path (frame R) j).X - (path (frame R) j).z • 1 := hx.sub (hz.smul measurable_const)
  have hi := measurable_matrix_inverse (ι := Option (Fin p))
  have ht := measurable_matrix_product (measurable_matrix_product hi hw) (measurable_transpose hi)
  have he : Measurable (estimate (p := p)) := Measurable.of_eval fun _ => Matrix.measurable_apply
  exact Measurable.ite ((measurableSet_le hs measurable_const).inter
    (measurableSet_le hz measurable_const))
    ((measurable_of_finite (some (α := Word p))).comp (measurable_rounding.comp (he.comp ht)))
    measurable_const

private theorem stopped_reply_eq {R S : Lift p} (hr : IsUnit R) (he : Sᵀ * S = Rᵀ * R) :
    (reply R (stop (frame R)).val, (stop (frame R)).val) =
      (reply S (stop (frame S)).val, (stop (frame S)).val) := by
  classical
  have h (i : ℕ) : halt (frame S) i ↔ halt (frame R) i := by
    obtain ⟨hf, hz, _⟩ := factor_path_eq hr he i
    rw [halt, halt, hf, hz]
  have hj : (stop (frame S)).val = (stop (frame R)).val :=
    le_antisymm (Nat.find_min' _ ((h _).mpr (stop_spec _)))
      (Nat.find_min' _ ((h _).mp (stop_spec _)))
  rw [hj]
  obtain ⟨hf, hz, hm⟩ := factor_path_eq hr he (stop (frame R)).val
  rw [hz] at hm
  simp only [reply, hf, hz, hm]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem measurable_call (a : Word p) (k j : ℕ) (hk : 0 < k) :
    Measurable fun t : Mat n p × Vec n =>
      ((call t.1 t.2 ρ a k j hk).1, (call t.1 t.2 ρ a k j hk).2.val) := by
  let P := fun t : Mat n p × Vec n =>
    trialGram t.1 (fun i => t.2 i) (signs a) (radius n ρ j) k
  have hc : Continuous (fun t : Mat n p × Vec n => appendMinus t.1 (fun i => t.2 i)) := by
    refine continuous_matrix fun i l => ?_
    cases l
    · exact (show Continuous (fun t : Mat n p × Vec n => t.2 i) by fun_prop).neg
    · exact continuous_fst.matrix_elem _ _
  have hp : Continuous P := by
    unfold P trialGram
    exact (((continuous_const (y := (radius n ρ j ^ 2)⁻¹)).smul
      (hc.matrix_transpose.matrix_mul hc)).add continuous_const).add continuous_const
  have he (t : Mat n p × Vec n) :
      ((call t.1 t.2 ρ a k j hk).1, (call t.1 t.2 ρ a k j hk).2.val) =
        (reply (CFC.sqrt (P t)) (stop (frame (CFC.sqrt (P t)))).val,
          (stop (frame (CFC.sqrt (P t)))).val) := by
    have hP : (P t).PosDef := trialGram_posDef _ _ _ (by exact_mod_cast hk)
    have hS := (factor_of_posDef hP).choose_spec
    refine stopped_reply_eq hS.1 ?_
    have hsym := (CFC.sqrt_nonneg (P t)).posSemidef.isHermitian
    rw [(isHermitian_iff_isSymm.mp hsym).eq, CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg, hS.2]
  simp_rw [he]
  exact (measurable_stopped_reply.prodMk measurable_stop).comp (CFC.measurable_sqrt.comp hp.measurable)

theorem measurable_run_word (f : ℕ) (a : Word p) (k j : ℕ) :
    Measurable fun t : Mat n p × Vec n => (run t.1 t.2 ρ f a k j).1 := by
  induction f generalizing a k j with
  | zero => exact measurable_const
  | succ f ih =>
    by_cases h : smallBucketCount n / 4 < k ∧ j ≤ radiusCap n
    · simp only [run, dite_eq_left h]
      let cont := fun r (t : Mat n p × Vec n) =>
        (match r with
        | none => run t.1 t.2 ρ f a k (j + 1)
        | some b => run t.1 t.2 ρ f b (k / 2) j).1
      refine measurable_switch (measurable_call (n := n) ρ a k j (by omega)).fst cont ?_
      rintro (_ | b)
      · exact ih _ _ _
      · exact ih _ _ _
    · simp only [run, dite_eq_right h]
      exact measurable_const

/-- A charge may depend on the entire path-length trace, including failed trials. -/
theorem measurable_run_trace {α : Type*} [MeasurableSpace α] (f : ℕ) (a : Word p) (k j : ℕ)
    (cost : List ℕ → α) :
    Measurable fun t : Mat n p × Vec n => cost ((run t.1 t.2 ρ f a k j).2.map Subtype.val) := by
  induction f generalizing a k j cost with
  | zero => exact measurable_const (a := cost [])
  | succ f ih =>
    by_cases h : smallBucketCount n / 4 < k ∧ j ≤ radiusCap n
    · simp only [run, dite_eq_left h, List.map_cons]
      let cont := fun r : Option (Word p) × ℕ => fun t : Mat n p × Vec n =>
        let out := match r.1 with
          | none => run t.1 t.2 ρ f a k (j + 1)
          | some b => run t.1 t.2 ρ f b (k / 2) j
        cost (r.2 :: out.2.map Subtype.val)
      refine measurable_switch (measurable_call (n := n) ρ a k j (by omega)) cont ?_
      rintro ⟨_ | b, i⟩
      · exact ih a k (j + 1) fun l => cost (i :: l)
      · exact ih b (k / 2) j fun l => cost (i :: l)
    · simp only [run, dite_eq_right h]
      exact measurable_const

theorem measurable_run_lengths [MeasurableSpace (List ℕ)] (f : ℕ) (a : Word p) (k j : ℕ) :
    Measurable fun t : Mat n p × Vec n => (run t.1 t.2 ρ f a k j).2.map Subtype.val :=
  measurable_run_trace ρ f a k j id

end MeasurableTrial

theorem measurable_branch {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat n p}
    {v : Ω → Vec n} {a : Ω → Word p} (ha : Measurable A) (hv : Measurable v)
    (hw : Measurable a) : Measurable fun t => branch (A t) (v t) ρ (a t) := by
  have hr : Measurable fun t => (run (A t) (v t) ρ (9 * Nat.clog 2 n + 1) (a t) p 0).1 :=
    measurable_switch hw (fun b t => (run (A t) (v t) ρ (9 * Nat.clog 2 n + 1) b p 0).1)
      (fun b => (measurable_run_word ρ _ b _ _).comp (ha.prodMk hv))
  exact (measurable_of_finite fun s : Finset (Word p) × Finset (Word p) => s.1 ∪ s.2).comp
    ((measurable_terminalList ha hv).prodMk (measurable_bucketList ha hv hr (partition p n)))

theorem measurable_pinned {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat (3 + p) (3 + p)}
    {v : Ω → Vec (3 + p)} {a : Ω → Word 3 → Word p} (ha : Measurable A) (hv : Measurable v)
    (hw : Measurable a) : Measurable fun t => pinned ρ (A t) (v t) (a t) := by
  have hB : Measurable fun t => (A t).submatrix id (Fin.natAdd 3) :=
    Matrix.measurable_iff.mpr fun _ _ => ha.eval_matrix
  exact (measurable_of_finite (pinUnion (p := p))).comp
    (Measurable.of_eval fun c => measurable_branch ρ hB
      ((measurable_pinData c).comp (ha.prodMk hv)) hw.eval)

end Shifted

end MimoAllSNR.Tail
