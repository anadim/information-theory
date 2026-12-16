import DeletionCapacity.Structural.InformationBasic
import DeletionCapacity.Structural.SubsequenceMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Sequences

/-!
# Stationary information and the sliding-block principle

All block laws below use the same finite channel as the operational codes.
Outside a finite experiment the input is padded by zeros. Averaging its
starting point makes the one-step stationarity error at most `1/N`.
-/

namespace DeletionCapacity.Structural

open BDCFormal Finset Filter Topology

noncomputable section
set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {N m n : ℕ}

namespace Information

theorem entropy_mix (P : Law α) (Q : α → Law β) :
    (∑ x, P.mass x * (Q x).entropy) ≤ (P.mix Q).entropy := by
  simp only [Law.entropy_eq_negMulLog, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simpa only [smul_eq_mul, Law.mix] using Real.concaveOn_negMulLog.le_map_sum
    (t := univ) (w := P.mass) (p := fun x => (Q x).mass y)
    (fun x _ => P.nonneg x) P.total (fun x _ => (Q x).nonneg y)

theorem mi_nonneg (P : Law α) (Q : α → Law β) : 0 ≤ mutualInformation P Q :=
  sub_nonneg.mpr (entropy_mix P Q)

theorem mi_mix (P : Law α) (Q : α → Law β) (W : β → Law γ) :
    (∑ x, P.mass x * mutualInformation (Q x) W) ≤ mutualInformation (P.mix Q) W := by
  simp only [mutualInformation, mul_sub, sum_sub_distrib, Law.mix_assoc]
  rw [Law.mix_expectation _ _ (fun x => (W x).entropy)]
  exact sub_le_sub (entropy_mix P (fun x => (Q x).mix W)) le_rfl

theorem mi_mix_upper [DecidableEq γ] (P : Law α) (Q : α → Law β) (W : β → Law γ) :
    mutualInformation (P.mix Q) W ≤ P.entropy + ∑ x, P.mass x * mutualInformation (Q x) W := by
  have h := (P.joint fun x => (Q x).mix W).entropy_map_le Prod.snd
  rw [Law.map_joint_snd, Law.entropy_joint] at h
  simp only [mutualInformation, mul_sub, sum_sub_distrib, Law.mix_assoc]
  rw [Law.mix_expectation _ _ (fun x => (W x).entropy)]
  linarith

theorem mi_le_entropy [DecidableEq β] (P : Law α) (W : α → Law β) :
    mutualInformation P W ≤ P.entropy := by
  have h := (P.joint W).entropy_map_le Prod.snd
  rw [Law.map_joint_snd, Law.entropy_joint] at h
  exact sub_le_iff_le_add.mpr h

abbrev C (q : DeletionRate) := infoRate q.d q.pos.le q.lt_one.le

abbrev I (q : DeletionRate) {n : ℕ} := deletionInformation n q.d q.pos.le q.lt_one.le

theorem I_nonneg (q : DeletionRate) (P : Law (BitWord n)) : 0 ≤ I q P :=
  div_nonneg (mi_nonneg ..) log_two.le

theorem I_mix (q : DeletionRate) (P : Law α) (Q : α → Law (BitWord n)) :
    ∑ x, P.mass x * I q (Q x) ≤ I q (P.mix Q) := by
  simp only [I, deletionInformation, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (mi_mix ..) (inv_nonneg.mpr log_two.le)

theorem I_le (q : DeletionRate) (P : Law (BitWord n)) : I q P ≤ n := by
  have h := (mi_le_entropy P (deletionChannel n q.d q.pos.le q.lt_one.le)).trans
    (entropy_card P)
  simp only [BitWord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] at h
  exact (div_le_iff₀ log_two).mpr h

theorem I_cap (q : DeletionRate) (P : Law (BitWord n)) :
    I q P ≤ n * C q + fee n := by
  cases n with
  | zero => simpa [fee] using I_le q P
  | succ n => exact (le_blockMax _ _ _ P).trans (sandwich _ _ _ (Nat.succ_pos n)).2

theorem sum_words_fn {E : Type} [AddCommMonoid E] (n : ℕ) (f : Word → E) :
    ∑ x : BitWord n, f (List.ofFn x) = ∑ w ∈ words n, f w := by
  refine sum_bij (fun x _ => List.ofFn x) (by simp)
    (fun _ _ _ _ e => List.ofFn_injective e) ?_ (fun _ _ => rfl)
  intro w hw
  obtain rfl := (mem_words.mp hw).symm
  exact ⟨listWord w, mem_univ _, List.ofFn_get _⟩

theorem front_mass (P : Law (BitWord (m+n))) (x : BitWord m) :
    (P.map (front m n)).mass x = ∑ y : BitWord n, P.mass (Fin.append x y) := by
  unfold Law.map
  simp only
  rw [← (Fin.appendEquiv (α := Bool) m n).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  have h (z : BitWord m) : front m n (Fin.append z y) = z := by funext i; simp [front]
  change (∑ z : BitWord m, if front m n (Fin.append z y) = x then P.mass (Fin.append z y)
    else 0) = _
  simp [h]

theorem back_mass (P : Law (BitWord (m+n))) (y : BitWord n) :
    (P.map (back m n)).mass y = ∑ x : BitWord m, P.mass (Fin.append x y) := by
  unfold Law.map
  simp only
  rw [← (Fin.appendEquiv (α := Bool) m n).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have h (z : BitWord n) : back m n (Fin.append x z) = z := by funext i; simp [back]
  change (∑ z : BitWord n, if back m n (Fin.append x z) = y then P.mass (Fin.append x z)
    else 0) = _
  simp [h]

def window (N i m : ℕ) (x : BitWord N) (j : Fin m) :=
  if h : i + j.val < N then x ⟨i+j.val,h⟩ else false

def segment (P : Law (BitWord N)) (i m : ℕ) := P.map (window N i m)

@[simp] theorem segment_full (P : Law (BitWord N)) : segment P 0 N = P := by
  have e : window N 0 N = id := by funext x j; simp [window]
  rw [segment, e, Law.map_id]

theorem segment_front (P : Law (BitWord N)) (i m n : ℕ) :
    (segment P i (m+n)).map (front m n) = segment P i m := by
  rw [segment, segment, Law.map_comp]
  congr 1

theorem segment_back (P : Law (BitWord N)) (i m n : ℕ) :
    (segment P i (m+n)).map (back m n) = segment P (i+m) n := by
  rw [segment, segment, Law.map_comp]
  congr 1
  funext x j
  simp [back, window, Nat.add_assoc]

theorem segment_split (q : DeletionRate) (P : Law (BitWord N)) (i m n : ℕ) :
    I q (segment P i (m+n)) ≤ I q (segment P i m) + I q (segment P (i+m) n) := by
  simpa only [segment_front, segment_back] using
    split_le q.d q.pos.le q.lt_one.le (segment P i (m+n))

def phase (P : Law (BitWord N)) (hN : 0 < N) (m : ℕ) :=
  (uniformMessages N hN).mix (fun i => segment P i.val m)

/-- Sum the split bound over all starting points. The two end strips
cost at most `2*m*m` bits in total, without an independence hypothesis. -/
theorem sliding (q : DeletionRate) (P : Law (BitWord N)) (hN : 0 < N) (hm : m ≤ N) :
    (m : ℝ) * (I q P - 2*m) ≤ (N : ℝ) * I q (phase P hN m) := by
  let g := fun i => I q (segment P i (N-i))
  let k := N - m
  have hk : k + m = N := Nat.sub_add_cancel hm
  have h1 (i : ℕ) (hi : i ∈ range m) : I q P - 2*m ≤ g i - g (k+i) := by
    have hi' := mem_range.mp hi
    have h := segment_split q P 0 i (N-i)
    rw [Nat.add_sub_of_le (by omega), segment_full, zero_add] at h
    have e : ((N-(k+i) : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    unfold g
    linarith only [h, I_le q (segment P 0 i), I_le q (segment P (k+i) (N-(k+i))),
      e, (show (i : ℝ) ≤ m from Nat.cast_le.mpr hi'.le)]
  have h2 (i : ℕ) (hi : i ∈ range k) : g i - g (m+i) ≤ I q (segment P i m) := by
    have hi' := mem_range.mp hi
    have h := segment_split q P i m (N-(m+i))
    rw [show m + (N-(m+i)) = N-i by omega, Nat.add_comm i m] at h
    exact sub_le_iff_le_add.mpr h
  have h3 : ∑ i ∈ range m, (g i - g (k+i)) = ∑ i ∈ range k, (g i - g (m+i)) := by
    rw [sum_sub_distrib, sum_sub_distrib]
    have e := sum_range_add g k m
    rw [Nat.add_comm k m, sum_range_add] at e
    linarith
  have h4 := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul, h3] at h4
  refine (h4.trans (sum_le_sum h2)).trans ?_
  have h5 : ∑ i ∈ range k, I q (segment P i m) ≤ ∑ i ∈ range N, I q (segment P i m) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N m)) (fun i _ _ => I_nonneg ..)
  have h6 := I_mix q (uniformMessages N hN) (fun i => segment P i.val m)
  simp only [uniformMessages, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i =>
    I q (segment P i m))] at h6
  apply h5.trans
  rw [mul_comm, ← div_le_iff₀ (Nat.cast_pos.mpr hN), div_eq_mul_one_div, mul_comm]
  exact h6

end Information

open Information

namespace StationaryLaw

variable (μ : StationaryLaw) (q : DeletionRate)

def block (n : ℕ) : Law (BitWord n) where
  mass x := μ (List.ofFn x)
  nonneg x := μ.nonneg _
  total := by rw [sum_words_fn n μ.mass]; exact μ.total n

theorem block_front (m n : ℕ) : (μ.block (m+n)).map (front m n) = μ.block m := by
  ext x
  rw [front_mass]
  simp only [block, List.ofFn_fin_append]
  exact (sum_words_fn n (fun w => μ (List.ofFn x ++ w))).trans (μ.sum_suffix _ _)

theorem block_back (m n : ℕ) : (μ.block (m+n)).map (back m n) = μ.block n := by
  ext y
  rw [back_mass]
  simp only [block, List.ofFn_fin_append]
  exact (sum_words_fn m (fun w => μ (w ++ List.ofFn y))).trans (μ.sum_prefix _ _)

theorem block_segment (i n : ℕ) (h : i+n ≤ N) : segment (μ.block N) i n = μ.block n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := segment_front (μ.block (i+n+k)) 0 (i+n) k
  rw [segment_full, block_front] at e
  have g := segment_back (μ.block (i+n+k)) 0 i n
  rwa [← e, block_back, zero_add, eq_comm] at g

def blockInfo (n : ℕ) := I q (μ.block n)

theorem subadditive : Subadditive (μ.blockInfo q) := by
  intro m n
  simpa only [block_front, block_back, blockInfo] using
    split_le q.d q.pos.le q.lt_one.le (μ.block (m+n))

def infoRate := (μ.subadditive q).lim

private theorem bounded : BddBelow (Set.range (fun n => μ.blockInfo q n / n)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (I_nonneg ..) (Nat.cast_nonneg _)

theorem converges : Tendsto (fun n => μ.blockInfo q n / n) atTop (𝓝 (μ.infoRate q)) :=
  (μ.subadditive q).tendsto_lim (μ.bounded q)

theorem block_lower (n : ℕ) : n * μ.infoRate q ≤ μ.blockInfo q n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul]; exact I_nonneg ..
  rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact (μ.subadditive q).lim_le_div (μ.bounded q) hn.ne'

theorem infoRate_le_C : μ.infoRate q ≤ C q := by
  apply le_of_tendsto_of_tendsto (μ.converges q) (Information.converges _ _ _)
  exact Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (le_blockMax ..) (Nat.cast_nonneg n)

end StationaryLaw

def Optimal (q : DeletionRate) (μ : StationaryLaw) := μ.infoRate q = C q

end
end DeletionCapacity.Structural
