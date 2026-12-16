module

public import NetworkCoding.DiamondExtraction
public import NetworkCoding.DiamondFresh

@[expose] public section

/-! # Saturation of the two separate links of the primitive diamond

The input is a rational two-receiver broadcast channel, represented by its two
marginals. The first hop of the diamond uses their conditional product. The
destination observes no channel output directly.

At saturation, small conditional entropy on fresh observations yields two
posterior lists. We implement the needed private-message binning directly.
For the numerical reduction a separate tail estimate gives the same lists
even at a fixed, explicit distance below the cut.
-/

noncomputable section

namespace NetworkCoding

open K2
open K2.BoolAndTransfer (FinDist)
open Finset Real
open scoped Classical

namespace Diamond

variable {W : K2.RationalDMBC} {c₁ c₂ : ℚ} {h₁ : 0 ≤ c₁} {h₂ : 0 ≤ c₂}
  {n M A B U L : ℕ}

private lemma subrectangle (F : Fin A × Fin B → ℝ) (hA : 0 < A) (hB : 0 < B)
    (hU : U ≤ A) (hL : L ≤ B) {r : ℝ} (hF : (A : ℝ) * B * r ≤ ∑ a, F a) :
    ∃ (i : Fin U → Fin A) (j : Fin L → Fin B), Function.Injective i ∧ Function.Injective j ∧
      (U : ℝ) * L * r ≤ ∑ a : Fin U × Fin L, F (i a.1, j a.2) := by
  let _ : NeZero A := ⟨hA.ne'⟩
  let _ : NeZero B := ⟨hB.ne'⟩
  let f (a : Fin U × Fin L) := (Fin.castLE hU a.1, Fin.castLE hL a.2)
  have havg :
      (∑ _ : Fin A × Fin B, (U : ℝ) * L * r) ≤
        ∑ d : Fin A × Fin B, ∑ a : Fin U × Fin L, F (d + f a) := by
    rw [sum_comm (f := fun d a => F (d + f a))]
    have ht (a) : ∑ d, F (d + f a) = ∑ d, F d := Equiv.sum_comp (Equiv.addRight (f a)) F
    simp only [ht, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (U : ℝ) * L))
  obtain ⟨d, _, hd⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨fun u => d.1 + Fin.castLE hU u, fun l => d.2 + Fin.castLE hL l,
    (Equiv.addLeft d.1).injective.comp (Fin.castLE_injective hU),
    (Equiv.addLeft d.2).injective.comp (Fin.castLE_injective hL), hd⟩

/-- Expurgate by a translate of a rectangle, then send the two local decisions.
There is no loss in joint average reliability. -/
lemma forward_code (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (C : K2.Code W n A B)
    (hU : 0 < U) (hL : 0 < L) (hu : U ≤ A) (hl : L ≤ B) :
    ∃ D : DiamondCode (diamondOfDMBC W c₁ c₂ h₁ h₂) n (U * L) U L,
      D.avgError ≤ C.avgJointError := by
  let _ : NeZero U := ⟨hU.ne'⟩
  let _ : NeZero L := ⟨hL.ne'⟩
  have hA := hU.trans_le hu
  have hB := hL.trans_le hl
  let F (p : Fin A × Fin B) := C.jointSuccessProb p.1 p.2
  have havg : (A : ℝ) * B * C.avgJointSuccess ≤ ∑ a, F a := by
    rw [Fintype.sum_prod_type, K2.Code.avgJointSuccess, Nat.cast_mul,
      mul_inv_cancel_left₀ (by positivity : (A : ℝ) * B ≠ 0)]
  obtain ⟨i, j, hi, hj, hsum⟩ := subrectangle F hA hB hu hl havg
  let e : Fin U × Fin L ≃ Fin (U * L) := finProdFinEquiv
  let D : DiamondCode (diamondOfDMBC W c₁ c₂ h₁ h₂) n (U * L) U L := {
    enc := fun m => C.enc (i (e.symm m).1) (j (e.symm m).2)
    relay1 := fun y => Function.invFun i (C.decY y)
    relay2 := fun z => Function.invFun j (C.decZ z)
    dec := fun u l => e (u,l) }
  refine ⟨D, sub_le_sub_left ?_ _⟩
  rw [DiamondCode.avgSuccess, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ↑(U * L)),
    Nat.cast_mul, ← Equiv.sum_comp e]
  apply hsum.trans
  refine sum_le_sum fun a _ => ?_
  change C.jointSuccessProb (i a.1) (j a.2) ≤ D.successProb (e a)
  rw [K2.Code.jointSuccessProb, DiamondCode.successProb]
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases h : C.decY y = i a.1 ∧ C.decZ z = j a.2
  · have hd : D.dec (D.relay1 y) (D.relay2 z) = e a := by
      simp only [D, h.1, h.2, Function.leftInverse_invFun hi _, Function.leftInverse_invFun hj _]
    rw [ite_eq_left h, ite_eq_left hd]
    have he : D.enc (e a) = C.enc (i a.1) (j a.2) := by
      change C.enc (i (e.symm (e a)).1) (j (e.symm (e a)).2) = _
      rw [e.symm_apply_apply]
    rw [he, product_block (W := W)]
  · rw [ite_eq_right h]
    split
    · exact PrimitiveDiamondNet.blockProb_nonneg _ _ _ _
    · exact le_rfl

private lemma cap_size {r ε : ℝ} (hr : 0 ≤ r) (hn : 0 < n) (hA : 0 < A)
    (he : 1 ≤ (n : ℝ) * ε) (ha : r - ε ≤ logb 2 (A : ℝ) / n) :
    ∃ U, 0 < U ∧ U ≤ A ∧ logb 2 (U : ℝ) ≤ n * r ∧ r - ε ≤ logb 2 (U : ℝ) / n := by
  let q := (2 : ℝ) ^ ((n : ℝ) * r)
  have hq : 1 ≤ q := one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hr)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hp : 0 < ⌊q⌋₊ := Nat.floor_pos.mpr hq
  have hu : 0 < min A ⌊q⌋₊ := lt_min hA hp
  refine ⟨min A ⌊q⌋₊, hu, min_le_left _ _, ?_, ?_⟩
  · rw [logb_le_iff_le_rpow h2 (Nat.cast_pos.mpr hu)]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (zero_le_one.trans hq))
  · rcases le_total A ⌊q⌋₊ with h | h
    · rwa [min_eq_left h]
    rw [min_eq_right h, le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    have hf : (1 : ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast hp
    have hz : q ≤ 2 * (⌊q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one q]
    have ht := logb_le_logb_of_le h2 (zero_lt_one.trans_le hq) hz
    dsimp only [q] at ht
    rw [logb_rpow (by norm_num) (by norm_num), logb_mul (by norm_num) (by positivity),
      logb_self_eq_one h2] at ht
    dsimp only [q] at *
    linarith

theorem of_broadcast (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : K2.InCapacityRegion W ((c₁ : ℝ), (c₂ : ℝ))) :
    DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) = (c₁ : ℝ) + c₂ := by
  apply le_antisymm (diamond_capacity_le_sum _)
  apply DiamondAchievable.le_capacity
  refine ⟨add_nonneg h.1 h.2.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2.2 (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε / 2))
  refine ⟨max N K, fun n hn hn' => ?_⟩
  obtain ⟨A, B, C, hA, hB, ha, hb, he⟩ := hN n (le_of_max_le_left hn) hn'
  have ht : 1 ≤ (n : ℝ) * (ε / 2) :=
    (div_le_iff₀ (half_pos hε)).mp (hK.le.trans (Nat.cast_le.mpr (le_of_max_le_right hn)))
  obtain ⟨U, hu, huA, hu', huR⟩ := cap_size h.1 hn' hA ht ha
  obtain ⟨L, hl, hlB, hl', hlR⟩ := cap_size h.2.1 hn' hB ht hb
  obtain ⟨D, hd⟩ := forward_code h₁ h₂ C hu hl huA hlB
  refine ⟨U * L, U, L, D, Nat.mul_pos hu hl, hu, hl, hu', hl', ?_,
    hd.trans (he.trans (half_lt_self hε).le)⟩
  rw [Nat.cast_mul, logb_mul (by positivity) (by positivity), add_div]
  change (c₁ : ℝ) + c₂ - ε ≤ _
  dsimp only at huR hlR
  linarith

private lemma count_pairs {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, p i ≤ 1)
    (h : (3 : ℝ) * M / 4 ≤ ∑ i, p i) {q : ℝ} (hq : 0 ≤ q)
    (hq' : Fintype.card I * q ≤ (M : ℝ) / 4) :
    M ≤ 2 * (univ.filter fun i => q ≤ p i).card := by
  have hb (i) : p i ≤ q + if q ≤ p i then (1 : ℝ) else 0 := by
    split_ifs <;> linarith [hp i]
  have hs := h.trans (sum_le_sum (s := univ) fun i _ => hb i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_boole] at hs
  have : (M : ℝ) ≤ 2 * ((univ.filter fun i => q ≤ p i).card : ℝ) := by linarith
  exact_mod_cast this

/-- A large set of different index pairs has only subexponential surprise
on *each* arm. This counting argument replaces a Fano/expurgation step. -/
lemma many_pairs (C : Via W h₁ h₂ n M A B) (hm : 0 < M) (ha : 0 < A) (hb : 0 < B)
    (herr : C.avgError ≤ 1 / 4) :
    ∃ E : Finset (Fin A × Fin B), M ≤ 2 * E.card ∧
      ∀ e ∈ E,
        (0 < massY C e ∧ -log (massY C e) ≤ log 4 + log A + log B - log M) ∧
        (0 < massZ C e ∧ -log (massZ C e) ≤ log 4 + log A + log B - log M) := by
  let q := (M : ℝ) / (4 * A * B)
  have hq : 0 < q := by dsimp [q]; positivity
  have hmass := success_mass C hm herr
  have hv : Fintype.card (Fin A × Fin B) * q ≤ (M : ℝ) / 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, q]
    field_simp
    exact le_rfl
  have hy (e) : 0 ≤ massY C e ∧ massY C e ≤ 1 :=
    ⟨FinDist.nonneg _ _, FinDist.le_one _ _⟩
  have hz (e) : 0 ≤ massZ C e ∧ massZ C e ≤ 1 :=
    ⟨FinDist.nonneg _ _, FinDist.le_one _ _⟩
  have h1 (e) := mul_le_of_le_one_right (hy e).1 (hz e).2
  have h2 (e) := mul_le_of_le_one_left (hz e).1 (hy e).2
  have hs := count_pairs (fun e => massY C e * massZ C e) (fun e => (h1 e).trans (hy e).2)
    hmass hq.le hv
  refine ⟨_, hs, fun e he => ?_⟩
  have hl {p} (h : q ≤ p) : 0 < p ∧ -log p ≤ log 4 + log A + log B - log M := by
    have l := log_le_log hq h
    dsimp only [q] at l
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at l
    exact ⟨hq.trans_le h, by linarith⟩
  exact ⟨hl ((mem_filter.mp he).2.trans (h1 e)), hl ((mem_filter.mp he).2.trans (h2 e))⟩

private lemma postprocess {V : Type} [Fintype V] (P : FinDist V)
    (f : V → Fin A) (d : Fin A → Fin U) {a : Fin A} {u : Fin U} (h : d a = u) :
    (P.map f).p a ≤ ∑ v, if d (f v) = u then P.p v else 0 := by
  simp only [FinDist.map, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun v hv => mem_filter.mpr ⟨mem_univ _, (congrArg d (mem_filter.mp hv).2).trans h⟩)
    (fun v _ _ => P.nonneg v)

private lemma deliver (C : Via W h₁ h₂ n M A B) {ε : ℝ} (hU : 0 < U) (hL : 0 < L)
    (p : Fin U → Fin L → Fin A × Fin B)
    (f : Word (Fin W.b) n → Fin A) (g : Word (Fin W.c) n → Fin B)
    (d : Fin A → Fin U) (d' : Fin B → Fin L)
    (hd : ∀ u l, d (p u l).1 = u ∧ d' (p u l).2 = l)
    (hy : ∀ u l, 1 - ε ≤ ((FinDist.pi (lawY W (send C (p u l)))).map f).p (p u l).1)
    (hz : ∀ u l, 1 - ε ≤ ((FinDist.pi (lawZ W (send C (p u l)))).map g).p (p u l).2) :
    ∃ K : K2.Code W n U L, K.avgJointError ≤ 2 * ε := by
  let K : K2.Code W n U L := {
    enc := fun u l => send C (p u l)
    decY := d ∘ f
    decZ := d' ∘ g }
  have hs (u l) : 1 - 2 * ε ≤ K.jointSuccessProb u l := by
    have h₁ : 1 - ε ≤ K.successProbY u l :=
      (hy u l).trans (postprocess _ _ d (hd u l).1)
    have h₂ : 1 - ε ≤ K.successProbZ u l :=
      (hz u l).trans (postprocess _ _ d' (hd u l).2)
    rw [K.jointSuccessProb_eq_mul]
    linarith [mul_nonneg (sub_nonneg.mpr (K.successProbY_le_one u l))
      (sub_nonneg.mpr (K.successProbZ_le_one u l))]
  refine ⟨K, ?_⟩
  rw [K2.Code.avgJointError, sub_le_comm, K2.Code.avgJointSuccess,
    le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ↑(U * L))]
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun l _ => hs u l
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    mul_assoc] using h

private lemma log_cost {T : ℕ} (hm : 0 < M) (ht : 0 < T) (hu : 0 < U) (hb : 0 < B)
    (hc : M ≤ 32 * T^3 * U * B) :
    log (M : ℝ) ≤ log 32 + 3 * log T + log U + log B := by
  have h := log_le_log (Nat.cast_pos.mpr hm : (0 : ℝ) < M)
    (show (M : ℝ) ≤ 32 * (T : ℝ)^3 * U * B by exact_mod_cast hc)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow] at h
  norm_num at h
  exact h

def width (W : RationalDMBC) : ℕ := W.b + W.c + 1
def gap (W : RationalDMBC) (α : ℝ) := α^4 / (256 * (width W : ℝ)^2)
def slack (W : RationalDMBC) (α : ℝ) := min α (gap W α / 4)

lemma gap_pos (W : RationalDMBC) {α : ℝ} (hα : 0 < α) : 0 < gap W α := by
  unfold gap width; positivity

lemma slack_pos (W : RationalDMBC) {α : ℝ} (hα : 0 < α) : 0 < slack W α :=
  lt_min hα (div_pos (gap_pos W hα) (by norm_num))

private theorem readers_of_surprise {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (C : Via W h₁ h₂ n M A B) (hn : 2 / ε ≤ n * gap W α)
    (hm : 0 < M) (ha : 0 < A) (hb : 0 < B) (he : C.avgError ≤ 1 / 4)
    (hgap : log 4 + log A + log B - log M ≤ n * gap W α) :
    HasReaders C (n * α) ε := by
  have hw : (0 : ℝ) < width W := by unfold width; positivity
  have hwy : (Fintype.card (Fin W.b) : ℝ) ≤ width W :=
    Nat.cast_le.mpr (by rw [Fintype.card_fin]; unfold width; omega)
  have hwz : (Fintype.card (Fin W.c) : ℝ) ≤ width W :=
    Nat.cast_le.mpr (by rw [Fintype.card_fin]; unfold width; omega)
  have htail : exp (-(n * gap W α)) ≤ ε / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hs := hn.trans (show (n : ℝ) * gap W α ≤ exp (n * gap W α) by
      linarith [add_one_le_exp (n * gap W α)])
    rw [div_le_iff₀ hε] at hs
    linarith
  obtain ⟨E, hE, hp⟩ := many_pairs C hm ha hb he
  obtain ⟨Y, hY⟩ := reader_tail hα hw hwy n C.relay1
  obtain ⟨Z, hZ⟩ := reader_tail hα hw hwz n C.relay2
  exact ⟨E, hE, ⟨Y, fun e h => (hY (lawY W (send C e)) e.1 (hp e h).1.1
    ((hp e h).1.2.trans hgap)).trans htail⟩, ⟨Z, fun e h => (hZ (lawZ W (send C e)) e.2
    (hp e h).2.1 ((hp e h).2.2.trans hgap)).trans htail⟩⟩

/-- Two reliable lists suffice: freeze one tag class on each side and
turn the remaining index pairs into a code for independent messages. -/
theorem extract_readers {T : ℕ} {r ε : ℝ} (C : Via W h₁ h₂ n M A B)
    (hm : 0 < M) (ha : 0 < A) (hb : 0 < B) (ht : 0 < T)
    (ht' : 4 * exp r ≤ ε * T) (ht'' : log A + log B < T) (hread : HasReaders C r ε) :
    ∃ (U L : ℕ) (K : K2.Code W n U L), 0 < U ∧ 0 < L ∧
      log M ≤ log 32 + 3 * log T + log U + log B ∧
      log M ≤ log 32 + 3 * log T + log L + log A ∧ K.avgJointError ≤ 2 * ε := by
  let _ : NeZero A := ⟨ha.ne'⟩
  let _ : NeZero B := ⟨hb.ne'⟩
  obtain ⟨E, hE, ⟨Y, hY⟩, ⟨Z, hZ⟩⟩ := hread
  obtain ⟨S, hS, hs, f, hf⟩ := thin E Prod.fst
    (fun e => FinDist.pi (lawY W (send C e))) Y ht ht' hY
  obtain ⟨R, hR, hr, g, hg⟩ := thin S Prod.snd
    (fun e => FinDist.pi (lawZ W (send C e))) Z ht ht' (fun e h => hZ e (hS h))
  have hcount : M ≤ 8 * T^2 * R.card := by
    calc
      _ ≤ 2 * (2 * T * (2 * T * R.card)) :=
        hE.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hr)))
      _ = _ := by ring
  have hpos : 0 < R.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hcount
    omega
  obtain ⟨U, L, p, d, d', hu, hl, hU, hL, hP⟩ := rectangle R ha hpos ht ht''
  obtain ⟨K, hK⟩ := deliver C hu hl p f g d d' (fun u l => (hP u l).2)
    (fun u l => hf _ (hR (hP u l).1)) (fun u l => hg _ (hP u l).1)
  refine ⟨U, L, K, hu, hl, log_cost hm ht hu hb ?_, log_cost hm ht hl ha ?_, hK⟩
  · apply hcount.trans
    calc
      _ ≤ 8 * T^2 * (2 * U * B) := Nat.mul_le_mul_left _ hU
      _ = 16 * T^2 * U * B := by ring
      _ ≤ 32 * T^3 * U * B := by gcongr <;> omega
  · exact hcount.trans ((Nat.mul_le_mul_left _ hL).trans_eq (by ring))

/-- Finite-block extraction. `α` is the cost per use reserved for a tag and
`ε` the desired error of one arm. Neither depends on the blocklength. -/
theorem extract (W : RationalDMBC) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ {n M A B T : ℕ} {c₁ c₂ : ℚ} {h₁ : 0 ≤ c₁} {h₂ : 0 ≤ c₂}
      (C : Via W h₁ h₂ n M A B), 2 / ε ≤ n * gap W α → 0 < M → 0 < A → 0 < B → 0 < T →
      C.avgError ≤ 1/4 → 4 * exp (n * α) ≤ ε * T → log A + log B < T →
      log 4 + log A + log B - log M ≤ n * gap W α →
      ∃ (U L : ℕ) (K : K2.Code W n U L), 0 < U ∧ 0 < L ∧
        log M ≤ log 32 + 3 * log T + log U + log B ∧
        log M ≤ log 32 + 3 * log T + log L + log A ∧ K.avgJointError ≤ 2 * ε := by
  intro n M A B T c₁ c₂ h₁ h₂ C hn hm ha hb ht he ht' ht'' hgap
  exact extract_readers C hm ha hb ht ht' ht''
    (readers_of_surprise hα hε C hn hm ha hb he hgap)

private lemma tag_size {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (c : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ T : ℕ, 0 < T ∧
      4 * exp (n * α) ≤ ε * T ∧ n * c < T ∧ log T ≤ 3 * (n * α) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 (4 / ε) / α) (c / α^2))
  refine ⟨N, fun n hn hn' => ?_⟩
  have hn'' : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  obtain ⟨hr, hc⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  rw [div_lt_iff₀ hα, max_lt_iff, div_lt_iff₀ hε] at hr
  rw [div_lt_iff₀ (sq_pos_of_pos hα)] at hc
  let r := n * α
  have he : 1 < r := hr.1
  have hp := exp_pos r
  have he' : r ≤ exp r := by linarith [add_one_le_exp r]
  let T := ⌈exp (2 * r)⌉₊
  have ht : exp (2 * r) ≤ (T : ℝ) := Nat.le_ceil _
  have hs : exp r * exp r ≤ (T : ℝ) := by rw [← exp_add, ← two_mul]; exact ht
  refine ⟨T, Nat.ceil_pos.mpr (exp_pos _), ?_, ?_, ?_⟩
  · have h4 : 4 ≤ ε * exp r := by
      rw [mul_comm]; exact hr.2.le.trans (mul_le_mul_of_nonneg_right he' hε.le)
    exact (mul_le_mul_of_nonneg_right h4 hp.le).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hε.le)
  · calc
      (n : ℝ) * c < n * (n * α^2) := mul_lt_mul_of_pos_left hc hn''
      _ = r * r := by dsimp [r]; ring
      _ ≤ exp r * exp r := mul_self_le_mul_self (by linarith) he'
      _ ≤ _ := hs
  · have hz : 1 ≤ exp (2 * r) := one_le_exp_iff.mpr (by linarith)
    have hT : (T : ℝ) ≤ 2 * exp (2 * r) := by
      dsimp only [T]; linarith [Nat.ceil_lt_add_one (exp_pos (2 * r)).le]
    have h := log_le_log ((exp_pos _).trans_le ht) hT
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h
    change log T ≤ 3 * r
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private def Ready (W : RationalDMBC) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (α ε : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ (M A B : ℕ) (C : Via W h₁ h₂ n M A B), 0 < M ∧ 0 < A ∧ 0 < B ∧
      logb 2 (A : ℝ) ≤ n * (c₁ : ℝ) ∧ logb 2 (B : ℝ) ≤ n * (c₂ : ℝ) ∧
      (c₁ : ℝ) + c₂ - 2 * α ≤ logb 2 (M : ℝ) / n ∧ HasReaders C (n * α) ε

private lemma rate_nats {s R : ℝ} (hs : 0 < s) (hn : (0 : ℝ) < n)
    (h : R - 2 * s ≤ logb 2 (M : ℝ) / n) :
    (n : ℝ) * (R * log 2 - 2 * s) ≤ log M := by
  rw [le_div_iff₀ hn, logb, le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))] at h
  have hb : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left hb (mul_pos hn hs).le]

private theorem codes_of_near (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {α ε : ℝ} (hα : 0 < α)
    (h : (c₁ : ℝ) + c₂ ≤ DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) + slack W α) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (M A B : ℕ) (C : Via W h₁ h₂ n M A B), 0 < M ∧ 0 < A ∧ 0 < B ∧
        logb 2 (A : ℝ) ≤ n * (c₁ : ℝ) ∧ logb 2 (B : ℝ) ≤ n * (c₂ : ℝ) ∧
        (c₁ : ℝ) + c₂ - 2 * α ≤ logb 2 (M : ℝ) / n ∧ C.avgError ≤ 1/4 ∧
        4 / ε ≤ n * gap W α ∧ log 4 + log A + log B - log M ≤ 3 * (n * slack W α) := by
  let D := diamondOfDMBC W c₁ c₂ h₁ h₂
  let s := slack W α
  have hsp : 0 < s := slack_pos W hα
  have hs1 : s ≤ α := min_le_left _ _
  have hs2 : s ≤ gap W α / 4 := min_le_right _ _
  obtain ⟨N₀, h₀⟩ := (diamondCapacity_achievable D).2 (min s (1/4)) (lt_min hsp (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max (log 4) (4 / ε) / s)
  refine ⟨max N₀ N, fun n hn hn' => ?_⟩
  obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hm', he⟩ := h₀ n (le_of_max_le_left hn) hn'
  change (c₁ : ℝ) + c₂ ≤ DiamondCapacity D + s at h
  have hlow : (c₁ : ℝ) + c₂ - 2 * s ≤ logb 2 (M : ℝ) / n :=
    le_trans (by linarith [min_le_left s (1/4)]) hm'
  refine ⟨M, A, B, C, hm, ha, hb, hA, hB, by linarith, he.trans (min_le_right _ _), ?_⟩
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  obtain ⟨hf, ht⟩ := max_lt_iff.mp
    ((div_lt_iff₀ hsp).mp (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_right hn))))
  have hs := mul_le_mul_of_nonneg_left hs2 hnp.le
  have hns := mul_pos hnp hsp
  change log A / log 2 ≤ (n : ℝ) * c₁ at hA
  change log B / log 2 ≤ (n : ℝ) * c₂ at hB
  rw [div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))] at hA hB
  exact ⟨by linarith, by change _ ≤ 3 * (n * s); linarith [rate_nats hsp hnp hlow]⟩

private theorem ready_of_saturation (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (h : DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) = (c₁ : ℝ) + c₂) :
    Ready W h₁ h₂ α ε := by
  obtain ⟨δ, hδ, N, hN⟩ := fresh_relay_sublinear W h₁ h₂
    (show 0 < α * (ε / 16) by positivity)
  have hcut := diamondCapacity_achievable (diamondOfDMBC W c₁ c₂ h₁ h₂)
  rw [h] at hcut
  let η := min δ (min α (1 / 4))
  obtain ⟨K, hK⟩ := hcut.2 η (lt_min hδ (lt_min hα (by norm_num)))
  refine ⟨max K N, fun n hn hn' => ?_⟩
  obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hM, he⟩ := hK n (le_of_max_le_left hn) hn'
  let _ : NeZero M := ⟨hm.ne'⟩
  have hd : η ≤ δ := min_le_left _ _
  have hsmall : η ≤ α ∧ η ≤ 1 / 4 := le_min_iff.mp (min_le_right _ _)
  obtain ⟨hY, hZ⟩ := hN C (le_of_max_le_right hn) hn' ha hb hA hB
    ((sub_le_sub_left hd _).trans hM) (he.trans hd)
  rw [← mul_assoc] at hY hZ
  exact ⟨M, A, B, C, hm, ha, hb, hA, hB, by linarith [hsmall.1],
    readers_of_entropy C (by positivity) hε (he.trans hsmall.2) hY hZ⟩

private theorem broadcast_codes {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (h : Ready W h₁ h₂ α (ε / 2)) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (U L : ℕ) (K : K2.Code W n U L), 0 < U ∧ 0 < L ∧
        (c₁ : ℝ) - 12 * α / log 2 ≤ logb 2 (U : ℝ) / n ∧
        (c₂ : ℝ) - 12 * α / log 2 ≤ logb 2 (L : ℝ) / n ∧ K.avgJointError ≤ ε := by
  obtain ⟨N₀, h₀⟩ := h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N₁, h₁'⟩ := tag_size hα (half_pos hε) (((c₁ : ℝ) + c₂) * log 2)
  obtain ⟨N₂, h₂'⟩ := exists_nat_gt (log 32 / α)
  refine ⟨max N₀ (max N₁ N₂), fun n hn hn' => ?_⟩
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  obtain ⟨hn₀, hn₁, hn₂⟩ := (show N₀ ≤ n ∧ N₁ ≤ n ∧ N₂ ≤ n by simpa only [max_le_iff] using hn)
  obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hm', hread⟩ := h₀ n hn₀ hn'
  obtain ⟨T, ht, hsize, hlarge, hlog⟩ := h₁' n hn₁ hn'
  have hg := (div_lt_iff₀ hα).mp (h₂'.trans_le (Nat.cast_le.mpr hn₂))
  rw [logb, div_le_iff₀ h2] at hA hB
  have hM := rate_nats hα hnp hm'
  obtain ⟨U, L, K, hu, hl, hU, hL, hK⟩ := extract_readers C hm ha hb ht hsize (by linarith) hread
  refine ⟨U, L, K, hu, hl, ?_, ?_, by linarith⟩
  all_goals
    rw [le_div_iff₀ hnp, logb, le_div_iff₀ h2]
    rw [mul_right_comm, sub_mul, div_mul_cancel₀ _ h2.ne']
    linarith

/-- The lists can be read on another channel. Only the original diamond
must be reliable; the new code is used solely to index the fresh laws. -/
theorem near_broadcast_of_readers {V : RationalDMBC} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {α : ℝ} (hα : 0 < α)
    (h : (c₁ : ℝ) + c₂ ≤ DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) + slack W α)
    (read : ∀ {ε : ℝ}, 0 < ε → ∀ {n M A B : ℕ} (C : Via W h₁ h₂ n M A B),
      0 < M → 0 < A → 0 < B → C.avgError ≤ 1/4 → 4 / ε ≤ n * gap W α →
      log 4 + log A + log B - log M ≤ 3 * (n * slack W α) →
      ∃ K : Via V h₁ h₂ n M A B, HasReaders K (n * α) ε) :
    K2.InCapacityRegion V (max 0 ((c₁ : ℝ) - 12 * α / log 2),
      max 0 ((c₂ : ℝ) - 12 * α / log 2)) := by
  refine ⟨le_max_left _ _, le_max_left _ _, fun ε hε => ?_⟩
  have ready : Ready V h₁ h₂ α (ε / 2) := by
    obtain ⟨N, hN⟩ := codes_of_near (ε := ε / 2) h₁ h₂ hα h
    refine ⟨N, fun n hn hn' => ?_⟩
    obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hM, he, ht, hg⟩ := hN n hn hn'
    obtain ⟨K, hk⟩ := read (half_pos hε) C hm ha hb he ht hg
    exact ⟨M, A, B, K, hm, ha, hb, hA, hB, hM, hk⟩
  obtain ⟨N, hN⟩ := broadcast_codes hα hε ready
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨U, L, K, hu, hl, hU, hL, he⟩ := hN n hn hn'
  have hnneg (a : ℕ) (ha : 0 < a) : 0 ≤ logb 2 (a : ℝ) / n :=
    div_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast ha)) (Nat.cast_nonneg n)
  exact ⟨U, L, K, hu, hl, (sub_le_self _ hε.le).trans (max_le (hnneg U hu) hU),
    (sub_le_self _ hε.le).trans (max_le (hnneg L hl) hL), he⟩

/-- A computable stability modulus for the saturation test. It is enough
to allow a small additive loss on each coordinate; no positive minimum
gap to the boundary is assumed. -/
theorem near_broadcast (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {α : ℝ} (hα : 0 < α)
    (h : (c₁ : ℝ) + c₂ ≤ DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) + slack W α) :
    K2.InCapacityRegion W (max 0 ((c₁ : ℝ) - 12 * α / log 2),
      max 0 ((c₂ : ℝ) - 12 * α / log 2)) := by
  refine near_broadcast_of_readers h₁ h₂ hα h ?_
  intro ε hε n M A B C hm ha hb he ht hg
  have hs := mul_le_mul_of_nonneg_left (min_le_right α (gap W α / 4)) (Nat.cast_nonneg n)
  have hp := mul_nonneg (Nat.cast_nonneg n) (gap_pos W hα).le
  unfold slack at hg
  exact ⟨C, readers_of_surprise hα hε C
    ((div_le_div_of_nonneg_right (by norm_num) hε.le).trans ht) hm ha hb he (by linarith)⟩

theorem to_broadcast (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) = (c₁ : ℝ) + c₂) :
    K2.InCapacityRegion W ((c₁ : ℝ), (c₂ : ℝ)) := by
  refine ⟨Rat.cast_nonneg.mpr h₁, Rat.cast_nonneg.mpr h₂, fun ε hε => ?_⟩
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let α := ε * log 2 / 12
  have hα : 0 < α := by dsimp [α]; positivity
  have hi : 12 * α / log 2 = ε := by dsimp [α]; field_simp
  have hs := broadcast_codes hα hε (ready_of_saturation h₁ h₂ hα (half_pos hε) h)
  rwa [hi] at hs

end Diamond

/-- Saturation of the two noiseless links is equivalent to feasibility of
the two private rates. Both sides use vanishing average error, including
at zero rates and on the boundary. -/
theorem diamond_saturation (W : K2.RationalDMBC) (c₁ c₂ : ℚ)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    DiamondCapacity (diamondOfDMBC W c₁ c₂ h₁ h₂) = (c₁ : ℝ) + c₂ ↔
      K2.InCapacityRegion W ((c₁ : ℝ), (c₂ : ℝ)) :=
  ⟨Diamond.to_broadcast h₁ h₂, Diamond.of_broadcast h₁ h₂⟩

end NetworkCoding

#print axioms NetworkCoding.diamond_saturation
#print axioms NetworkCoding.Diamond.near_broadcast

end
