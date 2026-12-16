import DeletionCapacity.Structural.InformationBasic
import DeletionCapacity.Operational.Lower
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Coding from unmarked block tests

Two finite exponential moments control threshold misses and false accepts.
At each raw join, the decoder sums likelihoods over the possible divisions
of its observed trace. Only the second moment bound pays for these divisions.
-/

namespace DeletionCapacity.Structural.Information

open BDCFormal Filter Topology Real
open Finset hiding expect expect_const expect_mul
open BdcUpper

set_option autoImplicit false
noncomputable section

variable {m n M : ℕ} {α β : Type} [Fintype α] [Fintype β]

private theorem E_map [DecidableEq β] (P : Law α) (f : α → β) (g : β → ℝ) :
    expect (P.map f) g = expect P (fun x => g (f x)) := P.map_expectation f g

private theorem E_pair (P : Law α) (Q : Law β) (f : α → ℝ) (g : β → ℝ) :
    expect (pair P Q) (fun z => f z.1 * g z.2) = expect P f * expect Q g := by
  simp only [expect, pair, Law.joint, Fintype.sum_prod_type, sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem E_pos (P : Law α) (f : α → ℝ) : 0 ≤ expect P (fun a => exp (f a)) :=
  sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (exp_pos _).le

private theorem tilt (P : Law α) (f : α → ℝ) (hf : expect P f < 0) :
    ∃ t : ℝ, 0 < t ∧ expect P (fun a => exp (t * f a)) < 1 := by
  let F := fun t => expect P (fun a => exp (t * f a))
  have h : HasDerivAt F (expect P f) 0 := by
    apply HasDerivAt.fun_sum (A := fun a t => P.mass a * exp (t * f a))
    intro a _
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (f a)).exp.const_mul (P.mass a))
  have h0 : F 0 = 1 := by simp [F, expect_const]
  obtain ⟨t, ht, hs⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (h.tendsto_slope_zero_right.eventually (gt_mem_nhds hf))).exists
  change 0 < t at ht
  rw [zero_add, smul_eq_mul, h0] at hs
  exact ⟨t, ht, sub_neg.mp (neg_of_mul_neg_right hs (inv_pos.mpr ht).le)⟩

private def informationDensity (P : Law α) (W : α → Law β) (x : α) (y : β) :=
  if (W x).mass y = 0 ∨ (P.mix W).mass y = 0 then 0
  else log ((W x).mass y) - log ((P.mix W).mass y)

private theorem likelihood (P : Law α) (W : α → Law β) (y : β) :
    expect P (fun x => exp (informationDensity P W x y)) ≤ 2 := by
  let Q := P.mix W
  have h (x) : exp (informationDensity P W x y) ≤ 1 + (W x).mass y / Q.mass y := by
    unfold informationDensity
    split
    · rw [exp_zero]
      exact le_add_of_nonneg_right (div_nonneg ((W x).nonneg y) (Q.nonneg y))
    · next hx =>
      rw [exp_sub, exp_log (lt_of_le_of_ne ((W x).nonneg _) (Ne.symm (not_or.mp hx).1)),
        exp_log (lt_of_le_of_ne (Q.nonneg _) (Ne.symm (not_or.mp hx).2))]
      exact le_add_of_nonneg_left zero_le_one
  refine (expect_mono P h).trans ?_
  rw [expect_add, expect_const]
  simp only [expect, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [← div_eq_mul_inv]
  change 1 + Q.mass y / Q.mass y ≤ 2
  by_cases hy : Q.mass y = 0 <;> norm_num [hy]

private theorem mean_density (P : Law α) (W : α → Law β) :
    expect (P.joint W) (fun xy => informationDensity P W xy.1 xy.2) =
      mutualInformation P W := by
  have he := dual_identity P W (P.mix W)
  rw [show (P.mix W).divergence (P.mix W) = 0 by simp [Law.divergence], add_zero] at he
  rw [← he, expect, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Law.divergence, mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Law.joint, ← mul_assoc]
  unfold informationDensity
  split
  · next h =>
      rcases h with h | h
      · simp [h]
      have hz : P.mass x * (W x).mass y = 0 :=
        (sum_eq_zero_iff_of_nonneg (s := univ)
          (fun z _ => mul_nonneg (P.nonneg z) ((W z).nonneg y))).mp h x (mem_univ x)
      simp [hz]
  · rfl

variable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)

private abbrev W (n : ℕ) := deletionChannel n d hd hd1

private def Test (n : ℕ) (t a b : ℝ) : Prop :=
  ∃ (P : Law (BitWord n)) (f : BitWord n → Output n → ℝ),
    expect P (fun x => expect (W d hd hd1 n x) (fun y => exp (t * -f x y))) ≤ a ∧
    ∀ y, expect P (fun x => exp (f x y)) ≤ b

private theorem block_test (P : Law (BitWord n)) (c : ℝ)
    (hc : c < mutualInformation P (W d hd hd1 n)) :
    ∃ t a : ℝ, 0 < t ∧ 0 ≤ a ∧ a < 1 ∧ Test d hd hd1 n t a (2 * exp (-c)) := by
  let K := W d hd hd1 n
  let f (x) (y) := informationDensity P K x y - c
  have hm : expect (P.joint K) (fun z => -f z.1 z.2) < 0 := by
    simp only [f, neg_sub, expect_sub, expect_const, mean_density, sub_neg]
    exact hc
  obtain ⟨t, ht, h⟩ := tilt _ _ hm
  refine ⟨t, _, ht, E_pos _ _, h, P, f, ?_, fun y => ?_⟩
  · exact le_of_eq (by simp only [expect, Fintype.sum_prod_type, Law.joint, mul_sum,
      mul_assoc, K])
  · simp only [f, sub_eq_neg_add, exp_add, expect_mul]
    exact (mul_le_mul_of_nonneg_left (likelihood P K y) (exp_pos _).le).trans_eq (mul_comm ..)

private def divisions (y : Output (m+n)) :=
  univ.filter (fun z : Output m × Output n => join z = y)

private theorem div_card (y : Output (m+n)) : (divisions y).card ≤ m + 1 := by
  rw [← Fintype.card_fin (m+1), ← card_univ]
  apply card_le_card_of_injOn count (fun _ _ => mem_univ _)
  intro x hx z hz h
  exact join_count_injective (Prod.ext
    ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) h)

private theorem div_nonempty (y : Output (m+n)) : (divisions y).Nonempty := by
  have h := y.property
  refine ⟨(⟨y.val.take m, by simp⟩, ⟨y.val.drop m, by rw [List.length_drop]; omega⟩), ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, Subtype.ext (List.take_append_drop ..)⟩

private theorem test_append {t a b a' b' : ℝ} (ht : 0 < t)
    (h : Test d hd hd1 m t a b) (h' : Test d hd hd1 n t a' b') :
    Test d hd hd1 (m+n) t (a*a') ((m+1)*(b*b')) := by
  obtain ⟨P, f, hP, hp⟩ := h
  obtain ⟨Q, g, hQ, hq⟩ := h'
  let cat := fun z : BitWord m × BitWord n => Fin.append z.1 z.2
  let val (x : BitWord (m+n)) (z : Output m × Output n) :=
    exp (f (front m n x) z.1 + g (back m n x) z.2)
  let F := fun x y => log (∑ z ∈ divisions y, val x z)
  have hv (x : BitWord m × BitWord n) (z : Output m × Output n) :
      val (cat x) z = exp (f x.1 z.1 + g x.2 z.2) := by
    have hf : front m n (cat x) = x.1 := by funext i; simp [front, cat]
    have hg : back m n (cat x) = x.2 := by funext i; simp [back, cat]
    simp only [val, hf, hg]
  refine ⟨(pair P Q).map cat, F, ?_, ?_⟩
  · let U (x) := expect (W d hd hd1 m x) (fun y => exp (t * -f x y))
    let V (x) := expect (W d hd hd1 n x) (fun y => exp (t * -g x y))
    have hV : 0 ≤ expect Q V := sum_nonneg fun x _ => mul_nonneg (Q.nonneg _) (E_pos _ _)
    have ha : 0 ≤ a := le_trans (sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (E_pos _ _)) hP
    rw [E_map]
    refine le_trans ?_ (mul_le_mul hP hQ hV ha)
    rw [← E_pair]
    apply expect_mono
    intro x
    simp only [W, cat, channel_append, E_map, ← E_pair]
    apply expect_mono
    intro z
    rw [← exp_add, ← mul_add]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [← neg_add, neg_le_neg_iff]
    have hv' := single_le_sum (s := divisions (join z)) (f := val (cat x))
      (fun i _ => (exp_pos _).le) (mem_filter.mpr ⟨mem_univ z, rfl⟩)
    rw [hv] at hv'
    simpa only [log_exp] using Real.log_le_log (exp_pos _) hv'
  · intro y
    have he (x) : exp (F x y) = ∑ z ∈ divisions y, val x z :=
      exp_log (sum_pos (fun _ _ => exp_pos _) (div_nonempty y))
    rw [E_map]
    simp only [he, expect, mul_sum]
    rw [sum_comm]
    have hb : 0 ≤ b := (E_pos _ _).trans (hp ⟨[], Nat.zero_le m⟩)
    have hb' : 0 ≤ b' := (E_pos _ _).trans (hq ⟨[], Nat.zero_le n⟩)
    refine (sum_le_card_nsmul _ _ (b*b') ?_).trans ?_
    · intro z _
      simp only [hv, exp_add]
      exact (E_pair P Q (fun x => exp (f x z.1)) (fun x => exp (g x z.2))).trans_le
        (mul_le_mul (hp _) (hq _) (E_pos _ _) hb)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_card y) (mul_nonneg hb hb')

/-- Derandomize a threshold test by a one-message replacement argument.
The old decoder is retained outside the proposed acceptance region. -/
private theorem test_code {t a b : ℝ} (ht : 0 < t) (h : Test d hd hd1 n t a b)
    (hM : 0 < M) : ∃ c : BlockCode n, c.messages = M ∧ c.error d hd hd1 ≤ a + M*b := by
  classical
  obtain ⟨P, f, hP, hp⟩ := h
  let K := W d hd hd1 n
  let Book := (Fin M → BitWord n) × (Output n → Fin M)
  let win (c : Book) (y : Output n) := (K (c.1 (c.2 y))).mass y
  let score (c : Book) := ∑ y, win c y
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨c, _, hc⟩ := exists_max_image univ score univ_nonempty
  let hit (i : Fin M) (y : Output n) := if c.2 y = i then win c y else 0
  let err (i : Fin M) (y : Output n) := if c.2 y = i then 0 else (K (c.1 i)).mass y
  have hwin (y) : 0 ≤ win c y := (K _).nonneg y
  have hs : score c ≤ M := by
    calc
      _ ≤ ∑ y, ∑ i, (K (c.1 i)).mass y := sum_le_sum fun y _ =>
        single_le_sum (fun i _ => (K (c.1 i)).nonneg y) (mem_univ (c.2 y))
      _ = _ := by rw [sum_comm]; simp [Law.total]
  have hb : 0 ≤ b := (E_pos _ _).trans (hp ⟨[], by simp⟩)
  have row (i) : ∑ y, err i y ≤ a + M*b := by
    have he : (∑ y, err i y) + (∑ y, hit i y) = 1 := by
      rw [← sum_add_distrib, ← (K (c.1 i)).total]
      apply sum_congr rfl
      intro y _
      by_cases e : c.2 y = i <;> simp [hit, err, win, e]
    have update (x : BitWord n) : ∑ y, err i y ≤
        expect (K x) (fun y => exp (t * -f x y)) + ∑ y, win c y * exp (f x y) := by
      let c' : Book := (Function.update c.1 i x, fun y => if 0 ≤ f x y then i else c.2 y)
      have change (y) : win c y - hit i y + (K x).mass y ≤
          win c' y + (K x).mass y * exp (t * -f x y) + win c y * exp (f x y) := by
        by_cases e : 0 ≤ f x y
        · have hw : win c' y = (K x).mass y := by simp [win, c', e]
          have hh : 0 ≤ hit i y := by unfold hit; split; exact hwin y; exact le_rfl
          linarith [mul_nonneg ((K x).nonneg y) (exp_pos (t * -f x y)).le,
            le_mul_of_one_le_right (hwin y) (one_le_exp_iff.mpr e)]
        · have hw : win c y - hit i y ≤ win c' y := by
            by_cases g : c.2 y = i
            · rw [show hit i y = win c y by simp [hit, g], sub_self]
              exact (K _).nonneg _
            · simp [hit, c', win, e, g]
          have hm := one_le_exp_iff.mpr (mul_nonneg ht.le (neg_nonneg.mpr (le_of_not_ge e)))
          linarith [mul_nonneg (hwin y) (exp_pos (f x y)).le,
            le_mul_of_one_le_right ((K x).nonneg y) hm]
      have hi := sum_le_sum (s := univ) (fun y _ => change y)
      simp only [sum_add_distrib, sum_sub_distrib, Law.total] at hi
      have best := hc c' (mem_univ _)
      unfold score at best
      unfold expect
      linarith
    have h := (expect_const P (∑ y, err i y)).symm.trans_le (expect_mono P update)
    rw [expect_add, RandomCode.expect_sum] at h
    refine h.trans (add_le_add hP ?_)
    calc
      _ ≤ ∑ y, win c y * b := by
        apply sum_le_sum
        intro y _
        rw [expect_mul]
        exact mul_le_mul_of_nonneg_left (hp _) (hwin y)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs hb
  refine ⟨⟨M, hM, c.1, c.2⟩, rfl, ?_⟩
  change (∑ i, ∑ y, err i y) / (M : ℝ) ≤ _
  rw [div_le_iff₀ (Nat.cast_pos.mpr hM), mul_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => row i))

private theorem repeat_test {t a b s : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hs : 1 ≤ s) (hb : 0 ≤ b) (h : Test d hd hd1 n t a b) (N : ℕ) :
    ∃ u : ℝ, 0 ≤ u ∧ Test d hd hd1 N t (a^(N/n)) u ∧
      s^N * u ≤ s^n * ((n+1)*b*s^n)^(N/n) := by
  have hs0 := zero_le_one.trans hs
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hl : N < n
    · rw [Nat.div_eq_of_lt hl, pow_zero, pow_zero, mul_one]
      refine ⟨1, zero_le_one, ?_, by simpa using pow_le_pow_right₀ hs hl.le⟩
      refine ⟨Law.point (fun _ => false), fun _ _ => 0, ?_, fun _ => ?_⟩ <;>
        simp [expect_const]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    obtain ⟨u, hu, htest, he⟩ := ih k (by omega)
    rw [Nat.add_div_left _ hn, pow_succ', pow_succ']
    refine ⟨(n+1)*(b*u), by positivity, test_append d hd hd1 ht h htest, ?_⟩
    rw [pow_add]
    exact (show s^n * s^k * ((n+1)*(b*u)) = (n+1)*b*s^n*(s^k*u) by ring).trans_le
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

private theorem sizes {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    s^n ≤ (⌈s^n⌉₊ : ℝ) ∧ (⌈s^n⌉₊ : ℝ) ≤ 2 * s^n := by
  have hu := one_le_pow₀ hs (n := n)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith)⟩

private theorem code_rate {s : ℝ} (hs : 1 ≤ s) (c : (j : ℕ) → BlockCode j)
    (hc : ∀ j, (c j).messages = ⌈s^j⌉₊) :
    Tendsto (fun j => (c j).rate) atTop (𝓝 (log s / log 2)) := by
  have hlim := potentialEnvelope_limit (log s) (log 2 / 2)
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with j hj
    rw [BlockCode.rate, hc, le_div_iff₀ (Nat.cast_pos.mpr hj), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right log_two, mul_comm, ← log_pow]
    exact log_le_log (by positivity) (sizes hs j).1
  · filter_upwards [eventually_gt_atTop 0] with j hj
    rw [BlockCode.rate, hc, potentialEnvelope,
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hj), div_le_div_iff_of_pos_right log_two]
    have h := log_le_log ((pow_pos (zero_lt_one.trans_le hs) j).trans_le (sizes hs j).1)
      (sizes hs j).2
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    linarith [log_nonneg (show (1 : ℝ) ≤ j + 1 by simp)]

private theorem test_capacity {t a b s : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hs : 1 ≤ s) (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : (n+1)*b*s^n < 1)
    (h : Test d hd hd1 n t a b) : log s / log 2 ≤ operationalCapacity d hd hd1 := by
  have hs0 := zero_lt_one.trans_le hs
  choose u hu htest he using repeat_test d hd hd1 hn ht hs hb h
  choose c size err using fun N =>
    test_code d hd hd1 ht (htest N) (Nat.ceil_pos.mpr (pow_pos hs0 N))
  apply achievable_le_capacity
  refine ⟨div_nonneg (log_nonneg hs) log_two.le, c, ?_, code_rate hs c size⟩
  have hdv : Tendsto (fun N : ℕ => N / n) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*n)] with N hN using (Nat.le_div_iff_mul_le hn).mpr hN
  have lim : Tendsto (fun N : ℕ => a^(N/n) + 2*(s^n*((n+1)*b*s^n)^(N/n))) atTop
      (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').comp hdv).add
        ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb').comp hdv).const_mul
          (s^n)).const_mul (2 : ℝ))
  refine tendsto_const_nhds.squeeze lim (fun N => (c N).error_nonneg d hd hd1) ?_
  intro N
  exact (err N).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right (sizes hs N).2 (hu N)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he N) (by norm_num))))

theorem infoRate_le_operational : infoRate d hd hd1 ≤ operationalCapacity d hd hd1 := by
  by_contra! h
  obtain ⟨R, hR, hR'⟩ := exists_between h
  let s := exp (R * log 2)
  have hs : 1 ≤ s := one_le_exp_iff.mpr (mul_pos ((capacity_bounds d hd hd1).1.trans_lt hR)
    log_two).le
  have he : log s / log 2 = R := by
    rw [show s = exp (R * log 2) from rfl, log_exp, mul_div_cancel_right₀ _ log_two.ne']
  have lim := potentialEnvelope_limit (log s) (log 2 / 2)
  rw [he] at lim
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds hR'))).exists
  have lo := ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hn').trans_le
    ((mul_comm ..).trans_le (sandwich d hd hd1 hn).1)
  have hi : ∃ P, potentialEnvelope (log s) (log 2 / 2) n < deletionInformation n d hd hd1 P := by
    by_contra! no
    exact lo.not_ge (block_le _ _ _ no)
  obtain ⟨P, hP⟩ := hi
  rw [potentialEnvelope, deletionInformation, div_lt_div_iff_of_pos_right log_two] at hP
  obtain ⟨c, hc, hc'⟩ := exists_between hP
  obtain ⟨t, a, ht, ha, ha', hh⟩ := block_test d hd hd1 P c hc'
  apply hR.not_ge
  rw [← he]
  apply test_capacity d hd hd1 hn ht hs ha ha' (by positivity) _ hh
  rw [← log_neg_iff (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow]
  linarith

theorem operational_eq_infoRate : operationalCapacity d hd hd1 = infoRate d hd hd1 :=
  le_antisymm (operational_le_infoRate d hd hd1) (infoRate_le_operational d hd hd1)

theorem infoRate_pos (h : d < 1) : 0 < infoRate d hd h.le :=
  (capacity_pos d hd h).trans_le (operational_le_infoRate d hd h.le)

end
end DeletionCapacity.Structural.Information
