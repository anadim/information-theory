module

public import ExtraChannels.TwoUnicastDAG

/-!
# The two-unicast padded region (14)

The existing DAG code has a common input/output *register* width. The
independent messages have lengths `a` and `c`: at each source we append
zeros, and at the sink we require the padded message back. The denominator
of joint success is therefore `2^(a+c)`, not the size of the register cube.
All rates below are two-sided limits. The outer criterion uses success
`2^(-o(n))`, not a claim that such success always gives reliable codes.
-/

@[expose] public section

noncomputable section

namespace NetworkCoding.TwoUnicast.Padded

open IndexCoding Finset
open IndexDAG (pad pad_injective)

variable {v k a c t n b j p s : ℕ} {G : DAGNetwork 2} {I : IndexInstance v}
  {A B : ℝ}

def graph (direct : Bool) (I : IndexInstance v) (k : ℕ) : DAGNetwork 2 :=
  if direct then DepthFive.network I k else twoUnicastOfIndex I k

def winners (C : MultiUnicastCode G t n) (ha : a ≤ t) (hc : c ≤ t) :=
  univ.filter fun w => C.Success (pack ha hc w)

def success (C : MultiUnicastCode G t n) (ha : a ≤ t) (hc : c ≤ t) :=
  ((winners C ha hc).card : ℝ) / (2 : ℝ) ^ (a + c)

theorem success_one_iff (C : MultiUnicastCode G t n) (ha : a ≤ t) (hc : c ≤ t) :
    success C ha hc = 1 ↔ ∀ w, C.Success (pack ha hc w) := by
  have h : Fintype.card (Bits a × Bits c) = 2 ^ (a + c) := by simp [pow_add]
  rw [success, div_eq_one_iff_eq (by positivity), ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow,
    Nat.cast_inj, ← h, card_eq_iff_eq_univ, eq_univ_iff_forall]
  simp [winners]

/-- Two individual injections and the total-bit version of (13), with
the exact logarithmic success penalty. -/
theorem finite_converse (C : MultiUnicastCode G t n) (ha : a ≤ t) (hc : c ≤ t)
    (D : Panel I k t n) (hD : D.successSet = C.successSet)
    (hn : 0 < n) (hq : 0 < success C ha hc) :
    let e := -Real.logb 2 (success C ha hc) / n
    (a : ℝ) / n ≤ v + e ∧ (c : ℝ) / n ≤ v + e ∧
      (a : ℝ) / n + (c : ℝ) / n ≤ 2 * v - max 0 (BroadcastRate I - k) / 2 + e := by
  let W := winners C ha hc
  let f := pack ha hc
  let q := success C ha hc
  have mem (w) (hw : w ∈ W) : f w ∈ D.successSet := by
    rw [hD]
    exact C.mem_successSet.mpr (mem_filter.mp hw).2
  have read (i : Fin 2) {w w'} (hw : w ∈ W) (hw' : w' ∈ W)
      (he : D.finalWords i (f w) = D.finalWords i (f w')) : f w i = f w' i :=
    D.terminal i _ (mem w hw) _ (mem w' hw') (congrFun he)
  have eq : q * (2 : ℝ) ^ (a + c) = W.card := div_mul_cancel₀ _ (by positivity)
  have count {r : ℕ} (h : W.card ≤ 2 ^ r) : Real.logb 2 q + (a + c : ℝ) ≤ r := by
    have hl : q * (2 : ℝ) ^ (a + c) ≤ 2 ^ r := eq.trans_le (by exact_mod_cast h)
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos hq (by positivity)) hl
    rwa [Real.logb_mul hq.ne' (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, mul_one, Nat.cast_add] at this
  have hA : W.card ≤ 2 ^ (n * v + c) := by
    let key (w : Bits a × Bits c) := (D.finalWords 0 (f w), w.2)
    have inj : Set.InjOn key W := by
      intro w hw w' hw' he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      exact Prod.ext (pad_injective ha (read 0 hw hw' he₁)) he₂
    simpa [pow_add, pow_mul] using card_le_card_of_injOn key (fun _ _ => mem_univ _) inj
  have hB : W.card ≤ 2 ^ (n * v + a) := by
    let key (w : Bits a × Bits c) := (D.finalWords 1 (f w), w.1)
    have inj : Set.InjOn key W := by
      intro w hw w' hw' he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      exact Prod.ext he₂ (pad_injective hc (read 1 hw hw' he₁))
    simpa [pow_add, pow_mul] using card_le_card_of_injOn key (fun _ _ => mem_univ _) inj
  have hW : W.card ≤ D.successSet.card :=
    card_le_card_of_injOn f mem (pack_injective ha hc).injOn
  have hs := D.sum_gap_of_success hn hq (m := a + c) (eq.trans_le (Nat.cast_le.mpr hW))
  have h₁ := count hA
  have h₂ := count hB
  push_cast at hs h₁ h₂
  rw [add_div, mul_div_assoc] at hs
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only
  unfold q at h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · rw [neg_div]; linarith

inductive Criterion
  | zero
  | average
  | exponent

def Criterion.ok (q ε : ℝ) (n : ℕ) : Criterion → Prop
  | .zero => q = 1
  | .average => 1 - q ≤ ε
  | .exponent => 0 < q ∧ -Real.logb 2 q / n ≤ ε

def Achieves (G : DAGNetwork 2) (z : Criterion) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (a c n t : ℕ) (ha : a ≤ t) (hc : c ≤ t) (C : MultiUnicastCode G t n),
      0 < n ∧ N ≤ n ∧ |(a : ℝ) / n - A| ≤ ε ∧ |(c : ℝ) / n - B| ≤ ε ∧
        z.ok (success C ha hc) ε n

variable {z : Criterion} {direct : Bool}

private theorem Criterion.penalty {q ε : ℝ} (h : z.ok q ε n) (hε : ε ≤ 1 / 2)
    (hn : 0 < n) (hl : 1 / (n : ℝ) ≤ ε) : 0 < q ∧ -Real.logb 2 q / n ≤ ε := by
  have half (hq : 1 / 2 ≤ q) : 0 < q ∧ -Real.logb 2 q / n ≤ ε := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hq
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hlog
    exact ⟨by linarith, (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hl⟩
  cases z with
  | zero => exact half (by change q = 1 at h; linarith)
  | average => exact half (by change 1 - q ≤ ε at h; linarith)
  | exponent => exact h

theorem converse (h : Achieves (graph direct I k) z A B) :
    A ≤ v ∧ B ≤ v ∧ A + B ≤ 2 * v - max 0 (BroadcastRate I - k) / 2 := by
  have aux (ε : ℝ) (hε : 0 < ε) :
      A ≤ v + ε ∧ B ≤ v + ε ∧ A + B ≤ 2 * v - max 0 (BroadcastRate I - k) / 2 + ε := by
    let δ := min (ε / 3) (1 / 2)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨a, c, n, t, ha, hc, C, hn, hNn, hA, hB, he⟩ := h.2.2 δ hδ N
    have hn' : 1 / (n : ℝ) ≤ δ :=
      (div_le_iff₀ (by positivity)).mpr (by
        rw [mul_comm]
        exact (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hNn)) |>.le)
    obtain ⟨hq, hq'⟩ := Criterion.penalty he (min_le_right _ _) hn hn'
    obtain ⟨D, hD⟩ : ∃ D : Panel I k t n, D.successSet = C.successSet := by
      cases direct
      · exact ⟨.ofCode C, rfl⟩
      · exact ⟨DepthFive.relax C, rfl⟩
    obtain ⟨h₁, h₂, hs⟩ := finite_converse C ha hc D hD hn hq
    have hd : δ ≤ ε / 3 := min_le_left _ _
    rw [abs_le] at hA hB
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨le_of_forall_pos_le_add fun ε hε => (aux ε hε).1,
    le_of_forall_pos_le_add fun ε hε => (aux ε hε).2.1,
    le_of_forall_pos_le_add fun ε hε => (aux ε hε).2.2⟩

theorem Family.bound (F : Family s p j) (I : IndexInstance v) (b : ℕ)
    (h : Achieves (graph direct (F.index I) (b + s)) z A B) :
    A ≤ ↑(v + s) ∧ B ≤ ↑(v + s) ∧
      A + B ≤ 2 * ↑(v + s) - max 0 (BroadcastRate I - b) / 2 := by
  simpa only [F.beta, Nat.cast_add b s, add_sub_add_right_eq_sub] using converse h

private theorem pad_pad {m : ℕ} (h : m ≤ a) (ha : a ≤ t) (x : Bits m) :
    pad (h.trans ha) x = pad ha (pad h x) := by
  funext i
  by_cases hi : i.val < a
  · simp [pad, hi]
  · simp [pad, hi, not_lt.mpr (h.trans (not_lt.mp hi))]

private theorem restrict_length {ε R : ℝ} (hR : 0 ≤ R) (hn : 0 < n)
    (hε : 1 ≤ ε * n) (ha : R - ε ≤ (a : ℝ) / n) :
    ∃ m ≤ a, |(m : ℝ) / n - R| ≤ ε := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m := min a ⌊R * n⌋₊
  have hi : (m : ℝ) / n ≤ R :=
    (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity)))
  have lo : R - ε ≤ (m : ℝ) / n := by
    rw [le_div_iff₀ hn']
    simp only [m, Nat.cast_min]
    exact le_min ((le_div_iff₀ hn').mp ha) (by linarith [Nat.lt_floor_add_one (R * n)])
  exact ⟨m, min_le_left _ _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Restrict *separately* to the requested lengths. A direct panel may
simulate the original graph before the restriction. -/
private theorem of_perfect (direct : Bool) (z : Criterion) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (make : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ (a c n t : ℕ) (ha : a ≤ t) (hc : c ≤ t)
        (C : MultiUnicastCode (twoUnicastOfIndex I k) t n),
        0 < n ∧ N ≤ n ∧ A - ε ≤ (a : ℝ) / n ∧ B - ε ≤ (c : ℝ) / n ∧
          ∀ w, C.Success (pack ha hc w)) :
    Achieves (graph direct I k) z A B := by
  refine ⟨hA, hB, fun ε hε N => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨a, c, n, t, ha, hc, C, hn, hN, hr, hs, hC⟩ := make ε hε (max M N)
  have hlarge : 1 ≤ ε * n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hM.trans_le (Nat.cast_le.mpr (le_of_max_le_left hN)))).le
  obtain ⟨u, hu, hu'⟩ := restrict_length hA hn hlarge hr
  obtain ⟨w, hw, hw'⟩ := restrict_length hB hn hlarge hs
  obtain ⟨D, hD⟩ : ∃ D : MultiUnicastCode (graph direct I k) t n, D.out = C.out := by
    cases direct
    · exact ⟨C, rfl⟩
    · exact ⟨DepthFive.shortcut C, rfl⟩
  refine ⟨u, w, n, t, hu.trans ha, hw.trans hc, D, hn, le_of_max_le_right hN, hu', hw', ?_⟩
  have he : success D (hu.trans ha) (hw.trans hc) = 1 := by
    rw [success_one_iff]
    intro x
    have hp : pack (hu.trans ha) (hw.trans hc) x = pack ha hc (pad hu x.1, pad hw x.2) := by
      simp only [pack]
      rw [pad_pad hu ha, pad_pad hw hc]
    rw [hp, MultiUnicastCode.Success, hD]
    exact hC _
  rw [he]
  cases z <;> simp [Criterion.ok, hε.le]

private theorem of_common (direct : Bool) (z : Criterion) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {R : ℝ} (ha : A ≤ R) (hb : B ≤ R)
    (h : NetAchievableWithError (twoUnicastOfIndex I k) true R) :
    Achieves (graph direct I k) z A B := by
  apply of_perfect direct z hA hB
  intro ε hε N
  obtain ⟨t, n, C, hn, hN, hr, hz⟩ := h.2 ε hε N
  exact ⟨t, t, n, t, le_rfl, le_rfl, C, hn, hN, by linarith, by linarith, fun _ => hz _⟩

def sumRates (G : DAGNetwork 2) (z : Criterion) : Set ℝ :=
  {r | ∃ A B, Achieves G z A B ∧ A + B = r}

theorem Family.sum_optimum (F : Family s p j) (I : IndexInstance v) (b : ℕ)
    (hp : 0 < p) (hspace : p * (v - b) ≤ 4 * j) (direct : Bool) (z : Criterion) :
    IsGreatest (sumRates (graph direct (F.index I) (b + s)) z)
      (2 * ↑(v + s) - max 0 (BroadcastRate I - b) / 2) := by
  have h := F.achievable I b hp hspace true
  refine ⟨⟨_, _, of_common direct z h.1 h.1 le_rfl le_rfl h, by ring⟩, ?_⟩
  rintro _ ⟨A, B, hAB, rfl⟩
  exact (F.bound I b hAB).2.2

theorem five_sum_capacity (I : IndexInstance v) (b j : ℕ) (hj : 1 ≤ j)
    (hspace : v ≤ b + 3 * j) (direct : Bool) (z : Criterion) :
    sSup (sumRates (graph direct ((five j).index I) (b + 5 * j)) z) =
      2 * ↑(v + 5 * j) - max 0 (BroadcastRate I - b) / 2 :=
  ((five j).sum_optimum I b (by decide) (by omega) direct z).csSup_eq

theorem ordered_sum_capacity (I : IndexInstance v) (b j : ℕ) (hspace : v - b ≤ 2 * j)
    (direct : Bool) (z : Criterion) :
    sSup (sumRates (graph direct ((ordered j).index I) (b + (1 + 2 * j))) z) =
      2 * ↑(v + (1 + 2 * j)) - max 0 (BroadcastRate I - b) / 2 :=
  ((ordered j).sum_optimum I b (by decide) (by omega) direct z).csSup_eq

/-- Charge the first source up to its available deficit, rounded down.
The second source absorbs at most one extra plane. -/
private theorem split_budget {q : ℕ} {ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) (ht : 1 ≤ ε * t) (hq : (q : ℝ) ≤ (2 * (A + B) + ε) * t) :
    ∃ x y : ℕ, x + y = q ∧ (x : ℝ) ≤ 2 * (A + ε) * t ∧ (y : ℝ) ≤ 2 * (B + ε) * t := by
  let x := min q ⌊2 * A * t⌋₊
  have hx : x ≤ q := min_le_left _ _
  have hx' : (x : ℝ) ≤ 2 * A * t :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  refine ⟨x, q - x, Nat.add_sub_of_le hx, by linarith, ?_⟩
  rcases le_total q ⌊2 * A * t⌋₊ with h | h
  · rw [show x = q from min_eq_left h, Nat.sub_self, Nat.cast_zero]
    positivity
  · rw [Nat.cast_sub hx, show x = _ from min_eq_right h]
    linarith [Nat.lt_floor_add_one (2 * A * t)]

/-- Equation (14), on either graph, with zero error, vanishing joint
average error, or zero success exponent. This includes `j = 0`. -/
theorem ordered_region (I : IndexInstance v) (b j : ℕ) (hspace : v - b ≤ 2 * j)
    (direct : Bool) (z : Criterion) (A B : ℝ) :
    let m := v + (1 + 2 * j)
    Achieves (graph direct ((ordered j).index I) (b + (1 + 2 * j))) z A B ↔
      0 ≤ A ∧ 0 ≤ B ∧ A ≤ m ∧ B ≤ m ∧ A + B ≤ 2 * m - max 0 (BroadcastRate I - b) / 2 := by
  intro m
  constructor
  · exact fun h => ⟨h.1, h.2.1, (ordered j).bound I b h⟩
  rintro ⟨ha, hb, hA, hB, hs⟩
  rcases eq_zero_or_pos j with rfl | hj
  · have hv : BroadcastRate I ≤ b := (broadcastRate_le_card I).trans (Nat.cast_le.mpr (by omega))
    have h := (ordered 0).achievable I b (by decide) (by omega) true
    rw [max_eq_left (sub_nonpos.mpr hv), zero_div, sub_zero] at h
    exact of_common direct z ha hb hA hB h
  apply of_perfect direct z ha hb
  intro ε hε N
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨t, l, D, ht, hN, hl, hq, hD⟩ := Family.nearExcess I b hε (max M N)
  have hlarge : 1 ≤ ε * t := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hM.trans_le (Nat.cast_le.mpr (le_of_max_le_left hN)))).le
  have he : max 0 (BroadcastRate I - b) + ε ≤ 2 * ((m - A) + (m - B)) + ε := by linarith
  obtain ⟨x, y, hxy, hx, hy⟩ := split_budget (sub_nonneg.mpr hA) (sub_nonneg.mpr hB) hε
    hlarge (hq.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
  obtain ⟨a, c, u, ⟨P⟩, hu, h₁, h₂⟩ := ordered_split I b j hspace D hD hl x y hxy
  let F := ordered j
  obtain ⟨C, hC⟩ := P.realizeAt (F.index I) (F.label v) (fun i k => (F.side I i k).mpr)
    hu (le_max_left a c) (le_max_right a c)
  have rate {r : ℝ} {d w : ℕ} (hd : d + j * w = m * (t * (2 * j)))
      (hw : (w : ℝ) ≤ 2 * (m - r + ε) * t) : r - ε ≤ (d : ℝ) / ↑(t * (2 * j)) := by
    have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) hd
    rw [le_div_iff₀ (by positivity)]
    push_cast at eq ⊢
    nlinarith only [eq, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j)]
  exact ⟨a, c, _, _, _, _, C, by positivity,
    (le_of_max_le_right hN).trans (Nat.le_mul_of_pos_right _ (by positivity)),
    rate h₁ hx, rate h₂ hy, hC⟩

#print axioms success_one_iff
#print axioms finite_converse
#print axioms Criterion.penalty
#print axioms converse
#print axioms Family.bound
#print axioms pad_pad
#print axioms restrict_length
#print axioms of_perfect
#print axioms of_common
#print axioms Family.sum_optimum
#print axioms five_sum_capacity
#print axioms ordered_sum_capacity
#print axioms split_budget
#print axioms ordered_region

end NetworkCoding.TwoUnicast.Padded
