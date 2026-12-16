import DeletionCapacity.Structural.RenewalBackground
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sharp windows on the survivor clock and conditional rate criteria

`clip q j x` keeps the first `j` marks and pads a shortage by zeros. Its
mean row entropy has a limit under longer raw prefixes, uniformly over
stationary inputs. This defines conditioning on the entire input without
adding either a count or flags to the receiver's observation.

`h` and `g` are block entropies in nats. `a` and `b` are increments in
bits per mark, `F` and `A` in bits per raw site. Indices start at one;
index zero repeats the first increment.
-/

namespace DeletionCapacity.Structural.WindowHierarchy

open BDCFormal Information Finset Filter Topology Trace Real

noncomputable section
set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β] {q : DeletionRate} {μ : StationaryLaw}
  {i j k m n : ℕ}

def pad (j : ℕ) (y : Word) : BitWord j := fun i => y[i.val]?.getD false

theorem pad_cons (a : Bool) (y : Word) :
    pad (j+1) (a :: y) = Fin.cons a (pad j y) := by
  funext i
  cases i using Fin.cases <;> simp [pad]

theorem pad_take (y : Word) (hy : j ≤ y.length) :
    List.ofFn (pad j y) = y.take j := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hy])
  intro i hi _
  have h : i < j := by simpa using hi
  simp [pad, List.getElem?_eq_getElem (h.trans_le hy)]

def clip (q : DeletionRate) (j : ℕ) (x : Word) : Law (BitWord j) :=
  (W q x).map (fun y => pad j y.val)

theorem clip_mean (q : DeletionRate) (j : ℕ) (x : Word) (f : BitWord j → ℝ) :
    ∑ z, (clip q j x).mass z * f z = E q x (fun y => f (pad j y)) :=
  Law.map_expectation _ _ _

theorem clip_mass (q : DeletionRate) (x : Word) (z : BitWord j) :
    (clip q j x).mass z = E q x (fun y => if pad j y = z then 1 else 0) := by
  simp [clip, Law.map, E, mul_ite]

theorem clip_fn (q : DeletionRate) (j : ℕ) (x : BitWord n) :
    clip q j (List.ofFn x) = (row q x).map (fun y => pad j y.val) := by
  ext z
  rw [clip_mass, E_fn]
  simp [Law.map, mul_ite]

theorem clip_front (q : DeletionRate) (j : ℕ) (x : Word) :
    (clip q (j+1) x).map (front j 1) = clip q j x := by
  rw [clip, Law.map_comp]; rfl

theorem clip_cons (q : DeletionRate) (j : ℕ) (a : Bool) (x : Word) :
    clip q (j+1) (a :: x) =
      (clip q (j+1) x).blend ((clip q j x).map (Fin.cons a)) q.d q.pos.le q.lt_one.le := by
  ext z
  rw [clip_mass, E_cons, clip, clip, Law.map_comp]
  simp only [Law.blend, Law.map, E, pad_cons, Function.comp_apply, mul_ite, mul_one, mul_zero]

def defect (q : DeletionRate) (j n : ℕ) : ℝ := 2^j * (q.d + q.s/2)^n

theorem defect_limit (q : DeletionRate) (j : ℕ) :
    Tendsto (defect q j) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (add_nonneg q.pos.le (half_pos q.s_pos).le) (by unfold DeletionRate.s; linarith [q.lt_one])
  unfold defect
  simpa using h.const_mul ((2:ℝ)^j)

theorem shortage (q : DeletionRate) (j : ℕ) (x : Word) :
    E q x (fun y => if y.length < j then 1 else 0) ≤ defect q j x.length := by
  have h : E q x (fun y => (1/2:ℝ)^y.length) = (q.d + q.s/2)^x.length := by
    induction x with
    | nil => simp
    | cons a x ih =>
      simp only [E_cons, List.length_cons, pow_succ', E_mul, ih]
      ring
  rw [defect, ← h, ← E_mul]
  apply E_mono
  intro y
  split
  · next hy =>
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hy.le
  · positivity

theorem mass_prefix (q : DeletionRate) (x : Word) (z : BitWord j) :
    q.tracePrefix (List.ofFn z) x ≤ (clip q j x).mass z ∧
    (clip q j x).mass z ≤ q.tracePrefix (List.ofFn z) x + defect q j x.length := by
  rw [clip_mass, ← E_prefix]
  have e (y : Word) (hy : j ≤ y.length) :
      List.ofFn z <+: y ↔ pad j y = z := by
    rw [List.prefix_iff_eq_take, List.length_ofFn, ← pad_take y hy, List.ofFn_injective.eq_iff,
      eq_comm]
  constructor
  · apply E_mono
    intro y
    by_cases h : List.ofFn z <+: y
    · have hy : j ≤ y.length := by simpa using h.length_le
      simp [h, (e y hy).mp h]
    · simp only [ite_eq_right h]; split <;> norm_num
  · refine le_trans ?_ (add_le_add le_rfl (shortage q j x))
    rw [← E_add]
    apply E_mono
    intro y
    by_cases hy : j ≤ y.length
    · simp [e y hy, not_lt.mpr hy]
    · simp only [ite_eq_left (not_le.mp hy)]
      split_ifs <;> norm_num

private def Stable (f : Word → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ x y : Word, N ≤ x.length → |f (x ++ y) - f x| ≤ ε

private theorem mass_stable (q : DeletionRate) (z : BitWord j) :
    Stable (fun x => (clip q j x).mass z) := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((defect_limit q j).eventually (gt_mem_nhds he))
  refine ⟨N,fun x y hx => ?_⟩
  let f := fun u => if pad j u = z then (1:ℝ) else 0
  have h (u : Word) :
      |E q y (fun v => f (u ++ v)) - f u| ≤ if u.length < j then 1 else 0 := by
    rw [← E_const q y (f u), ← E_sub]
    refine (E_abs ..).trans ?_
    rw [← E_const q y (if u.length < j then 1 else 0)]
    apply E_mono
    intro v
    by_cases hu : u.length < j
    · simp only [f, ite_eq_left hu]; split_ifs <;> norm_num
    · have hu' : pad j (u ++ v) = pad j u := by
        funext t
        simp only [pad, List.getElem?_append_left (t.isLt.trans_le (not_lt.mp hu))]
      simp [f, hu, hu']
  dsimp only
  rw [clip_mass, clip_mass, E_append, ← E_sub]
  exact (E_abs ..).trans ((E_mono q x h).trans ((shortage ..).trans (hN _ hx).le))

private theorem entropy_stable (q : DeletionRate) (j : ℕ) :
    Stable (fun x => (clip q j x).entropy) := by
  intro ε he
  let r := ε / Fintype.card (BitWord j)
  have hc : 0 < (Fintype.card (BitWord j) : ℝ) := by positivity
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0:ℝ) 1) continuous_negMulLog.continuousOn) r (div_pos he hc)
  choose N hN using fun z : BitWord j => mass_stable q z (δ/2) (half_pos hd)
  refine ⟨univ.sup N,fun x y hx => ?_⟩
  simp only [Law.entropy_eq_negMulLog, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hr : ∑ _ : BitWord j, r = ε := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  refine le_trans ?_ hr.le
  apply sum_le_sum
  intro z hz
  rw [← Real.dist_eq]
  apply le_of_lt
  refine h _ ⟨Law.nonneg _ _, Law.mass_le_one _ _⟩ _ ⟨Law.nonneg _ _, Law.mass_le_one _ _⟩ ?_
  rw [Real.dist_eq]
  exact (hN z x y ((le_sup hz).trans hx)).trans_lt (half_lt_self hd)

private theorem mean_close (f : Word → ℝ) (μ : StationaryLaw) {ε : ℝ}
    (h : ∀ x y : Word, n ≤ x.length → |f (x ++ y) - f x| ≤ ε) (hm : n ≤ m) :
    |μ.mean m f - μ.mean n f| ≤ ε := by
  rw [← mean_take μ hm, ← avg_sub]
  rw [StationaryLaw.mean_apply]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun x => μ x * ε) ?_).trans_eq ?_)
  · intro x hx
    rw [abs_mul, abs_of_nonneg (μ.nonneg x)]
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    simpa using h (x.take n) (x.drop n) (by simp [mem_words.mp hx, hm])
  · rw [← sum_mul, μ.total, one_mul]

private def avgLim (μ : StationaryLaw) (f : Word → ℝ) :=
  limUnder atTop (fun n => μ.mean n f)

private theorem Stable.tendsto {f : Word → ℝ} (hf : Stable f) (μ : StationaryLaw) :
    Tendsto (fun n => μ.mean n f) atTop (𝓝 (avgLim μ f)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := hf (ε/2) (half_pos he)
  refine ⟨N,fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact (mean_close f μ hN hm).trans_lt (half_lt_self he)

private theorem Stable.cont {f : Word → ℝ} (hf : Stable f) {ν : ℕ → StationaryLaw}
    (hl : ∀ w, Tendsto (fun i => ν i w) atTop (𝓝 (μ w))) :
    Tendsto (fun i => avgLim (ν i) f) atTop (𝓝 (avgLim μ f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := hf (ε/4) (by positivity)
  have h (P : StationaryLaw) : |avgLim P f - P.mean n f| ≤ ε/4 :=
    le_of_tendsto (((hf.tendsto P).sub_const _).abs)
      (eventually_atTop.2 ⟨n, fun _ hm => mean_close f P hn hm⟩)
  have ht : Tendsto (fun i => (ν i).mean n f) atTop (𝓝 (μ.mean n f)) :=
    tendsto_finsetSum _ fun _ _ => (hl _).mul_const _
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  rw [abs_lt] at hi ⊢
  constructor <;> linarith only [he, hi, abs_le.mp (h (ν i)), abs_le.mp (h μ)]

def markLaw (q : DeletionRate) (μ : StationaryLaw) (j n : ℕ) :=
  (μ.block n).mix (fun x => clip q j (List.ofFn x))

theorem mark_mass (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (z : BitWord j) :
    (markLaw q μ j n).mass z = μ.mean n (fun x => (clip q j x).mass z) :=
  (mean_fn μ n (fun x => (clip q j x).mass z)).symm

theorem mark_limit (q : DeletionRate) (μ : StationaryLaw) (z : BitWord j) :
    Tendsto (fun n => (markLaw q μ j n).mass z) atTop
      (𝓝 (((q.survivor μ).block j).mass z)) := by
  have h := q.tendsto_tracePrefix μ (List.ofFn z)
  have ht := h.add (defect_limit q j)
  rw [add_zero] at ht
  refine h.squeeze ht (fun n => ?_) (fun n => ?_)
  · rw [mark_mass]; exact avg_mono μ n fun x _ => (mass_prefix q x z).1
  · rw [mark_mass, ← avg_const μ n (defect q j n), ← avg_add]
    exact avg_mono μ n fun x hx => by rw [← hx]; exact (mass_prefix q x z).2

def h (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  ((q.survivor μ).block j).entropy

def g (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  avgLim μ (fun x => (clip q j x).entropy)

theorem h_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => (markLaw q μ j n).entropy) atTop (𝓝 (h q μ j)) :=
  entropy_tendsto (mark_limit q μ)

theorem g_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => μ.mean n (fun x => (clip q j x).entropy)) atTop (𝓝 (g q μ j)) :=
  (entropy_stable q j).tendsto μ

def a (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  (h q μ (j-1+1) - h q μ (j-1)) / log 2

def b (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  (g q μ (j-1+1) - g q μ (j-1)) / log 2

def F (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  q.s * (a q μ j - b q μ j)

def A (q : DeletionRate) (j : ℕ) :=
  sSup (Set.range (fun μ => F q μ j))

theorem F_cont (q : DeletionRate) (j : ℕ) {ν : ℕ → StationaryLaw}
    (hl : ∀ w, Tendsto (fun i => ν i w) atTop (𝓝 (μ w))) :
    Tendsto (fun i => F q (ν i) j) atTop (𝓝 (F q μ j)) := by
  have ht (k : ℕ) (z : BitWord k) (P : StationaryLaw) :
      avgLim P (fun x => (clip q k x).mass z) = ((q.survivor P).block k).mass z := by
    apply Tendsto.limUnder_eq
    simpa only [mark_mass] using mark_limit q P z
  have hh (k) : Tendsto (fun i => h q (ν i) k) atTop (𝓝 (h q μ k)) := by
    apply entropy_tendsto
    intro z
    simp_rw [← ht]
    exact (mass_stable q z).cont hl
  have hg (k) : Tendsto (fun i => g q (ν i) k) atTop (𝓝 (g q μ k)) :=
    (entropy_stable q k).cont hl
  exact ((((hh _).sub (hh _)).div_const _).sub
    (((hg _).sub (hg _)).div_const _)).const_mul _

/-! ## Output prediction and the first deletion coin -/

private theorem sum_cons (f : BitWord (j+1) → ℝ) :
    ∑ z, f z = ∑ w : BitWord j, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [Fin.consEquiv, add_comm]

theorem tail_mean (P : StationaryLaw) (f : BitWord j → ℝ) :
    ∑ z : BitWord (j+1), (P.block _).mass z * f (Fin.tail z) =
      ∑ w, (P.block _).mass w * f w := by
  rw [sum_cons]
  simp only [StationaryLaw.block, List.ofFn_cons, Fin.tail_cons, ← add_mul, P.left]

private def Predictor (f : BitWord (j+1) → ℝ) : Prop :=
  ∀ w : BitWord j, exp (-f (Fin.cons false w)) + exp (-f (Fin.cons true w)) = 1

private theorem predictor_bound (P : StationaryLaw) {f : BitWord (j+1) → ℝ}
    (hf : Predictor f) :
    (P.block (j+1)).entropy - (P.block j).entropy ≤ ∑ z, (P.block _).mass z * f z := by
  let V := P.block (j+1)
  let R := fun z : BitWord (j+1) => (P.block j).mass (Fin.tail z)
  have hr : ∑ z, R z * exp (-f z) = 1 := by
    rw [sum_cons]
    unfold Predictor at hf
    simp only [R, Fin.tail_cons, ← mul_add, hf, mul_one, Law.total]
  have he (z : BitWord (j+1)) :
      V.mass z - R z * exp (-f z) ≤
        V.mass z * log (V.mass z) - V.mass z * log (R z) + V.mass z * f z := by
    have hn : 0 ≤ R z := (P.block j).nonneg _
    by_cases hz : V.mass z = 0
    · simpa [hz] using mul_nonneg hn (exp_pos (-f z)).le
    have hp : 0 < R z := by
      have h : 0 < V.mass z := lt_of_le_of_ne (V.nonneg _) (Ne.symm hz)
      rw [← Fin.cons_self_tail z] at h
      change 0 < P (List.ofFn (Fin.cons (z 0) (Fin.tail z))) at h
      rw [List.ofFn_cons] at h
      exact h.trans_le (P.append_le_right [z 0] _)
    have hv := Law.gibbs_term _ _ (V.nonneg z) (mul_pos hp (exp_pos (-f z)))
    rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hv
    exact hv.trans_eq (by ring)
  have hh := sum_le_sum (s := univ) fun z _ => he z
  rw [sum_sub_distrib, V.total, hr, sum_add_distrib, sum_sub_distrib] at hh
  have ht := tail_mean P (fun w : BitWord j => log ((P.block j).mass w))
  unfold V R at hh
  rw [ht] at hh
  unfold Law.entropy
  linarith

private theorem near_predictor (P : StationaryLaw) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ f : BitWord (j+1) → ℝ, Predictor f ∧
      ∑ z, (P.block _).mass z * f z ≤ (P.block (j+1)).entropy - (P.block j).entropy + ε := by
  let U := P.block j
  let V := P.block (j+1)
  let t := ε / (Fintype.card (BitWord j) : ℝ)
  have hc : 0 < (Fintype.card (BitWord j) : ℝ) := by positivity
  have ht : 0 < t := div_pos he hc
  let f := fun z : BitWord (j+1) => log (U.mass (Fin.tail z) + t) - log (V.mass z + t/2)
  have e (z) : exp (-f z) = (V.mass z + t/2) / (U.mass (Fin.tail z) + t) := by
    rw [show -f z = _ from neg_sub .., exp_sub,
      exp_log (add_pos_of_nonneg_of_pos (V.nonneg _) (half_pos ht)),
      exp_log (add_pos_of_nonneg_of_pos (U.nonneg _) ht)]
  refine ⟨f,fun w => ?_,?_⟩
  · rw [e, e, Fin.tail_cons, Fin.tail_cons, ← add_div, div_eq_iff
      (add_pos_of_nonneg_of_pos (U.nonneg _) ht).ne']
    simp only [V, U, StationaryLaw.block, List.ofFn_cons]
    linarith only [P.left (List.ofFn w)]
  · have hu (w) : U.mass w * log (U.mass w + t) ≤ U.mass w * log (U.mass w) + t := by
      have hh := Law.gibbs_term _ _ (U.nonneg w) (add_pos_of_nonneg_of_pos (U.nonneg w) ht)
      linarith
    have hv (z) : V.mass z * log (V.mass z) ≤ V.mass z * log (V.mass z + t/2) := by
      rcases (V.nonneg z).eq_or_lt with hz|hz
      · rw [← hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (log_le_log hz (le_add_of_nonneg_right
        (half_pos ht).le)) hz.le
    have hs := sum_le_sum (s := univ) fun w _ => hu w
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hs
    simp only [f, mul_sub, sum_sub_distrib]
    rw [tail_mean P (fun w => log (U.mass w + t))]
    change _ ≤ V.entropy - U.entropy + ε
    unfold Law.entropy
    linarith only [hs, sum_le_sum (s := univ) fun z _ => hv z]

private theorem front_cons (c : Bool) (z : BitWord (j+1)) :
    front (j+1) 1 (Fin.cons c z) = Fin.cons c (front j 1 z) := by
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i i
    change (Fin.cons c z : BitWord (j+2)) (Fin.castAdd 1 i).succ = _
    simp [front]

theorem a_antitone (q : DeletionRate) (μ : StationaryLaw) : Antitone (a q μ) := by
  apply antitone_nat_of_succ_le
  intro j
  cases j with
  | zero => exact le_rfl
  | succ k =>
    let P := q.survivor μ
    apply (div_le_div_iff_of_pos_right log_two).mpr
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨f,hf,hu⟩ := near_predictor P k he
    have hg : Predictor (f ∘ front (k+1) 1) := by
      intro z
      simp only [Function.comp_apply, front_cons]
      exact hf _
    have hb := predictor_bound P hg
    simp only [Function.comp_apply] at hb
    rw [← Law.map_expectation (P.block (k+1+1)) (front (k+1) 1) f, P.block_front] at hb
    exact hb.trans hu

theorem a_le_one (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) : a q μ j ≤ 1 := by
  let P := q.survivor μ
  have hc : Predictor (fun _ : BitWord (j-1+1) => log 2) := by
    intro w; rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  have hv := predictor_bound P hc
  rw [← sum_mul, Law.total, one_mul] at hv
  exact (div_le_one log_two).mpr hv

theorem cons_inj (c : Bool) :
    Function.Injective (fun w : BitWord j => (Fin.cons c w : BitWord (j+1))) := by
  intro x y he
  simpa using congrArg (fun z : BitWord (j+1) => Fin.tail z) he

/-- Information about the first flag carried by the first `j+1` padded marks. -/
def flagGain (q : DeletionRate) (j : ℕ) (x : Word) :=
  (clip q (j+1) x).entropy - q.d*(clip q (j+1) x.tail).entropy - q.s*(clip q j x.tail).entropy

theorem flagGain_mono (q : DeletionRate) (j : ℕ) (c : Bool) (x : Word) :
    flagGain q j (c::x) ≤ flagGain q (j+1) (c::x) := by
  have e : ((clip q (j+1) x).map (Fin.cons c)).map (front (j+1) 1) =
      (clip q j x).map (Fin.cons c) := by
    rw [Law.map_comp, ← clip_front q j x, Law.map_comp]
    exact congrArg (fun f => (clip q (j+1) x).map f) (funext (front_cons c))
  have hf := Law.entropy_gap_map_le (clip q (j+2) x) ((clip q (j+1) x).map (Fin.cons c))
    (front (j+1) 1) q.d q.pos q.lt_one
  rw [clip_front, e, ← clip_cons, ← clip_cons,
    Law.entropy_map_injective _ _ (cons_inj _), Law.entropy_map_injective _ _ (cons_inj _)] at hf
  exact hf

theorem flagGain_le (q : DeletionRate) (j : ℕ) (c : Bool) (x : Word) :
    flagGain q j (c::x) ≤ H q (c::x) - H q x := by
  induction x using List.ofFnRec with
  | h n z =>
    let f := fun y : Output (n+1) => pad (j+1) y.val
    have e : (row q z).map (f ∘ Output.prepend c) =
        (clip q j (List.ofFn z)).map (Fin.cons c) := by
      rw [clip_fn, Law.map_comp]
      exact congrArg (fun g => (row q z).map g) (funext fun y => pad_cons c y.val)
    have h' := Law.entropy_injective_blend_lower (row q z) Output.embed (Output.prepend c)
      (Output.embed_injective _) (Output.prepend_injective _ _) f q.d q.pos q.lt_one
    rw [e, show (row q z).map (f ∘ Output.embed) = _ from (clip_fn q (j+1) z).symm,
      ← clip_cons, Law.entropy_map_injective _ _ (cons_inj _)] at h'
    rw [← List.ofFn_cons, H_fn, H_fn, row, deletionChannel_cons, List.ofFn_cons]
    exact le_sub_iff_add_le'.mpr h'

private theorem mean_tail (μ : StationaryLaw) (n : ℕ) (f : Word → ℝ) :
    μ.mean (n+1) (fun x => f x.tail) = μ.mean n f := μ.mean_cons n fun _ _ => rfl

theorem flagGain_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => μ.mean (n+1) (flagGain q j)) atTop
      (𝓝 (q.s * (g q μ (j+1) - g q μ j))) := by
  have h := (((g_limit q μ (j+1)).comp (tendsto_add_atTop_nat 1)).sub
    ((g_limit q μ (j+1)).const_mul q.d)).sub ((g_limit q μ j).const_mul q.s)
  rw [show g q μ (j+1) - q.d*g q μ (j+1) - q.s*g q μ j =
    q.s * (g q μ (j+1) - g q μ j) by unfold DeletionRate.s; ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold flagGain
  simp only [Function.comp_apply, avg_sub, avg_mul]
  rw [mean_tail μ n (fun x => (clip q (j+1) x).entropy),
    mean_tail μ n (fun x => (clip q j x).entropy)]

theorem b_monotone (q : DeletionRate) (μ : StationaryLaw) : Monotone (b q μ) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero => exact le_rfl
  | succ k =>
    apply (div_le_div_iff_of_pos_right log_two).mpr
    apply le_of_mul_le_mul_left _ q.s_pos
    apply le_of_tendsto_of_tendsto (flagGain_limit q μ k) (flagGain_limit q μ (k+1))
    refine Eventually.of_forall fun n => avg_mono μ (n+1) ?_
    intro x hx
    cases x with
    | nil => simp at hx
    | cons c x => exact flagGain_mono q k c x

theorem b_nonneg (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) : 0 ≤ b q μ j := by
  apply div_nonneg _ log_two.le
  apply sub_nonneg.mpr
  apply le_of_tendsto_of_tendsto (g_limit q μ (j-1)) (g_limit q μ (j-1+1))
  refine Eventually.of_forall fun n => avg_mono μ _ fun x _ => ?_
  exact (clip_front q (j-1) x).symm ▸ Law.entropy_map_le _ (front (j-1) 1)

theorem F_antitone (q : DeletionRate) (μ : StationaryLaw) : Antitone (F q μ) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left
    (sub_le_sub (a_antitone q μ hij) (b_monotone q μ hij)) q.s_pos.le

theorem F_le_s (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) : F q μ j ≤ q.s :=
  mul_le_of_le_one_right q.s_pos.le
    ((sub_le_self _ (b_nonneg q μ j)).trans (a_le_one q μ j))

/-! ## The rate of each input is bounded by each window

Price each mark from the next `j` (zero padded) marks. The expected
one-site price converges to its stationary value. Data processing on
the first flag gives the matching debit without a boundary hypothesis.
-/

private def code (f : BitWord (j+1) → ℝ) : Word → ℝ
  | [] => 0
  | c::w => f (Fin.cons c (pad j w)) + code f w

private theorem code_sum {f : BitWord (j+1) → ℝ} (hf : Predictor f) (n : ℕ) :
    ∑ w ∈ words n, exp (-code f w) = 1 := by
  induction n with
  | zero => simp [words, code]
  | succ n ih =>
    unfold Predictor at hf
    rw [sum_words_succ]
    simp only [code, neg_add, exp_add, ← add_mul, hf, one_mul, ih]

private def profit (q : DeletionRate) (f : BitWord (j+1) → ℝ) (x : Word) :=
  E q x (code f) - H q x

private theorem profit_bound (q : DeletionRate) (μ : StationaryLaw)
    {f : BitWord (j+1) → ℝ} (hf : Predictor f) (n : ℕ) :
    n * μ.infoRate q * log 2 ≤ μ.mean n (profit q f) + log ((n:ℝ)+1) := by
  have hs : ∑ y : Output n, exp (-code f y.val) ≤ exp (log ((n:ℝ)+1)) := by
    rw [sum_output _ (fun y => exp (-code f y)), exp_log (by positivity)]
    simp [code_sum hf]
  have hc := kraft ((μ.block n).mix (row q)) (fun y => code f y.val) hs
  rw [Law.mix_expectation] at hc
  have hi := μ.block_lower q n
  rw [StationaryLaw.blockInfo, I, deletionInformation, le_div_iff₀ log_two, mutualInformation] at hi
  rw [mean_fn]
  simp only [profit, E_fn, H_fn, mul_sub, sum_sub_distrib]
  unfold row at hc ⊢
  linarith only [hi, hc]

private def localPrice (q : DeletionRate) (f : BitWord (j+1) → ℝ) (x : Word) :=
  E q x (fun y => f (pad (j+1) y))

private theorem price_limit (q : DeletionRate) (μ : StationaryLaw) (f : BitWord (j+1) → ℝ) :
    Tendsto (fun n => μ.mean n (localPrice q f)) atTop
      (𝓝 (∑ z, ((q.survivor μ).block _).mass z * f z)) := by
  have h := tendsto_finsetSum univ fun z _ => (mark_limit q μ z).mul_const (f z)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [markLaw, Law.mix_expectation, mean_fn]
  exact sum_congr rfl fun x _ => congrArg (_ * ·) (clip_mean q _ _ f)

private theorem profit_step (q : DeletionRate) (f : BitWord (j+1) → ℝ)
    (c : Bool) (x : Word) :
    profit q f (c::x) - profit q f x ≤
      localPrice q f (c::x) - q.d * localPrice q f x - flagGain q j (c::x) := by
  simp only [profit, localPrice, E_cons, code, E_add, pad_cons]
  have h := flagGain_le q j c x
  unfold DeletionRate.s
  linarith only [h]

private theorem profit_increment (q : DeletionRate) (μ : StationaryLaw)
    (f : BitWord (j+1) → ℝ) (n : ℕ) :
    μ.mean (n+1) (profit q f) - μ.mean n (profit q f) ≤
      μ.mean (n+1) (localPrice q f) - q.d * μ.mean n (localPrice q f) -
        μ.mean (n+1) (flagGain q j) := by
  rw [← mean_tail μ n (profit q f), ← mean_tail μ n (localPrice q f), ← avg_sub,
    ← avg_mul, ← avg_sub, ← avg_sub]
  apply avg_mono
  intro x hx
  cases x with
  | nil => simp at hx
  | cons c x => exact profit_step q f c x

private theorem rate_predictor (q : DeletionRate) (μ : StationaryLaw)
    {f : BitWord (j+1) → ℝ} (hf : Predictor f) :
    μ.infoRate q * log 2 ≤ q.s *
      ((∑ z, ((q.survivor μ).block _).mass z * f z) - (g q μ (j+1) - g q μ j)) := by
  let T := ∑ z, ((q.survivor μ).block _).mass z * f z
  let r := fun n => μ.mean (n+1) (localPrice q f) - q.d*μ.mean n (localPrice q f) -
    μ.mean (n+1) (flagGain q j)
  have ht : Tendsto r atTop (𝓝 (q.s * (T - (g q μ (j+1) - g q μ j)))) := by
    rw [show q.s * (T - (g q μ (j+1) - g q μ j)) =
      T - q.d*T - q.s * (g q μ (j+1) - g q μ j) by unfold DeletionRate.s; ring]
    have hp := price_limit q μ f
    exact ((hp.comp (tendsto_add_atTop_nat 1)).sub (hp.const_mul _)).sub (flagGain_limit ..)
  let B := μ.mean 0 (profit q f)
  have hb := (potentialEnvelope_limit 0 (B/2)).mul_const (log 2)
  rw [zero_div, zero_mul] at hb
  have hd := ht.cesaro.add hb
  rw [add_zero] at hd
  apply ge_of_tendsto hd
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := sum_le_sum (s := range n) fun i _ => profit_increment q μ f i
  rw [sum_range_sub (fun i => μ.mean i (profit q f))] at hs
  have hu : n * μ.infoRate q * log 2 ≤ (∑ i ∈ range n, r i) + B + log ((n:ℝ)+1) :=
    (profit_bound q μ hf n).trans (add_le_add (sub_le_iff_le_add.mp hs) le_rfl)
  rw [inv_mul_eq_div, potentialEnvelope, div_mul_eq_mul_div, div_mul_cancel₀ _ log_two.ne',
    ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [hu]

theorem infoRate_le_F (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    μ.infoRate q ≤ F q μ j := by
  rw [F, a, b, ← sub_div, ← mul_div_assoc, le_div_iff₀ log_two]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨f,hf,hu⟩ := near_predictor (q.survivor μ) (j-1) he
  refine (rate_predictor q μ hf).trans ?_
  unfold h
  linarith only [mul_le_mul_of_nonneg_left hu q.s_pos.le,
    mul_le_of_le_one_left he.le (show q.s ≤ 1 from sub_le_self _ q.pos.le)]

theorem F_nonneg (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) : 0 ≤ F q μ j := by
  refine le_trans ?_ (infoRate_le_F q μ j)
  exact ge_of_tendsto' (μ.converges q) fun n => div_nonneg (I_nonneg ..) (Nat.cast_nonneg n)

/-! ## Sharp cut comparison

Compare the joined experiment to a reference with independent raw
blocks. The second KL term depends on the first trace only through
its length. That length has the same law for every first raw word.
-/

private def Supported (P Q : Law α) := ∀ a, Q.mass a = 0 → P.mass a = 0

private theorem Supported.nn {P Q : Law α} (h : Supported P Q) :
    0 ≤ P.divergence Q := by
  have ht := sum_le_sum (s := univ) fun a _ =>
    gibbs_term_supported _ _ (P.nonneg a) (Q.nonneg a) (h a)
  simpa only [sum_sub_distrib, P.total, Q.total, sub_self, Law.divergence] using ht

private theorem Supported.map [DecidableEq β] {P Q : Law α} (h : Supported P Q)
    (f : α → β) : Supported (P.map f) (Q.map f) := by
  intro b hb
  apply sum_eq_zero
  intro a _
  split
  · next ha =>
    subst b
    exact h a (le_antisymm ((Q.map_mass_ge f a).trans_eq hb) (Q.nonneg a))
  · rfl

private theorem supported_row {P : Law α} {x : α} (hx : P.mass x ≠ 0)
    (K : α → Law β) : Supported (K x) (P.mix K) := by
  intro b hb
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
    (fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg b))).mp hb x (mem_univ x))).resolve_left hx

private theorem mix_chain [DecidableEq β] {P Q : Law α} {K L : α → Law β}
    (hp : Supported P Q) (hk : ∀ a, Supported (K a) (L a)) :
    Supported (P.mix K) (Q.mix L) ∧
    (P.mix K).divergence (Q.mix L) ≤
      P.divergence Q + ∑ a, P.mass a * (K a).divergence (L a) := by
  have hj : Supported (P.joint K) (Q.joint L) := by
    intro z hz
    change Q.mass z.1 * (L z.1).mass z.2 = 0 at hz
    rcases mul_eq_zero.mp hz with h|h
    · simp [Law.joint, hp _ h]
    · simp [Law.joint, hk _ _ h]
  have hd := Law.divergence_map_le _ _ Prod.snd hj
  rw [Law.map_joint_snd, Law.map_joint_snd] at hd
  refine ⟨by simpa only [Law.map_joint_snd] using hj.map Prod.snd, hd.trans_eq ?_⟩
  simp only [Law.divergence, Law.joint, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  conv_rhs =>
    lhs
    rw [← one_mul (P.mass a * _), ← (K a).total, sum_mul]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases ha : P.mass a = 0
  · simp [ha]
  by_cases hb : (K a).mass b = 0
  · simp [hb]
  rw [log_mul ha hb, log_mul (mt (hp a) ha) (mt (hk a b) hb)]
  ring

private theorem dual_mean (P : Law α) (K : α → Law β) :
    ∑ x, P.mass x * (K x).divergence (P.mix K) = mutualInformation P K := by
  rw [dual_identity, show (P.mix K).divergence (P.mix K) = 0 by simp [Law.divergence], add_zero]

private theorem dual_le (P : Law α) (K : α → Law β) (Q : Law β) (r : α → ℝ)
    (h : ∀ x, P.mass x ≠ 0 → Supported (K x) Q ∧ (K x).divergence Q ≤ r x) :
    mutualInformation P K ≤ ∑ x, P.mass x * r x := by
  have hs : Supported (P.mix K) Q := by
    intro y hy
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : P.mass x = 0
    · simp [hx]
    · rw [(h x hx).1 y hy, mul_zero]
  refine (le_add_of_nonneg_right hs.nn).trans (le_trans (dual_identity P K Q).symm.le ?_)
  apply sum_le_sum
  intro x _
  by_cases hx : P.mass x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x hx).2 (P.nonneg _)

private def prepend (j : ℕ) (u : Word) (z : BitWord (j-u.length)) : BitWord j :=
  pad j (u ++ List.ofFn z)

private theorem prepend_pad (j : ℕ) (u v : Word) :
    prepend j u (pad (j-u.length) v) = pad j (u ++ v) := by
  funext t
  by_cases ht : t.val < u.length
  · simp only [prepend, pad, List.getElem?_append_left ht]
  · have h := not_lt.mp ht
    have he : t.val - u.length < j-u.length := by omega
    simp [prepend, pad, List.getElem?_append_right h, he]

private theorem clip_append (q : DeletionRate) (j : ℕ) (x : BitWord n) (y : Word) :
    clip q j (List.ofFn x ++ y) = (row q x).mix
      (fun u => (clip q (j-u.val.length) y).map (prepend j u.val)) := by
  ext z
  rw [clip_mass, E_append, E_fn, Law.mix]
  apply sum_congr rfl
  intro u _
  rw [clip, Law.map_comp]
  simp only [Law.map, Function.comp_apply, prepend_pad, E, mul_ite, mul_one, mul_zero]

def clock (q : DeletionRate) (n : ℕ) (f : ℕ → ℝ) :=
  E q (List.replicate n false) (fun y => f y.length)

theorem clock_row (q : DeletionRate) (x : BitWord n) (f : ℕ → ℝ) :
    ∑ u, (row q x).mass u * f u.val.length = clock q n f := by
  have e (u v : Word) (h : u.length = v.length) (g : ℕ → ℝ) :
      E q u (fun y => g y.length) = E q v (fun y => g y.length) := by
    induction u generalizing v g with
    | nil => cases v <;> simp_all
    | cons c u ih =>
      cases v with
      | nil => simp at h
      | cons b v =>
        have he := Nat.succ.inj h
        rw [E_cons, E_cons, ih v he g]
        simp only [List.length_cons]
        rw [ih v he (fun i => g (i+1))]
  rw [← E_fn q x (fun y => f y.length)]
  exact e _ _ (by simp) _

def markInfo (q : DeletionRate) (μ : StationaryLaw) (j n : ℕ) :=
  mutualInformation (μ.block n) (fun x => clip q j (List.ofFn x))

theorem markInfo_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (markInfo q μ j) atTop (𝓝 (h q μ j - g q μ j)) := by
  refine ((h_limit q μ j).sub (g_limit q μ j)).congr' (Eventually.of_forall fun n => ?_)
  rw [mean_fn]
  rfl

private def ref (q : DeletionRate) (μ : StationaryLaw) (j n m : ℕ) :=
  ((μ.block n).mix (row q)).mix
    (fun u => (markLaw q μ (j-u.val.length) m).map (prepend j u.val))

private def cost (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) (t : BitWord (n+m)) :=
  (row q (front n m t)).divergence ((μ.block n).mix (row q)) +
    clock q n (fun l => (clip q (j-l) (List.ofFn (back n m t))).divergence
      (markLaw q μ (j-l) m))

private theorem cost_bound (q : DeletionRate) (μ : StationaryLaw) (j n m : ℕ)
    (t : BitWord (n+m)) (ht : (μ.block _).mass t ≠ 0) :
    Supported (clip q j (List.ofFn t)) (ref q μ j n m) ∧
    (clip q j (List.ofFn t)).divergence (ref q μ j n m) ≤ cost (n := n) (m := m) q μ j t := by
  let x := front n m t
  let y := back n m t
  have h₁ := (lt_of_le_of_ne ((μ.block _).nonneg _) (Ne.symm ht)).trans_le
    ((μ.block _).map_mass_ge (front n m) t)
  have h₂ := (lt_of_le_of_ne ((μ.block _).nonneg _) (Ne.symm ht)).trans_le
    ((μ.block _).map_mass_ge (back n m) t)
  rw [μ.block_front] at h₁
  rw [μ.block_back] at h₂
  have ht' : List.ofFn t = List.ofFn x ++ List.ofFn y := by
    rw [← List.ofFn_fin_append, show Fin.append x y = t from Fin.append_castAdd_natAdd]
  have hs (l) : Supported (clip q (j-l) (List.ofFn y)) (markLaw q μ (j-l) m) :=
    supported_row h₂.ne' (fun z => clip q (j-l) (List.ofFn z))
  have hh := mix_chain (supported_row h₁.ne' (row q)) (fun u : Output n =>
    (hs u.val.length).map (prepend j u.val))
  rw [ht', clip_append]
  refine ⟨hh.1, hh.2.trans (add_le_add le_rfl ?_)⟩
  rw [← clock_row q x]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (Law.divergence_map_le _ _ _ (hs u.val.length)) ((row q x).nonneg u)

private theorem clock_avg (q : DeletionRate) (n : ℕ) (P : Law α) (f : α → ℕ → ℝ) :
    ∑ x, P.mass x * clock q n (f x) = clock q n (fun l => ∑ x, P.mass x * f x l) := by
  simp only [clock, E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem finite_separation (q : DeletionRate) (μ : StationaryLaw) (j n m : ℕ) :
    markInfo q μ j (n+m) ≤ μ.blockInfo q n * log 2 +
      clock q n (fun l => markInfo q μ (j-l) m) := by
  apply (dual_le (μ.block (n+m)) _ _ _ (cost_bound q μ j n m)).trans_eq
  simp only [cost, mul_add, sum_add_distrib]
  rw [← Law.map_expectation (μ.block (n+m)) (front n m)
    (fun x => (row q x).divergence ((μ.block n).mix (row q))), μ.block_front, dual_mean,
    StationaryLaw.blockInfo, I, deletionInformation, div_mul_cancel₀ _ log_two.ne']
  congr 1
  rw [← Law.map_expectation (μ.block (n+m)) (back n m)
    (fun y => clock q n (fun l => (clip q (j-l) (List.ofFn y)).divergence (markLaw q μ (j-l) m))),
    μ.block_back, clock_avg q n _ (fun y l =>
      (clip q (j-l) (List.ofFn y)).divergence (markLaw q μ (j-l) m))]
  exact congrArg (clock q n) (funext fun l =>
    dual_mean (μ.block m) (fun y => clip q (j-l) (List.ofFn y)))

def B (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) := h q μ j - g q μ j

theorem separation (q : DeletionRate) (μ : StationaryLaw) (j n : ℕ) :
    B q μ j ≤ μ.blockInfo q n * log 2 + clock q n (fun l => B q μ (j-l)) := by
  have h₁ : Tendsto (fun m => markInfo q μ j (n+m)) atTop (𝓝 (B q μ j)) := by
    simpa only [Function.comp_def, Nat.add_comm n, B] using
      (markInfo_limit q μ j).comp (tendsto_add_atTop_nat n)
  have h₂ : Tendsto (fun m => clock q n (fun l => markInfo q μ (j-l) m)) atTop
      (𝓝 (clock q n (fun l => B q μ (j-l)))) := by
    unfold clock E
    exact tendsto_finsetSum _ fun _ _ => (markInfo_limit q μ _).const_mul _
  exact le_of_tendsto_of_tendsto h₁ (h₂.const_add _) (Eventually.of_forall
    (finite_separation q μ j n))

theorem drop_bound (q : DeletionRate) (μ : StationaryLaw) (hl : k ≤ j) :
    B q μ (j-k) ≤ B q μ j - k * ((a q μ j - b q μ j) * log 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (by omega)
    have he : B q μ (j-k) - B q μ (j-k-1) =
        (a q μ (j-k) - b q μ (j-k)) * log 2 := by
      unfold B a b
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j-k), ← sub_div, div_mul_cancel₀ _ log_two.ne']
      ring
    have h' := mul_le_mul_of_nonneg_right
      (sub_le_sub (a_antitone q μ (Nat.sub_le j k)) (b_monotone q μ (Nat.sub_le j k))) log_two.le
    rw [← Nat.sub_sub, Nat.cast_succ]
    linarith only [ht, he, h']

theorem sharp (q : DeletionRate) (μ : StationaryLaw) (hn : n ≤ j) :
    n * F q μ j ≤ μ.blockInfo q n := by
  let x := List.replicate n false
  let r := (a q μ j - b q μ j) * log 2
  have hx : x.length = n := List.length_replicate
  have hh : clock q n (fun l => B q μ (j-l)) ≤
      E q x (fun y => B q μ j - r * y.length) := by
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ ((W q x).nonneg y)
    dsimp only
    rw [mul_comm r]
    exact drop_bound q μ (y.property.trans (hx.le.trans hn))
  rw [E_sub, E_const, E_mul, E_length, hx] at hh
  apply le_of_mul_le_mul_right _ log_two
  unfold r at hh
  unfold F
  linarith only [hh, separation q μ j n]

theorem F_limit (q : DeletionRate) (μ : StationaryLaw) :
    Tendsto (F q μ) atTop (𝓝 (μ.infoRate q)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (μ.converges q)
    (Eventually.of_forall (infoRate_le_F q μ)) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [le_div_iff₀ (Nat.cast_pos.mpr hj), mul_comm]
  exact sharp q μ le_rfl

theorem F_le_A (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) : F q μ j ≤ A q j := by
  apply le_csSup _ (Set.mem_range_self μ)
  refine ⟨q.s, ?_⟩
  rintro _ ⟨ν,rfl⟩
  exact F_le_s q ν j

theorem A_le (q : DeletionRate) {r : ℝ} (hu : ∀ μ : StationaryLaw, F q μ j ≤ r) :
    A q j ≤ r := by
  obtain ⟨μ,_⟩ := exists_optimal q
  apply csSup_le ⟨_,Set.mem_range_self μ⟩
  rintro _ ⟨ν,rfl⟩
  exact hu ν

theorem A_antitone (q : DeletionRate) : Antitone (A q) :=
  fun i _ hij => A_le q fun μ => (F_antitone q μ hij).trans (F_le_A q μ i)

theorem C_le_A (q : DeletionRate) (j : ℕ) : C q ≤ A q j := by
  obtain ⟨μ,hμ⟩ := exists_optimal q
  exact (show μ.infoRate q = C q from hμ).symm.trans_le
    ((infoRate_le_F q μ j).trans (F_le_A q μ j))

theorem sandwich (q : DeletionRate) (hj : 0 < j) :
    C q ≤ A q j ∧ A q j ≤ C q + fee j / j := by
  refine ⟨C_le_A q j, A_le q fun μ => ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.mpr hj)]
  linarith only [sharp q μ (le_refl j), show μ.blockInfo q j ≤ _ from I_cap q (μ.block j)]

theorem A_limit (q : DeletionRate) : Tendsto (A q) atTop (𝓝 (C q)) := by
  have ht := (potentialEnvelope_limit 0 0).const_add (C q)
  simp only [zero_div, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (C_le_A q)) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simpa [potentialEnvelope, fee, add_comm] using (sandwich q hj).2

theorem operational (q : DeletionRate) :
    Antitone (A q) ∧
    (∀ j : ℕ, 0 < j → operationalCapacity q.d q.pos.le q.lt_one.le ≤ A q j ∧
      A q j ≤ operationalCapacity q.d q.pos.le q.lt_one.le + log (1+j) / log 2 / j) ∧
    Tendsto (A q) atTop (𝓝 (operationalCapacity q.d q.pos.le q.lt_one.le)) := by
  rw [operational_eq_infoRate]
  exact ⟨A_antitone q, fun _ hj => sandwich q hj, A_limit q⟩

/-! ## Two-horizon optimization -/

theorem compact (ν : ℕ → StationaryLaw) :
    ∃ (μ : StationaryLaw) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w, Tendsto (fun i => ν (φ i) w) atTop (𝓝 (μ w)) := by
  have box : IsCompact (Set.univ.pi (fun _ : Word => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hb (i) : (ν i).mass ∈ Set.univ.pi (fun _ : Word => Set.Icc (0:ℝ) 1) := by
    intro w _
    exact ⟨(ν i).nonneg _, by simpa [StationaryLaw.empty] using (ν i).append_le_left [] w⟩
  obtain ⟨v,hv,φ,hφ,hl⟩ := box.tendsto_subseq hb
  have ht (w) : Tendsto (fun i => ν (φ i) w) atTop (𝓝 (v w)) := tendsto_pi_nhds.mp hl w
  let P : StationaryLaw := {
    mass := v
    nonneg := fun w => (hv w (Set.mem_univ _)).1
    empty := tendsto_nhds_unique (ht []) (by
      simp only [StationaryLaw.empty]; exact tendsto_const_nhds)
    left := fun w => tendsto_nhds_unique ((ht _).add (ht _)) (by
      simp only [StationaryLaw.left]; exact ht w)
    right := fun w => tendsto_nhds_unique ((ht _).add (ht _)) (by
      simp only [StationaryLaw.right]; exact ht w) }
  exact ⟨P,φ,hφ,ht⟩

private theorem max_exists (q : DeletionRate) (f : StationaryLaw → ℝ)
    (hu : ∀ μ, f μ ≤ q.s) (hf : ∀ {ν : ℕ → StationaryLaw} {μ : StationaryLaw},
      (∀ w, Tendsto (fun i => ν i w) atTop (𝓝 (μ w))) →
        Tendsto (fun i => f (ν i)) atTop (𝓝 (f μ))) :
    ∃ μ, ∀ ν, f ν ≤ f μ := by
  let s := sSup (Set.range f)
  obtain ⟨ω,_⟩ := exists_optimal q
  have hmax (μ) : f μ ≤ s := by
    refine le_csSup ⟨q.s, ?_⟩ (Set.mem_range_self μ)
    rintro _ ⟨ν,rfl⟩
    exact hu ν
  have h (i : ℕ) : ∃ ν, s - 1/(i+1:ℝ) < f ν := by
    obtain ⟨_,⟨ν,rfl⟩,hn⟩ := exists_lt_of_lt_csSup
      (show (Set.range f).Nonempty from ⟨_,Set.mem_range_self ω⟩)
      (sub_lt_self s (by positivity : 0 < 1/(i+1:ℝ)))
    exact ⟨ν,hn⟩
  choose ν hn using h
  obtain ⟨μ,φ,hφ,hl⟩ := compact ν
  have ht : Tendsto (fun i : ℕ => s - 1/(i+1:ℝ)) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) (hf (ν := ν ∘ φ) hl)
    fun i => (hn (φ i)).le
  exact ⟨μ,fun P => (hmax P).trans hs⟩

theorem A_attained (q : DeletionRate) (j : ℕ) : ∃ μ, F q μ j = A q j := by
  obtain ⟨μ,hu⟩ := max_exists q (fun ν => F q ν j) (fun ν => F_le_s q ν j)
    (fun hl => F_cont q j hl)
  exact ⟨μ,le_antisymm (F_le_A ..) (A_le q hu)⟩

def blend (μ ν : StationaryLaw) (u : ℝ) (hu : 0 < u) (hu' : u < 1) : StationaryLaw where
  mass w := u * μ w + (1-u) * ν w
  nonneg w := add_nonneg (mul_nonneg hu.le (μ.nonneg _))
    (mul_nonneg (sub_nonneg.mpr hu'.le) (ν.nonneg _))
  empty := by rw [μ.empty, ν.empty]; ring
  left w := by rw [add_add_add_comm, ← mul_add, ← mul_add, μ.left, ν.left]
  right w := by rw [add_add_add_comm, ← mul_add, ← mul_add, μ.right, ν.right]

private theorem blend_mean (μ ν : StationaryLaw) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (n : ℕ) (f : Word → ℝ) :
    (blend μ ν u hu hu').mean n f = u * μ.mean n f + (1-u) * ν.mean n f := by
  simp only [StationaryLaw.mean_apply, blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

private theorem blend_mark (q : DeletionRate) (μ ν : StationaryLaw)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (j : ℕ) :
    (q.survivor (blend μ ν u hu hu')).block j =
      ((q.survivor μ).block j).blend ((q.survivor ν).block j) u hu.le hu'.le := by
  ext z
  apply tendsto_nhds_unique (mark_limit q (blend μ ν u hu hu') z)
  have ht := ((mark_limit q μ z).const_mul u).add ((mark_limit q ν z).const_mul (1-u))
  exact ht.congr' (Eventually.of_forall fun n => by simp only [mark_mass, blend_mean])

private theorem blend_g (q : DeletionRate) (μ ν : StationaryLaw)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (j : ℕ) :
    g q (blend μ ν u hu hu') j = u*g q μ j + (1-u)*g q ν j := by
  apply tendsto_nhds_unique (g_limit ..)
  have ht := ((g_limit q μ j).const_mul u).add ((g_limit q ν j).const_mul (1-u))
  exact ht.congr' (Eventually.of_forall fun n => (blend_mean μ ν hu hu' n _).symm)

theorem F_concave (q : DeletionRate) (μ ν : StationaryLaw) (j : ℕ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    u * F q μ j + (1-u) * F q ν j ≤ F q (blend μ ν u hu hu') j := by
  have ht := Law.entropy_gap_map_le ((q.survivor μ).block (j-1+1))
    ((q.survivor ν).block (j-1+1)) (front (j-1) 1) u hu hu'
  rw [StationaryLaw.block_front, StationaryLaw.block_front, ← blend_mark q μ ν hu hu',
    ← blend_mark q μ ν hu hu'] at ht
  simp only [F, a, b, h, blend_g, ← sub_div, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right log_two]
  linarith only [mul_le_mul_of_nonneg_left ht q.s_pos.le]

/-- Both the output prediction drop and the noise drop enter this scalar. -/
def drop (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) :=
  (F q μ m - F q μ (2*m)) / q.s

theorem drop_eq (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) :
    q.s * drop q μ m = F q μ m - F q μ (2*m) := mul_div_cancel₀ _ q.s_pos.ne'

theorem drop_mem (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) :
    drop q μ m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (F_antitone q μ (by omega))) q.s_pos.le,
    (div_le_one q.s_pos).mpr ((sub_le_self _ (F_nonneg ..)).trans (F_le_s ..))⟩

def penalty (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) :=
  F q μ m - q.s * (drop q μ m)^2 / 2

def Penalized (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) : Prop :=
  ∀ ν, penalty q ν m ≤ penalty q μ m

theorem exists_penalized (q : DeletionRate) (m : ℕ) : ∃ μ, Penalized q μ m := by
  refine max_exists q (fun μ => penalty q μ m) (fun μ => ?_) ?_
  · exact (sub_le_self _ (div_nonneg (mul_nonneg q.s_pos.le (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2))).trans (F_le_s ..)
  · intro ν μ hl
    have ht := ((F_cont q m hl).sub (F_cont q (2*m) hl)).div_const q.s
    exact (F_cont q m hl).sub (((ht.pow 2).const_mul q.s).div_const _)

private def plane (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) (r : ℝ) :=
  (1-r) * F q μ m + r * F q μ (2*m) + q.s * r^2/2

private theorem plane_eq (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) (r : ℝ) :
    plane q μ m r = penalty q μ m + q.s * (r - drop q μ m)^2/2 := by
  unfold plane penalty
  linear_combination r * drop_eq q μ m

private theorem plane_mix (q : DeletionRate) (μ ν : StationaryLaw) (m : ℕ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    u * plane q μ m r + (1-u) * plane q ν m r ≤ plane q (blend μ ν u hu hu') m r := by
  unfold plane
  linarith only [mul_le_mul_of_nonneg_left (F_concave q μ ν m hu hu') (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (F_concave q μ ν (2*m) hu hu') hr.1]

/-- The supporting line is obtained by mixing in actual stationary inputs,
not by treating the two window scores as independently attainable. -/
theorem Penalized.deficit (ho : Penalized q μ m) (ν : StationaryLaw) :
    penalty q ν m + q.s * (drop q μ m - drop q ν m)^2/2 ≤ penalty q μ m := by
  let r := drop q μ m
  let t := drop q ν m
  let D := q.s * (r-t)^2/2
  have h (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      penalty q ν m + D ≤ penalty q μ m + u*D := by
    let ω := blend ν μ u hu hu'
    let z := drop q ω m
    have hp := plane_mix q ν μ m hu hu' (drop_mem q ω m)
    rw [plane_eq, plane_eq, plane_eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, add_zero] at hp
    have hs := mul_nonneg q.s_pos.le (sq_nonneg (z - (u*t + (1-u)*r)))
    apply le_of_mul_le_mul_left _ hu
    unfold D t r
    unfold z t r at hs
    linarith only [hp.trans (ho ω), hs]
  have hz : Tendsto (fun u : ℝ => penalty q μ m + u*D) (𝓝[>] 0) (𝓝 (penalty q μ m)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hid : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (hid.mul_const D).const_add (penalty q μ m)
  apply ge_of_tendsto hz
  filter_upwards [show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with u hu hu'
  exact h u hu hu'

theorem Penalized.unique (ho : Penalized q μ m) {ν : StationaryLaw}
    (hp : Penalized q ν m) : drop q μ m = drop q ν m := by
  by_contra he
  have ht := mul_pos q.s_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  linarith only [ht, ho.deficit ν, hp μ]

def thetaPlus (q : DeletionRate) (m : ℕ) :=
  drop q (exists_penalized q m).choose m

theorem Penalized.theta_eq (ho : Penalized q μ m) : thetaPlus q m = drop q μ m :=
  (exists_penalized q m).choose_spec.unique ho

theorem theta_mem (q : DeletionRate) (m : ℕ) : thetaPlus q m ∈ Set.Icc (0:ℝ) 1 :=
  drop_mem ..

theorem Penalized.support (ho : Penalized q μ m) (ν : StationaryLaw) :
    F q ν m - q.s * drop q μ m * drop q ν m ≤
      F q μ m - q.s * (drop q μ m)^2 := by
  have h := ho.deficit ν
  unfold penalty at h
  linarith only [h]

theorem theta_bounds (q : DeletionRate) (m : ℕ) :
    q.s * (thetaPlus q m)^2 ≤ A q m - A q (2*m) ∧
      A q m - A q (2*m) ≤ q.s * (2*thetaPlus q m - (thetaPlus q m)^2) := by
  obtain ⟨μ,ho⟩ := exists_penalized q m
  rw [ho.theta_eq]
  let r := drop q μ m
  have h₁ : A q (2*m) ≤ F q μ m - q.s * r^2 := by
    apply A_le
    intro ν
    refine le_trans ?_ (ho.support ν)
    have he := mul_le_mul_of_nonneg_right (drop_mem q μ m).2
      (mul_nonneg q.s_pos.le (drop_mem q ν m).1)
    linarith only [drop_eq q ν m, he]
  have h₂ : A q m ≤ F q μ m - q.s*r^2 + q.s*r := by
    apply A_le
    intro ν
    have he := mul_le_mul_of_nonneg_left (drop_mem q ν m).2
      (mul_nonneg q.s_pos.le (drop_mem q μ m).1)
    unfold r
    linarith only [ho.support ν, he]
  unfold r at h₁ h₂
  constructor
  · linarith only [h₁, F_le_A q μ m]
  · linarith only [h₂, F_le_A q μ (2*m), drop_eq q μ m]

theorem theta_limit (q : DeletionRate) : Tendsto (thetaPlus q) atTop (𝓝 0) := by
  have ht := ((A_limit q).sub_const (C q)).div_const q.s
  rw [sub_self, zero_div] at ht
  have hh := ht.sqrt
  rw [sqrt_zero] at hh
  refine tendsto_const_nhds.squeeze hh (fun m => (theta_mem q m).1) (fun m => ?_)
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ q.s_pos, mul_comm]
  exact (theta_bounds q m).1.trans (sub_le_sub_left (C_le_A ..) _)

/-! ## Rate criteria

The estimates below are implications. In particular they do not
assume or conclude a recurrence from the qualitative limit alone.
-/

def decay (c : ℝ) (n : ℕ) := exp (-(c*n))

def Exponential (v : ℕ → ℝ) : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ n in atTop, v n ≤ K * decay c n

section Rates

variable {c K H ρ : ℝ}

theorem decay_pos (c : ℝ) (n : ℕ) : 0 < decay c n := exp_pos _

theorem decay_antitone (hc : 0 < c) : Antitone (decay c) :=
  fun _ _ h => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) hc.le))

theorem decay_rate {b : ℝ} (h : b ≤ c) (n : ℕ) : decay c n ≤ decay b n :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem decay_limit (hc : 0 < c) : Tendsto (decay c) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop)

theorem decay_add (c : ℝ) (n k : ℕ) : decay c (n+k) = decay c n * decay c k := by
  rw [decay, Nat.cast_add, mul_add, neg_add, exp_add]
  rfl

theorem decay_double (c : ℝ) (n : ℕ) : decay c (2*n) = (decay c n)^2 := by
  rw [two_mul, decay_add, sq]

theorem decay_half (c : ℝ) (n : ℕ) : decay c n = (decay (c/2) n)^2 := by
  rw [← decay_double, decay, decay, Nat.cast_mul, Nat.cast_ofNat]
  congr 2; ring

private theorem dyadic_ge (m i : ℕ) : m ≤ 2^i*m :=
  Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

/-- Only a single dyadic ray of upper estimates for the scalar is needed. -/
theorem dyadic_tail (q : DeletionRate) (hm : 0 < m) (hc : 0 < c) (hK : 0 ≤ K)
    (hs : decay c m ≤ 1/2)
    (hd : ∀ i : ℕ, thetaPlus q (2^i*m) ≤ K * decay c (2^i*m)) :
    A q m - C q ≤ 4*q.s*K * decay c m := by
  let T := 4*q.s*K
  have ht : 0 ≤ T := by unfold T; have := q.s_pos; positivity
  have step (i : ℕ) : A q (2^i*m) - T * decay c (2^i*m) ≤
      A q (2^(i+1)*m) - T * decay c (2^(i+1)*m) := by
    rw [pow_succ', Nat.mul_assoc, decay_double]
    let n := 2^i*m
    have e : decay c n ≤ 1/2 := (decay_antitone hc (dyadic_ge m i)).trans hs
    have he := mul_le_mul_of_nonneg_left e (mul_nonneg ht (decay_pos c n).le)
    have h := (theta_bounds q n).2
    change A q n - T * decay c n ≤ A q (2*n) - T * decay c n ^ 2
    have hi : thetaPlus q n ≤ K * decay c n := hd i
    unfold T at he ⊢
    linarith only [he, h, mul_le_mul_of_nonneg_left hi q.s_pos.le,
      mul_nonneg q.s_pos.le (sq_nonneg (thetaPlus q n))]
  have hlim : Tendsto (fun i : ℕ => 2^i*m) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
  have h : A q m - T * decay c m ≤ C q := by
    apply ge_of_tendsto' ((A_limit q).comp hlim)
    intro i
    have he := monotone_nat_of_le_succ (f := fun i => A q (2^i*m) - T*decay c (2^i*m))
      step (Nat.zero_le i)
    simp only [pow_zero, one_mul] at he
    exact he.trans (sub_le_self _ (mul_nonneg ht (decay_pos ..).le))
  exact sub_le_comm.mp h

theorem exponential_iff (q : DeletionRate) :
    Exponential (fun m => A q m - C q) ↔ Exponential (thetaPlus q) := by
  constructor
  · rintro ⟨K,c,hK,hc,h⟩
    refine ⟨√(K/q.s),c/2, sqrt_pos.2 (div_pos hK q.s_pos), half_pos hc, ?_⟩
    filter_upwards [h] with m hm
    have he : (thetaPlus q m)^2 ≤ K/q.s * (decay (c/2) m)^2 := by
      rw [← decay_half, div_mul_eq_mul_div, le_div_iff₀ q.s_pos, mul_comm]
      exact (theta_bounds q m).1.trans ((sub_le_sub_left (C_le_A ..) _).trans hm)
    simpa only [sqrt_sq (theta_mem q m).1, sqrt_mul (div_pos hK q.s_pos).le,
      sqrt_sq (decay_pos ..).le] using sqrt_le_sqrt he
  · rintro ⟨K,c,hK,hc,h⟩
    refine ⟨4*q.s*K,c, mul_pos (mul_pos (by norm_num) q.s_pos) hK, hc, ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N,
      (decay_limit hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with m hm hn he
    exact dyadic_tail q hm hc hK.le he.le fun i => hN _ (hn.trans (dyadic_ge m i))

theorem fixed_stride_bound {v : ℕ → ℝ} {b D : ℝ} {N : ℕ} (hk : 0 < k)
    (hv : ∀ i, v i ≤ 1) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hb : 0 < b) (hbc : b ≤ c)
    (hD : exp (b*(N+k:ℕ)) ≤ D) (hstep : ρ*D + K ≤ D * decay b k)
    (hr : ∀ i, N ≤ i → v (i+k) ≤ ρ*v i + K * decay c i) :
    ∀ n, v n ≤ D * decay b n := by
  have hD' := (exp_pos _).trans_le hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N+k
    · have he := mul_le_mul hD (decay_antitone hb hn.le) (decay_pos b _).le hD'.le
      refine (hv n).trans (le_trans ?_ he)
      rw [decay, ← exp_add, add_neg_cancel, exp_zero]
    · have he := ih (n-k) (by omega)
      rw [show n = n-k+k by omega, decay_add]
      calc
        _ ≤ _ := hr (n-k) (by omega)
        _ ≤ ρ*(D * decay b (n-k)) + K * decay b (n-k) :=
          add_le_add (mul_le_mul_of_nonneg_left he hρ)
            (mul_le_mul_of_nonneg_left (decay_rate hbc _) hK)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hstep (decay_pos b (n-k)).le]

theorem of_fixed_stride (q : DeletionRate) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hr : ∀ᶠ i in atTop, thetaPlus q (i+k) ≤ ρ*thetaPlus q i + K * decay c i) :
    Exponential (fun m => A q m - C q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hr
  let δ := (1-ρ)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hρ')
  have hp := add_pos_of_nonneg_of_pos hρ hδ
  have hl : ρ+δ < 1 := by unfold δ; linarith
  have hk' := Nat.cast_pos (α := ℝ) |>.mpr hk
  let b := min c (-log (ρ+δ) / k)
  have hb : 0 < b := lt_min hc (div_pos (neg_pos.mpr (log_neg hp hl)) hk')
  let D := max (exp (b*(N+k:ℕ))) (K/δ)
  have hD : 0 < D := (exp_pos _).trans_le (le_max_left ..)
  have he : ρ+δ ≤ decay b k := by
    have hj := (le_div_iff₀ hk').mp (show b ≤ -log (ρ+δ)/k from min_le_right ..)
    exact (exp_log hp).symm.trans_le (exp_le_exp.mpr (by linarith))
  have hstep : ρ*D + K ≤ D * decay b k := by
    linarith only [mul_le_mul_of_nonneg_left he hD.le,
      (div_le_iff₀ hδ).mp (show K/δ ≤ D from le_max_right ..)]
  exact (exponential_iff q).mpr ⟨D,b,hD,hb,Eventually.of_forall
    (fixed_stride_bound hk (fun i => (theta_mem q i).2) hρ hK hb (min_le_left ..)
      (le_max_left ..) hstep hN)⟩

theorem quadratic_doubling_induction {v : ℕ → ℝ} {b : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hc : 0 < c) (hH : 1 ≤ H) (hK : 0 ≤ K) (hb : b ≤ c/4)
    (hstart : 2*H*v m ≤ decay b m) (herr : 2*H*K*decay (c/2) m ≤ 1/2)
    (hr : ∀ i, m ≤ i → v (2*i) ≤ H*(v i)^2 + K*decay c i) :
    ∀ i : ℕ, 2*H*v (2^i*m) ≤ decay b (2^i*m) := by
  intro i
  induction i with
  | zero => simpa using hstart
  | succ i ih =>
    rw [pow_succ', Nat.mul_assoc, decay_double]
    let n := 2^i*m
    have hn : m ≤ n := dyadic_ge ..
    have hpos : 0 < 2*H := by linarith
    have he : 2*H*K*decay (c/2) n ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (decay_antitone (half_pos hc) hn)
        (mul_nonneg hpos.le hK)).trans herr
    have he' : decay (c/2) n ≤ (decay b n)^2 := by
      rw [decay, decay, sq, ← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right (show b*2 ≤ c/2 by linarith)
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have he'' := mul_le_mul_of_nonneg_right he (decay_pos (c/2) n).le
    have hs := pow_le_pow_left₀ (mul_nonneg hpos.le (hv n)) ih 2
    have hf := mul_le_mul_of_nonneg_left (hr n hn) hpos.le
    rw [decay_half c n] at hf
    change 2*H*v (2*n) ≤ decay b n ^ 2
    linarith only [hf, hs, he', he'']

private theorem dyadic_cover (hm : 0 < m) (hn : m ≤ n) :
    ∃ i : ℕ, 2^i*m ≤ n ∧ n < 2*(2^i*m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2*m
    · exact ⟨0,by simpa using hn,by simpa using h⟩
    · obtain ⟨i,h₁,h₂⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨i+1,?_⟩
      rw [pow_succ', mul_assoc]
      omega

/-- Monotonicity is used only for `A`, never for the penalized scalar. -/
theorem quadratic_tail (q : DeletionRate) (hm : 0 < m)
    (hc : 0 < c) (hH : 1 ≤ H) (hK : 0 ≤ K) (hscale : log 2 ≤ c/4*m)
    (hstart : 2*H*thetaPlus q m ≤ 1/2) (herr : 2*H*K*decay (c/2) m ≤ 1/2)
    (hr : ∀ i, m ≤ i → thetaPlus q (2*i) ≤ H*(thetaPlus q i)^2 + K*decay c i)
    (hn : m ≤ n) :
    A q n - C q ≤ 4*q.s * decay (log 2/m/2) n := by
  let b := log 2/m
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hb : 0 < b := div_pos log_two hm'
  have he : decay b m = 1/2 := by
    unfold decay b
    rw [div_mul_cancel₀ _ hm'.ne', exp_neg, exp_log (by norm_num : (0:ℝ)<2), one_div]
  have hθ (i) : thetaPlus q (2^i*m) ≤ 1 * decay b (2^i*m) := by
    rw [one_mul]
    refine le_trans (le_mul_of_one_le_left (theta_mem q _).1 (show 1 ≤ 2*H by linarith)) ?_
    exact quadratic_doubling_induction (fun j => (theta_mem q j).1) hc hH hK
      ((div_le_iff₀ hm').mpr hscale) (hstart.trans_eq he.symm) herr hr i
  obtain ⟨i,hi,hi'⟩ := dyadic_cover hm hn
  have ht (k : ℕ) : thetaPlus q (2^k*(2^i*m)) ≤ 1 * decay b (2^k*(2^i*m)) := by
    rw [← mul_assoc, ← pow_add]; exact hθ _
  have hd := dyadic_tail q (hm.trans_le (dyadic_ge m i)) hb zero_le_one
    ((decay_antitone hb (dyadic_ge m i)).trans_eq he) ht
  rw [mul_one] at hd
  refine (sub_le_sub (A_antitone q hi) le_rfl).trans (hd.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) q.s_pos.le)
  change decay b (2^i*m) ≤ decay (b/2) n
  rw [decay, decay, exp_le_exp]
  have hcast : (n:ℝ) ≤ 2*((2^i*m:ℕ):ℝ) := by exact_mod_cast hi'.le
  linarith only [mul_le_mul_of_nonneg_left hcast hb.le]

theorem of_quadratic_doubling (q : DeletionRate) (hc : 0 < c) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hr : ∀ᶠ i in atTop, thetaPlus q (2*i) ≤ H*(thetaPlus q i)^2 + K*decay c i) :
    Exponential (fun m => A q m - C q) := by
  have ht := (theta_limit q).const_mul (2*H)
  have he := (decay_limit (half_pos hc)).const_mul (2*H*K)
  rw [mul_zero] at ht he
  have hl := (tendsto_const_mul_atTop_of_pos (by positivity : 0 < c/4)).mpr
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : ∀ᶠ m : ℕ in atTop, 0 < m ∧ log 2 ≤ c/4*m ∧ 2*H*thetaPlus q m ≤ 1/2 ∧
      2*H*K*decay (c/2) m ≤ 1/2 ∧ ∀ i, m ≤ i → thetaPlus q (2*i) ≤
        H*(thetaPlus q i)^2 + K*decay c i := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hr
    have hhalf : (0:ℝ) < 1/2 := by norm_num
    filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (log 2)),
      ht.eventually (gt_mem_nhds hhalf), he.eventually (gt_mem_nhds hhalf),
      eventually_ge_atTop N] with m hm hs hv hw hn
    exact ⟨hm,hs,hv.le,hw.le,fun i hi => hN _ (hn.trans hi)⟩
  obtain ⟨m,hm,hs,hv,hw,hn⟩ := h.exists
  exact ⟨4*q.s,log 2/m/2,mul_pos (by norm_num) q.s_pos,
    half_pos (div_pos log_two (Nat.cast_pos.mpr hm)),
    eventually_atTop.2 ⟨m,fun _ hj => quadratic_tail q hm hc hH hK hs hv hw hn hj⟩⟩

def adjacent (q : DeletionRate) (m : ℕ) := A q m - A q (m+1)

theorem adjacent_bounds (q : DeletionRate) {μ : StationaryLaw}
    (hμ : F q μ (m+1) = A q (m+1)) :
    q.s * (b q μ (m+1) - b q μ m) ≤ adjacent q m ∧ adjacent q m ≤ A q m - C q := by
  unfold adjacent
  refine ⟨?_, sub_le_sub_left (C_le_A q _) _⟩
  rw [← hμ]
  have hi := F_le_A q μ m
  unfold F at hi ⊢
  linarith only [hi, mul_le_mul_of_nonneg_left (a_antitone q μ (Nat.le_succ m)) q.s_pos.le]

theorem adjacent_tail (q : DeletionRate) (hc : 0 < c) (hK : 0 ≤ K)
    (hd : ∀ i, m ≤ i → adjacent q i ≤ K * decay c i) :
    A q m - C q ≤ K / (1 - decay c 1) * decay c m := by
  have hp : 0 < 1 - decay c 1 := by
    rw [sub_pos, decay, exp_lt_one_iff]
    simpa using hc
  let T := K / (1 - decay c 1)
  have ht : T * (1 - decay c 1) = K := div_mul_cancel₀ _ hp.ne'
  have hi (i : ℕ) : A q m - T * decay c m ≤ A q (m+i) - T * decay c (m+i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine ih.trans ?_
      have hh := hd (m+i) (Nat.le_add_right ..)
      rw [← Nat.add_assoc, decay_add c (m+i)]
      unfold adjacent at hh
      linarith only [hh, congrArg (· * decay c (m+i)) ht]
  apply sub_le_comm.mp
  apply ge_of_tendsto' ((A_limit q).comp (tendsto_atTop_mono
    (fun i => Nat.le_add_left i m) tendsto_id))
  exact fun i => (hi i).trans (sub_le_self _
    (mul_nonneg (div_nonneg hK hp.le) (decay_pos ..).le))

theorem adjacent_iff (q : DeletionRate) :
    Exponential (fun m => A q m - C q) ↔ Exponential (adjacent q) := by
  constructor
  · rintro ⟨K,c,hK,hc,h⟩
    exact ⟨K,c,hK,hc,h.mono fun _ hi => (sub_le_sub_left (C_le_A ..) _).trans hi⟩
  · rintro ⟨K,c,hK,hc,h⟩
    have hp : 0 < 1 - decay c 1 := by
      rw [sub_pos, decay, exp_lt_one_iff]
      simpa using hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    exact ⟨_,c,div_pos hK hp,hc,eventually_atTop.mpr ⟨N,fun _ hn =>
      adjacent_tail q hc hK.le (fun _ hi => hN _ (hn.trans hi))⟩⟩

/-! ## Conditional evaluation of a two-sided bracket -/

def precisionWindow (K c ε : ℝ) : ℕ := ⌈log (2*K/ε) / c⌉₊

theorem window_error {ε : ℝ} (hK : 0 < K) (hc : 0 < c) (he : 0 < ε)
    (hn : precisionWindow K c ε ≤ n) : K * decay c n ≤ ε/2 := by
  have hp : 0 < 2*K/ε := by positivity
  have ht : log (2*K/ε) / c ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hx : 2*K/ε ≤ exp (c*n) := by
    rw [← log_le_iff_le_exp hp, mul_comm c]
    exact (div_le_iff₀ hc).mp ht
  rw [decay, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [(div_le_iff₀ he).mp hx]

theorem window_states {ε : ℝ} (hc : 0 < c) (he : 0 < ε) (hle : ε ≤ 2*K) :
    (2 : ℝ) ^ precisionWindow K c ε ≤ 2 * (2*K/ε) ^ (log 2 / c) := by
  have hp : 1 ≤ 2*K/ε := (one_le_div he).mpr hle
  have h := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hp) hc.le)
  have ht : exp (log 2 * precisionWindow K c ε) = 2 ^ precisionWindow K c ε := by
    rw [mul_comm, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← ht, Real.rpow_def_of_pos (zero_lt_one.trans_le hp)]
  calc
    _ ≤ exp (log 2 * (log (2*K/ε) / c + 1)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le log_two.le)
    _ = _ := by
      rw [show log 2 * (log (2*K/ε) / c + 1) =
        log 2 + log (2*K/ε) * (log 2 / c) by ring, exp_add,
        exp_log (by norm_num : (0:ℝ)<2)]

/-- The estimates are assumptions, not oracles obtained from convergence.
Padding the evaluated endpoints encloses capacity; their midpoint is `ε`-accurate. -/
theorem fptas_bracket (q : DeletionRate) {ε lo hi : ℝ} (hK : 0 < K)
    (hc : 0 < c) (he : 0 < ε) (L U : ℕ → ℝ)
    (hb : ∀ i, L i ≤ operationalCapacity q.d q.pos.le q.lt_one.le ∧
      operationalCapacity q.d q.pos.le q.lt_one.le ≤ U i ∧ U i - L i ≤ K * decay c i)
    (hn : precisionWindow K c ε ≤ n)
    (hl : |lo - L n| ≤ ε/4) (hu : |hi - U n| ≤ ε/4) :
    lo - ε/4 ≤ operationalCapacity q.d q.pos.le q.lt_one.le ∧
    operationalCapacity q.d q.pos.le q.lt_one.le ≤ hi + ε/4 ∧
    |(lo+hi)/2 - operationalCapacity q.d q.pos.le q.lt_one.le| ≤ ε := by
  obtain ⟨h₁,h₂,h₃⟩ := hb n
  have h := h₃.trans (window_error hK hc he hn)
  rw [abs_le] at hl hu
  rw [abs_le]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end Rates

/-! ## Restart with the raw past known, not the entire text

The left coordinate is in reverse raw order. The right coordinate always
starts at the first retained site strictly to the right of the raw cut.
-/

namespace Restart

variable {γ δ : Type} [Fintype γ] [Fintype δ]

private theorem pair_mi [DecidableEq α] [DecidableEq β] (P : Law (α × β)) :
    Supported P (pair (P.map Prod.fst) (P.map Prod.snd)) ∧
    P.divergence (pair (P.map Prod.fst) (P.map Prod.snd)) =
      (P.map Prod.fst).entropy + (P.map Prod.snd).entropy - P.entropy := by
  let U := P.map Prod.fst
  let V := P.map Prod.snd
  have hs : Supported P (pair U V) := by
    intro z hz
    apply le_antisymm _ (P.nonneg z)
    rcases mul_eq_zero.mp hz with h|h
    · exact (P.map_mass_ge Prod.fst z).trans_eq h
    · exact (P.map_mass_ge Prod.snd z).trans_eq h
  refine ⟨hs,?_⟩
  have he (z) : P.mass z * log ((pair U V).mass z) =
      P.mass z * log (U.mass z.1) + P.mass z * log (V.mass z.2) := by
    by_cases hz : P.mass z = 0
    · simp [hz]
    have h : U.mass z.1 * V.mass z.2 ≠ 0 := mt (hs z) hz
    change P.mass z * log (U.mass z.1 * V.mass z.2) = _
    rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), mul_add]
  rw [Law.divergence_eq, Law.crossEntropy]
  change -(∑ z, P.mass z * log ((pair U V).mass z)) - _ = _
  simp_rw [he, sum_add_distrib]
  rw [← Law.map_expectation P Prod.fst (fun z => log (U.mass z)),
    ← Law.map_expectation P Prod.snd (fun z => log (V.mass z))]
  unfold U V Law.entropy
  ring

theorem conditional_mono [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Law (α × β)) (f : β → γ) :
    P.entropy - (P.map Prod.snd).entropy ≤
      (P.map (fun z => (z.1,f z.2))).entropy - ((P.map Prod.snd).map f).entropy := by
  let g := fun z : α × β => (z.1,f z.2)
  have he (U : Law α) (V : Law β) : (pair U V).map g = pair U (V.map f) := by
    ext z
    rcases z with ⟨a,b⟩
    simp only [g, pair, Law.map, Law.joint, Fintype.sum_prod_type]
    rw [sum_comm]
    simp [mul_sum, mul_ite, ite_and]
  have hd := Law.divergence_map_le _ _ g (pair_mi P).1
  rw [(pair_mi P).2, he] at hd
  have ha : (P.map g).map Prod.fst = P.map Prod.fst := Law.map_comp P g Prod.fst
  have hb : (P.map g).map Prod.snd = (P.map Prod.snd).map f := by rw [Law.map_comp, Law.map_comp]; rfl
  rw [← ha, ← hb, (pair_mi _).2, ha, hb] at hd
  unfold g at hd
  linarith only [hd]

private def checkPrefix (u : Word) (f : Word → ℝ) (x : Word) :=
  if x.take u.length = u then f (x.drop u.length) else 0

private theorem check_stable (u : Word) {f : Word → ℝ} (hf : Stable f) :
    Stable (checkPrefix u f) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf ε he
  refine ⟨u.length+N,fun x y hx => ?_⟩
  have h : u.length ≤ x.length := by omega
  rw [checkPrefix, checkPrefix, List.take_append_of_le_length h, List.drop_append_of_le_length h]
  split
  · exact hN _ _ (by rw [List.length_drop]; omega)
  · simp [he.le]

def cylinder (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord j) :=
  avgLim μ (checkPrefix u (fun x => (clip q j x).mass z))

def partialMass (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord j) (l : ℕ) :=
  ∑ x ∈ words l, μ (u++x) * (clip q j x).mass z

theorem partial_limit (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord j) :
    Tendsto (partialMass q μ u z) atTop (𝓝 (cylinder q μ u z)) := by
  have ht := ((check_stable u (mass_stable q z)).tendsto μ).comp (tendsto_add_atTop_nat u.length)
  refine ht.congr' (Eventually.of_forall fun l => ?_)
  rw [Function.comp_apply, Nat.add_comm, StationaryLaw.mean_apply, sum_words_add,
    sum_eq_single_of_mem u (mem_words.mpr rfl)]
  · simp [partialMass, checkPrefix]
  · intro v hv hne
    have h (x : Word) : (v++x).take u.length = v := by rw [← mem_words.mp hv, List.take_left]
    simp [checkPrefix, h, hne]

theorem cylinder_sum (q : DeletionRate) (μ : StationaryLaw) (u : Word) (j : ℕ) :
    ∑ z : BitWord j, cylinder q μ u z = μ u := by
  refine tendsto_nhds_unique (tendsto_finsetSum univ (fun z _ => partial_limit q μ u z)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards with l
  unfold partialMass
  rw [sum_comm]
  simp [← mul_sum, Law.total, μ.sum_suffix]

theorem cylinder_left (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord j) :
    cylinder q μ (false::u) z + cylinder q μ (true::u) z = cylinder q μ u z := by
  refine tendsto_nhds_unique ((partial_limit q μ _ z).add (partial_limit q μ _ z)) ?_
  apply (partial_limit q μ u z).congr'
  filter_upwards with l
  simp only [partialMass, List.cons_append, ← sum_add_distrib, ← add_mul, μ.left]

theorem cylinder_short (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord j) :
    ∑ w : BitWord (j+1), (if front j 1 w = z then cylinder q μ u w else 0) =
      cylinder q μ u z := by
  have h (w : BitWord (j+1)) : Tendsto
      (fun l => if front j 1 w = z then partialMass q μ u w l else 0) atTop
      (𝓝 (if front j 1 w = z then cylinder q μ u w else 0)) := by
    by_cases hw : front j 1 w = z
    · simpa [hw] using partial_limit q μ u w
    · simp [hw]
  refine tendsto_nhds_unique (tendsto_finsetSum univ fun w _ => h w) ?_
  apply (partial_limit q μ u z).congr'
  filter_upwards with l
  simp only [partialMass, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← clip_front q j x]
  simp only [Law.map, mul_sum, mul_ite, mul_zero]

private theorem reversed (μ : StationaryLaw) (n : ℕ) :
    ∑ x : BitWord n, μ (List.ofFn x).reverse = 1 := by
  induction n with
  | zero => simp [μ.empty]
  | succ n ih =>
    rw [sum_cons]
    simp only [List.ofFn_cons, List.reverse_cons, μ.right, ih]

def joint (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    Law (BitWord n × BitWord j) where
  mass p := cylinder q μ (List.ofFn p.1).reverse p.2
  nonneg p := ge_of_tendsto' (partial_limit q μ _ _) fun _ =>
    sum_nonneg fun _ _ => mul_nonneg (μ.nonneg _) (Law.nonneg ..)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [cylinder_sum, reversed]

def shorten (j : ℕ) (p : α × BitWord (j+1)) := (p.1,front j 1 p.2)

def older (n : ℕ) (p : BitWord (n+1) × α) := (front n 1 p.1,p.2)

theorem joint_short (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (joint q μ n (j+1)).map (shorten j) = joint q μ n j := by
  ext p
  rcases p with ⟨x,z⟩
  simp [Law.map, Fintype.sum_prod_type, shorten, joint, ite_and, cylinder_short]

private theorem reverse_front (q : DeletionRate) (μ : StationaryLaw) (w : Word) (z : BitWord j)
    (x : BitWord n) :
    (∑ y : BitWord (n+1), if front n 1 y = x then cylinder q μ ((List.ofFn y).reverse ++ w) z
      else 0) = cylinder q μ ((List.ofFn x).reverse ++ w) z := by
  have hf (a : BitWord n) (b : BitWord 1) : front n 1 (Fin.append a b) = a := by
    funext i; simp [front]
  rw [← (Fin.appendEquiv (α := Bool) n 1).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hf, List.ofFn_fin_append, List.reverse_append,
    List.append_assoc, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_cons]
  simp [cylinder_left]

theorem joint_older (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (joint q μ (n+1) j).map (older n) = joint q μ n j := by
  ext p
  rcases p with ⟨x,z⟩
  simpa [Law.map, Fintype.sum_prod_type, older, joint, ite_and] using reverse_front q μ [] z x

theorem joint_marks (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (joint q μ n j).map Prod.snd = (q.survivor μ).block j := by
  induction n with
  | zero =>
    ext z
    simp [Law.map, Fintype.sum_prod_type, joint]
    refine tendsto_nhds_unique (partial_limit q μ [] z) ?_
    unfold partialMass
    simpa only [List.nil_append, mark_mass, StationaryLaw.mean_apply] using
      mark_limit q μ z
  | succ n ih =>
    rw [← ih, ← joint_older q μ n j, Law.map_comp]
    rfl

private theorem cylinder_step (q : DeletionRate) (μ : StationaryLaw) (u : Word) (z : BitWord (j+1)) :
    cylinder q μ u z =
      q.d * (cylinder q μ (u++[false]) z + cylinder q μ (u++[true]) z) +
      q.s * ((∑ w : BitWord j, if Fin.cons false w = z then cylinder q μ (u++[false]) w else 0) +
             (∑ w : BitWord j, if Fin.cons true w = z then cylinder q μ (u++[true]) w else 0)) := by
  let f := fun (a : Bool) (l : ℕ) =>
    ∑ w : BitWord j, if Fin.cons a w = z then partialMass q μ (u++[a]) w l else 0
  have hf (a : Bool) : Tendsto (f a) atTop
      (𝓝 (∑ w : BitWord j, if Fin.cons a w = z then cylinder q μ (u++[a]) w else 0)) := by
    apply tendsto_finsetSum
    intro w _
    by_cases hw : Fin.cons a w = z
    · simpa [hw] using partial_limit q μ (u++[a]) w
    · simp [hw]
  have he (a : Bool) (l : ℕ) : f a l = ∑ x ∈ words l, μ (u++[a]++x) *
      ((clip q j x).map (Fin.cons a)).mass z := by
    unfold f partialMass
    simp only [Law.map, mul_sum, ite_sum_zero, mul_ite, mul_zero]
    rw [sum_comm]
  have ht := (((partial_limit q μ (u++[false]) z).add
    (partial_limit q μ (u++[true]) z)).const_mul q.d).add (((hf false).add (hf true)).const_mul q.s)
  refine tendsto_nhds_unique ((partial_limit q μ u z).comp (tendsto_add_atTop_nat 1)) ?_
  apply ht.congr'
  filter_upwards with l
  simp only [Function.comp_apply, he, partialMass, sum_words_succ, List.append_assoc,
    List.singleton_append, clip_cons, Law.blend, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by unfold DeletionRate.s; ring

private def reveal (x : BitWord (n+1) × BitWord j) :=
  ((false, x.1 0), (Fin.tail x.1, x.2))

private def retain (x : BitWord (n+1) × BitWord j) :
    (Bool × Bool) × (BitWord n × BitWord (j+1)) :=
  ((true, x.1 0), (Fin.tail x.1, Fin.cons (x.1 0) x.2))

/-- Records `(D_1,X_1)` as well as the old past and `j+1` marks. -/
def tagged (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :=
  ((joint q μ (n+1) (j+1)).map reveal).blend
    ((joint q μ (n+1) j).map retain) q.d q.pos.le q.lt_one.le

theorem restart_law (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (tagged q μ n j).map Prod.snd = joint q μ n (j+1) := by
  rw [tagged, Law.map_blend, Law.map_comp, Law.map_comp]
  ext p
  rcases p with ⟨x,z⟩
  rw [Law.blend, Law.map, Law.map]
  simp only [Fintype.sum_prod_type, sum_cons (j := n), Function.comp_apply, reveal, retain,
    Fin.cons_zero, Fin.tail_cons, Prod.mk.injEq, joint, List.ofFn_cons, List.reverse_cons]
  simp only [ite_and, sum_add_distrib, ← ite_sum_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  exact (cylinder_step q μ _ _).symm

theorem disjoint_entropy (q : DeletionRate) (P Q : Law α)
    (hd : ∀ z, P.mass z = 0 ∨ Q.mass z = 0) :
    (P.blend Q q.d q.pos.le q.lt_one.le).entropy =
      binEntropy q.s + q.d * P.entropy + q.s * Q.entropy := by
  have h (z) : negMulLog ((P.blend Q q.d q.pos.le q.lt_one.le).mass z) =
      negMulLog (q.d * P.mass z) + negMulLog (q.s * Q.mass z) := by
    rcases hd z with e|e <;> simp [Law.blend, e, DeletionRate.s]
  rw [show binEntropy q.s = binEntropy q.d from binEntropy_one_sub _,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Law.entropy_eq_negMulLog, h, sum_add_distrib, negMulLog_mul, ← mul_sum, ← sum_mul,
    P.total, Q.total, one_mul]
  unfold DeletionRate.s
  ring

theorem tagged_entropy (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (tagged q μ n j).entropy = binEntropy q.s + q.d * (joint q μ (n+1) (j+1)).entropy +
      q.s * (joint q μ (n+1) j).entropy := by
  have inj (x y : BitWord (n+1)) (h₁ : x 0 = y 0) (h₂ : Fin.tail x = Fin.tail y) : x = y := by
    calc
      _ = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = _ := by rw [h₁,h₂,Fin.cons_self_tail]
  rw [tagged, disjoint_entropy, Law.entropy_map_injective, Law.entropy_map_injective]
  · intro a b he
    simp only [retain, Prod.mk.injEq] at he
    exact Prod.ext (inj _ _ he.1.2 he.2.1) (by simpa using congrArg Fin.tail he.2.2)
  · intro a b he
    simp only [reveal, Prod.mk.injEq] at he
    exact Prod.ext (inj _ _ he.1.2 he.2.1) he.2.2
  · rintro ⟨⟨b,a⟩,p⟩
    cases b <;> simp [Law.map, retain, reveal]

private theorem tagged_short (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (tagged q μ n (j+1)).map (fun z => (z.1,shorten (j+1) z.2)) = tagged q μ n j := by
  rw [tagged, tagged, Law.map_blend, Law.map_comp, Law.map_comp]
  have e (x : BitWord (n+1) × BitWord (j+1)) :
      ((retain x).1,shorten (j+1) (retain x).2) = retain (shorten j x) := by
    simp only [retain, shorten, front_cons]
  have h₁ : ((joint q μ (n+1) (j+2)).map (shorten (j+1))).map reveal =
      (joint q μ (n+1) (j+1)).map reveal := by rw [joint_short]
  have h₂ : ((joint q μ (n+1) (j+1)).map (shorten j)).map retain =
      (joint q μ (n+1) j).map retain := by rw [joint_short]
  rw [Law.map_comp] at h₁ h₂
  simp only [Function.comp_def] at h₁ h₂
  simp only [Function.comp_def, e]
  exact congrArg₂ (fun P Q => P.blend Q q.d q.pos.le q.lt_one.le) h₁ h₂

private theorem tagged_older (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    (tagged q μ (n+1) j).map (fun z => (z.1,older n z.2)) = tagged q μ n j := by
  rw [tagged, tagged, Law.map_blend, Law.map_comp, Law.map_comp]
  have h₁ : ((joint q μ (n+2) (j+1)).map (older (n+1))).map reveal =
      (joint q μ (n+1) (j+1)).map reveal := by rw [joint_older]
  have h₂ : ((joint q μ (n+2) j).map (older (n+1))).map retain =
      (joint q μ (n+1) j).map retain := by rw [joint_older]
  rw [Law.map_comp] at h₁ h₂
  exact congrArg₂ (fun P Q => P.blend Q q.d q.pos.le q.lt_one.le) h₁ h₂

def posterior (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :=
  ((tagged q μ n j).entropy - (joint q μ n (j+1)).entropy) / log 2

theorem posterior_nonneg (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    0 ≤ posterior q μ n j := by
  rw [posterior, ← restart_law]
  exact div_nonneg (sub_nonneg.mpr (Law.entropy_map_le ..)) log_two.le

theorem posterior_past (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Antitone (fun n => posterior q μ n j) := by
  apply antitone_nat_of_succ_le
  intro n
  have ht := conditional_mono (tagged q μ (n+1) j) (older n)
  rw [restart_law, tagged_older, joint_older] at ht
  exact (div_le_div_iff_of_pos_right log_two).mpr ht

theorem posterior_marks (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    Antitone (posterior q μ n) := by
  apply antitone_nat_of_succ_le
  intro j
  have ht := conditional_mono (tagged q μ n (j+1)) (shorten (j+1))
  rw [restart_law, tagged_short, joint_short] at ht
  exact (div_le_div_iff_of_pos_right log_two).mpr ht

theorem past_entropy (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    ((joint q μ n j).map Prod.fst).entropy = (μ.block n).entropy := by
  have he (x : BitWord n) : ((joint q μ n j).map Prod.fst).mass x =
      μ (List.ofFn x).reverse := by
    simp only [Law.map, Fintype.sum_prod_type]
    rw [sum_comm]
    simp [joint, cylinder_sum]
  simp only [Law.entropy, he, StationaryLaw.block]
  congr 1
  rw [sum_words_fn n (fun x => μ x.reverse * log (μ x.reverse)), sum_words_fn n (fun x => μ x * log (μ x))]
  exact sum_bij (fun x _ => x.reverse)
    (fun x hx => mem_words.mpr (by simp [mem_words.mp hx]))
    (fun _ _ _ _ h => List.reverse_injective h)
    (fun y hy => ⟨y.reverse,mem_words.mpr (by simp [mem_words.mp hy]),List.reverse_reverse _⟩)
    (fun _ _ => rfl)

def given (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :=
  (joint q μ n j).entropy - (μ.block n).entropy

theorem given_nonneg (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    0 ≤ given q μ n j := by
  rw [given, ← past_entropy q μ n j]
  exact sub_nonneg.mpr (Law.entropy_map_le ..)

theorem given_anti (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Antitone (fun n => given q μ n j) := by
  apply antitone_nat_of_succ_le
  intro n
  let P := joint q μ (n+1) j
  have ht := conditional_mono (P.map Prod.swap) (front n 1)
  have hs : Function.Injective (@Prod.swap (BitWord (n+1)) (BitWord j)) :=
    fun _ _ e => by simpa using congrArg Prod.swap e
  have hs' : Function.Injective (@Prod.swap (BitWord n) (BitWord j)) :=
    fun _ _ e => by simpa using congrArg Prod.swap e
  have h₁ : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := Law.map_comp ..
  have h₂ : (P.map Prod.swap).map (fun z => (z.1,front n 1 z.2)) =
      (P.map (older n)).map Prod.swap := by rw [Law.map_comp, Law.map_comp]; rfl
  have h₃ : (P.map Prod.fst).map (front n 1) = (P.map (older n)).map Prod.fst := by
    rw [Law.map_comp, Law.map_comp]; rfl
  rw [h₂, h₁, h₃, Law.entropy_map_injective _ _ hs, Law.entropy_map_injective _ _ hs'] at ht
  unfold P at ht
  rw [joint_older, past_entropy, past_entropy] at ht
  exact ht

def mixed (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) := ⨅ n, given q μ n j

def c (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  (mixed q μ (j-1+1) - mixed q μ (j-1)) / log 2

def gamma (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) := ⨅ n, posterior q μ n (j-1)

def rawStep (μ : StationaryLaw) (n : ℕ) :=
  ((μ.block (n+1)).entropy - (μ.block n).entropy) / log 2

def rawRate (μ : StationaryLaw) := ⨅ n, rawStep μ n

private theorem lower_bound {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) : BddBelow (Set.range f) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact h n⟩

theorem given_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => given q μ n j) atTop (𝓝 (mixed q μ j)) :=
  tendsto_atTop_ciInf (given_anti q μ j) (lower_bound (fun _ => given_nonneg ..))

theorem gamma_limit_past (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => posterior q μ n (j-1)) atTop (𝓝 (gamma q μ j)) :=
  tendsto_atTop_ciInf (posterior_past q μ (j-1)) (lower_bound (fun _ => posterior_nonneg ..))

theorem gamma_antitone (q : DeletionRate) (μ : StationaryLaw) : Antitone (gamma q μ) := by
  intro i j hij
  exact le_of_tendsto_of_tendsto' (gamma_limit_past q μ j) (gamma_limit_past q μ i)
    (fun n => posterior_marks q μ n (Nat.sub_le_sub_right hij 1))

theorem rawStep_nonneg (μ : StationaryLaw) (n : ℕ) : 0 ≤ rawStep μ n := by
  have h := (μ.block (n+1)).entropy_map_le (front n 1)
  rw [μ.block_front] at h
  exact div_nonneg (sub_nonneg.mpr h) log_two.le

theorem rawStep_antitone (μ : StationaryLaw) : Antitone (rawStep μ) := by
  apply antitone_nat_of_succ_le
  intro k
  apply (div_le_div_iff_of_pos_right log_two).mpr
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨f,hf,hu⟩ := near_predictor μ k he
  have hg : Predictor (f ∘ front (k+1) 1) := by
    intro z
    simp only [Function.comp_apply, front_cons]
    exact hf _
  have hb := predictor_bound μ hg
  simp only [Function.comp_apply] at hb
  rw [← Law.map_expectation (μ.block (k+1+1)) (front (k+1) 1) f, μ.block_front] at hb
  exact hb.trans hu

theorem raw_limit (μ : StationaryLaw) : Tendsto (rawStep μ) atTop (𝓝 (rawRate μ)) :=
  tendsto_atTop_ciInf (rawStep_antitone μ) (lower_bound (rawStep_nonneg μ))

theorem finite_restart (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    posterior q μ n j = rawStep μ n + flagBits q.s +
      (q.d * given q μ (n+1) (j+1) + q.s * given q μ (n+1) j - given q μ n (j+1)) / log 2 := by
  rw [posterior, tagged_entropy, rawStep, flagBits]
  unfold given DeletionRate.s
  ring

/-- Exact restart with the infinite raw past. All terms here are in bits. -/
theorem restart (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    q.s * c q μ j = rawRate μ + flagBits q.s - gamma q μ j := by
  have h₁ := (given_limit q μ (j-1+1)).comp (tendsto_add_atTop_nat 1)
  have h₂ := (given_limit q μ (j-1)).comp (tendsto_add_atTop_nat 1)
  have ht := ((raw_limit μ).add_const (flagBits q.s)).add
    ((((h₁.const_mul q.d).add (h₂.const_mul q.s)).sub
      (given_limit q μ (j-1+1))).div_const (log 2))
  have he := tendsto_nhds_unique (gamma_limit_past q μ j) (ht.congr'
    (Eventually.of_forall fun n => (finite_restart q μ n (j-1)).symm))
  rw [he, c]
  unfold DeletionRate.s
  ring

theorem c_monotone (q : DeletionRate) (μ : StationaryLaw) : Monotone (c q μ) := by
  intro i j hij
  apply le_of_mul_le_mul_left _ q.s_pos
  rw [restart, restart]
  exact sub_le_sub_left (gamma_antitone q μ hij) _

theorem c_le_a (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    c q μ j ≤ a q μ j := by
  apply (div_le_div_iff_of_pos_right log_two).mpr
  apply le_of_tendsto' ((given_limit q μ (j-1+1)).sub (given_limit q μ (j-1)))
  intro n
  have ht := conditional_mono (joint q μ n (j-1+1)) (front (j-1) 1)
  change (joint q μ n (j-1+1)).entropy - _ ≤
    ((joint q μ n (j-1+1)).map (shorten (j-1))).entropy - _ at ht
  rw [joint_short, joint_marks, StationaryLaw.block_front] at ht
  unfold given h
  linarith only [ht]

def markRate (q : DeletionRate) (μ : StationaryLaw) := rawRate (q.survivor μ)

theorem markRate_le (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    markRate q μ ≤ a q μ j :=
  ciInf_le (lower_bound (rawStep_nonneg (q.survivor μ))) (j-1)

theorem a_limit (q : DeletionRate) (μ : StationaryLaw) :
    Tendsto (a q μ) atTop (𝓝 (markRate q μ)) :=
  (raw_limit (q.survivor μ)).comp (tendsto_sub_atTop_nat 1)

/-- Dropping all but `n` past sites costs at most the corresponding
raw one-step entropy excess after multiplying by survival. -/
theorem finite_past_bound (q : DeletionRate) (μ : StationaryLaw) (n j : ℕ) :
    q.s * ((given q μ n (j+1) - given q μ n j) / log 2) ≤
      rawStep μ n - rawRate μ + q.s * c q μ (j+1) := by
  have hp : gamma q μ (j+1) ≤ posterior q μ n j :=
    ciInf_le (lower_bound (fun i => posterior_nonneg q μ i j)) n
  rw [finite_restart] at hp
  rw [restart]
  have h₁ := mul_le_mul_of_nonneg_left (given_anti q μ (j+1) (Nat.le_succ n)) q.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (given_anti q μ j (Nat.le_succ n)) q.s_pos.le
  have h₃ := (div_le_div_iff_of_pos_right log_two).mpr (add_le_add h₁ h₂)
  simp only [div_eq_mul_inv] at hp h₃ ⊢
  unfold DeletionRate.s at hp h₃ ⊢
  linarith only [hp,h₃]

private theorem mark_le_of_bound (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (b : ℝ)
    (hb : ∀ j, q.s * ((given q μ n (j+1) - given q μ n j) / log 2) ≤ b) :
    q.s * markRate q μ ≤ b := by
  have ht (j : ℕ) : (q.s * markRate q μ - b) * log 2 ≤
      q.s * ((h q μ (j+1) - given q μ n (j+1)) - (h q μ j - given q μ n j)) := by
    have hi : markRate q μ ≤ (h q μ (j+1) - h q μ j) / log 2 := markRate_le q μ (j+1)
    have hu := hb j
    rw [← mul_div_assoc, div_le_iff₀ log_two] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left ((le_div_iff₀ log_two).mp hi) q.s_pos.le]
  by_contra! hn
  have hp : 0 < (q.s * markRate q μ - b) * log 2 := mul_pos (sub_pos.mpr hn) log_two
  obtain ⟨l,hl⟩ := exists_nat_gt
    (q.s * ((μ.block n).entropy - (h q μ 0 - given q μ n 0)) /
      ((q.s * markRate q μ - b) * log 2))
  have hs := sum_le_sum (s := range l) fun i _ => ht i
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    sum_range_sub (fun j => h q μ j - given q μ n j)] at hs
  have hm : h q μ l - given q μ n l ≤ (μ.block n).entropy := by
    have h₁ := (joint q μ n l).entropy_map_le Prod.snd
    rw [joint_marks] at h₁
    unfold h given
    linarith only [h₁]
  exact ((div_lt_iff₀ hp).mp hl).not_ge
    (hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl) q.s_pos.le))

private theorem mark_le (q : DeletionRate) (μ : StationaryLaw)
    {r : ℝ} (hr : ∀ j, c q μ j ≤ r) : markRate q μ ≤ r := by
  apply le_of_mul_le_mul_left _ q.s_pos
  have ht := ((raw_limit μ).sub_const (rawRate μ)).add_const (q.s*r)
  rw [sub_self, zero_add] at ht
  apply ge_of_tendsto' ht
  intro n
  apply mark_le_of_bound q μ n
  intro j
  exact (finite_past_bound q μ n j).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hr _) q.s_pos.le))

theorem c_le_markRate (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    c q μ j ≤ markRate q μ := by
  apply ge_of_tendsto (a_limit q μ)
  filter_upwards [eventually_ge_atTop j] with k hk
  exact (c_monotone q μ hk).trans (c_le_a ..)

theorem c_limit (q : DeletionRate) (μ : StationaryLaw) :
    Tendsto (c q μ) atTop (𝓝 (markRate q μ)) := by
  have hb : BddAbove (Set.range (c q μ)) := ⟨markRate q μ,by
    rintro _ ⟨j,rfl⟩; exact c_le_markRate ..⟩
  have he : (⨆ j, c q μ j) = markRate q μ :=
    le_antisymm (ciSup_le (c_le_markRate q μ)) (mark_le q μ (le_ciSup hb))
  rw [← he]
  exact tendsto_atTop_ciSup (c_monotone q μ) hb

def gammaInf (q : DeletionRate) (μ : StationaryLaw) :=
  rawRate μ + flagBits q.s - q.s * markRate q μ

theorem gamma_limit (q : DeletionRate) (μ : StationaryLaw) :
    Tendsto (gamma q μ) atTop (𝓝 (gammaInf q μ)) := by
  have ht := ((c_limit q μ).const_mul q.s).const_sub (rawRate μ + flagBits q.s)
  exact ht.congr' (Eventually.of_forall fun j => by rw [restart, sub_sub_cancel])

def pastMI (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :=
  (h q μ j - mixed q μ j) / log 2

theorem pastMI_limit (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    Tendsto (fun n => ((μ.block n).entropy + h q μ j - (joint q μ n j).entropy) / log 2)
      atTop (𝓝 (pastMI q μ j)) := by
  refine (((given_limit q μ j).const_sub (h q μ j)).div_const (log 2)).congr'
    (Eventually.of_forall fun n => ?_)
  unfold given
  ring

theorem increment (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    pastMI q μ (j+1) - pastMI q μ j = a q μ (j+1) - c q μ (j+1) := by
  simp only [pastMI, a, c, Nat.add_sub_cancel]
  ring

theorem gamma_excess (q : DeletionRate) (μ : StationaryLaw) (j : ℕ) :
    (gamma q μ j - gammaInf q μ) / q.s = markRate q μ - c q μ j := by
  rw [div_eq_iff q.s_pos.ne', gammaInf]
  linarith only [restart q μ j]

open scoped ENNReal

/-- Supremum of finite conditional mutual informations. No summability premise. -/
def mixedTail (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (pastMI q μ (m+n) - pastMI q μ m)

theorem decomposition (q : DeletionRate) (μ : StationaryLaw) (m : ℕ) :
    mixedTail q μ m =
      (∑' i : ℕ, ENNReal.ofReal (a q μ (m+i+1) - markRate q μ)) +
      ∑' i : ℕ, ENNReal.ofReal ((gamma q μ (m+i+1) - gammaInf q μ) / q.s) := by
  rw [← ENNReal.tsum_add, ENNReal.tsum_eq_iSup_nat, mixedTail]
  refine iSup_congr fun n => ?_
  have h (i : ℕ) : ENNReal.ofReal (a q μ (m+i+1) - markRate q μ) +
      ENNReal.ofReal ((gamma q μ (m+i+1) - gammaInf q μ) / q.s) =
      ENNReal.ofReal (pastMI q μ (m+(i+1)) - pastMI q μ (m+i)) := by
    rw [gamma_excess, ← ENNReal.ofReal_add (sub_nonneg.mpr (markRate_le ..))
      (sub_nonneg.mpr (c_le_markRate ..)), ← Nat.add_assoc m i 1, increment, sub_add_sub_cancel]
  have ht (i : ℕ) : 0 ≤ pastMI q μ (m+(i+1)) - pastMI q μ (m+i) := by
    rw [← Nat.add_assoc, increment]; exact sub_nonneg.mpr (c_le_a ..)
  simp_rw [h]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ht i),
    sum_range_sub (fun i => pastMI q μ (m+i)), Nat.add_zero]
end Restart

end
end DeletionCapacity.Structural.WindowHierarchy
