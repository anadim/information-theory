import DeletionCapacity.Structural.CutCost
import DeletionCapacity.Structural.ExteriorRays
import DeletionCapacity.Structural.PacketHiding
import DeletionCapacity.Structural.RunLengthMarkov
import Mathlib.Analysis.Convex.KreinMilman

/-! # Closing finite marker frames under stationarity -/

namespace DeletionCapacity.Structural

open BDCFormal Information Finset Filter Topology
open scoped Matrix.Norms.Operator

set_option autoImplicit false
noncomputable section

structure Part1AnalyticInputs (q : DeletionRate) : Prop where
  cutBound : CutBound q
  scoreTail : ScoreTail q
  gapBill : GapBill q

variable {q : DeletionRate} {μ ν : StationaryLaw} {z : Word} {n r : ℕ}

/-- A stationary component of positive weight remains optimal. -/
theorem Optimal.of_dom (hμ : Optimal q μ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h : ∀ w, p * ν w ≤ μ w) : Optimal q ν := by
  refine le_antisymm (ν.infoRate_le_C q) ?_
  have hl := potentialEnvelope_limit 0 ((1 - 2 * Real.log p)/2)
  rw [zero_div] at hl
  have ht := (ν.converges q).add hl
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [← add_div, le_div_iff₀ (Nat.cast_pos.mpr hj), potentialEnvelope, add_comm (j:ℝ) 1]
  have hi := rare_nats hμ (ν.block j) hp hp' (fun x => h (List.ofFn x))
  unfold StationaryLaw.blockInfo
  apply le_of_mul_le_mul_right _ log_two
  rw [add_mul, div_mul_cancel₀ _ log_two.ne']
  linarith

namespace MarkerFrame

variable (F : MarkerFrame μ z n)

def weights (i : Fin n) (y : Word) : ℝ := (F.core⁻¹ * F.col y) i ()

/-- Keep the interpolation coefficients fixed, even at limits with smaller rank. -/
def Rows (u : Word → ℝ) : Prop :=
  ∀ x y, u (x ++ z ++ y) = ∑ i, u (x ++ z ++ F.Y i) * F.weights i y

theorem rows_self : F.Rows μ.mass := by
  intro x y
  rw [← F.interpolate, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem Rows.rank {F : MarkerFrame μ z n} (h : F.Rows ν.mass) :
    RankLE (markerHankel ν z) n := by
  simpa only [Fintype.card_fin] using rankLE_of_factorization (K := markerHankel ν z)
    (fun x i => ν (x ++ z ++ F.Y i)) F.weights h

theorem Rows.limit {F : MarkerFrame μ z n} {u : ℕ → Word → ℝ} {v : Word → ℝ}
    (h : ∀ i, F.Rows (u i)) (hl : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    F.Rows v := by
  intro x y
  apply tendsto_nhds_unique (hl _)
  simp_rw [fun i => h i x y]
  exact tendsto_finsetSum _ fun i _ => (hl _).mul_const _

private def face (q : DeletionRate) : Set (Word → ℝ) :=
  {u | ∃ ν : StationaryLaw, ν.mass = u ∧ Optimal q ν ∧ F.Rows ν.mass}

private theorem prob_le (μ : StationaryLaw) (w : Word) : μ w ≤ 1 := by
  simpa [μ.empty] using μ.append_le_left [] w

private def box := Set.univ.pi (fun _ : Word => Set.Icc (0 : ℝ) 1)

private theorem compact_box : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc

private theorem optimal_limit {ν : ℕ → StationaryLaw} {v : Word → ℝ}
    (hl : ∀ w, Tendsto (fun j => ν j w) atTop (𝓝 (v w)))
    (hi : Tendsto (fun j => (ν j).infoRate q) atTop (𝓝 (C q))) :
    ∃ ω : StationaryLaw, ω.mass = v ∧ Optimal q ω := by
  let ω : StationaryLaw := {
    mass := v
    nonneg := fun w => ge_of_tendsto' (hl w) fun j => (ν j).nonneg w
    empty := tendsto_nhds_unique (hl []) (by
      simp only [StationaryLaw.empty]; exact tendsto_const_nhds)
    left := fun w => tendsto_nhds_unique ((hl _).add (hl _)) (by
      simp only [StationaryLaw.left]; exact hl w)
    right := fun w => tendsto_nhds_unique ((hl _).add (hl _)) (by
      simp only [StationaryLaw.right]; exact hl w) }
  refine ⟨ω, rfl, le_antisymm (ω.infoRate_le_C q) ?_⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ω.converges q)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm), mul_comm]
  have ht := (information_tendsto (deletionChannel m q.d q.pos.le q.lt_one.le)
    (P := fun j => (ν j).block m) (Q := ω.block m)
    (fun x => hl (List.ofFn x))).div_const (Real.log 2)
  exact le_of_tendsto_of_tendsto (hi.const_mul (m : ℝ)) ht
    (Eventually.of_forall fun j => (ν j).block_lower q m)

theorem strict_gap (q : DeletionRate) (P : StationaryLaw → Prop)
    (h : ∀ ω : StationaryLaw, Optimal q ω → ∀ ν : ℕ → StationaryLaw,
      (∀ w, Tendsto (fun j => ν j w) atTop (𝓝 (ω w))) → (∀ j, P (ν j)) → False) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : StationaryLaw, P ν → ν.infoRate q ≤ C q - ε := by
  by_contra! he
  choose ν hp hi using fun j : ℕ => he (1 / (j+1:ℝ)) (by positivity)
  have hb (i) : (ν i).mass ∈ box := fun w _ => ⟨(ν i).nonneg _, prob_le ..⟩
  obtain ⟨v,_,φ,hφ,hl⟩ := compact_box.tendsto_subseq hb
  have ht : Tendsto (fun j : ℕ => C q - 1 / (j+1:ℝ)) atTop (𝓝 (C q)) := by
    simpa using (tendsto_const_nhds (x := C q)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := ht.squeeze (tendsto_const_nhds (x := C q)) (fun j => (hi j).le)
    (fun j => (ν j).infoRate_le_C q)
  have hm (w) : Tendsto (fun j => ν (φ j) w) atTop (𝓝 (v w)) := tendsto_pi_nhds.mp hl w
  obtain ⟨ω,rfl,ho⟩ := optimal_limit (ν := ν ∘ φ) hm (hu.comp hφ.tendsto_atTop)
  exact h ω ho (ν ∘ φ) hm (fun j => hp (φ j))

private theorem compact_face (q : DeletionRate) : IsCompact (F.face q) := by
  refine compact_box.of_isClosed_subset (isSeqClosed_iff_isClosed.mp ?_) ?_
  · intro u v hu hv
    simp only [face, Set.mem_ofPred_eq] at hu
    choose ν he ho hr using hu
    have hl (w) : Tendsto (fun j => ν j w) atTop (𝓝 (v w)) := by
      simp_rw [he]
      exact tendsto_pi_nhds.mp hv w
    obtain ⟨ω,rfl,ho'⟩ := optimal_limit (q := q) hl
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
        (show (ν j).infoRate q = C q from ho j).symm))
    exact ⟨ω,rfl,ho',Rows.limit hr hl⟩
  · rintro _ ⟨ν, rfl, _, _⟩ w _
    exact ⟨ν.nonneg _, prob_le ..⟩

private def avg (ν : StationaryLaw) (x : Word) (N : ℕ) (y : Word) :=
  (N : ℝ)⁻¹ * ∑ a ∈ gaps N, ν (x ++ a ++ y)

private theorem avg_nonneg (ν : StationaryLaw) (x : Word) (N : ℕ) (y : Word) :
    0 ≤ avg ν x N y :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => ν.nonneg _)

private theorem gap_le (ν : StationaryLaw) (x y : Word) (j : ℕ) :
    ∑ a ∈ words j, ν (x ++ a ++ y) ≤ ν y := by
  refine le_trans ?_ (ν.sum_prefix j y).le
  exact sum_le_sum fun a _ => by rw [List.append_assoc]; exact ν.append_le_right ..

private theorem avg_le (ν : StationaryLaw) (x : Word) (N : ℕ) (y : Word) :
    avg ν x N y ≤ ν y := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simpa [avg] using ν.nonneg y
  rw [avg, sum_gaps, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  simpa using sum_le_sum (s := range N) (fun j _ => gap_le ν x y j)

private theorem avg_rows (h : F.Rows ν.mass) (x : Word) (N : ℕ) : F.Rows (avg ν x N) := by
  intro l r
  simp only [avg, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm (s := univ)]
  simp only [← List.append_assoc]
  apply congrArg ((N:ℝ)⁻¹ * ·)
  exact sum_congr rfl fun a _ => h (x ++ a ++ l) r

private theorem avg_left (ν : StationaryLaw) (x : Word) (N : ℕ) (y : Word) :
    |avg ν x N (false :: y) + avg ν x N (true :: y) - avg ν x N y| ≤ 1 / (N:ℝ) := by
  let f (j : ℕ) := ∑ a ∈ words j, ν (x ++ a ++ y)
  have e (j : ℕ) : (∑ a ∈ words j, ν (x ++ a ++ false :: y)) +
      (∑ a ∈ words j, ν (x ++ a ++ true :: y)) = f (j+1) := by
    simp only [f, sum_words_snoc, List.append_assoc, List.singleton_append, sum_add_distrib]
  simp only [avg, sum_gaps, ← mul_add, ← mul_sub, ← sum_add_distrib (s := range N), e]
  change |(N:ℝ)⁻¹ * ((∑ j ∈ range N, f (j+1)) - ∑ j ∈ range N, f j)| ≤ _
  rw [← sum_sub_distrib, sum_range_sub, abs_mul, one_div, abs_of_nonneg (by positivity :
    0 ≤ (N:ℝ)⁻¹)]
  have h (j) : f j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sum_nonneg fun _ _ => ν.nonneg _, (gap_le ..).trans (prob_le ..)⟩
  apply mul_le_of_le_one_right (by positivity)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (h 0).1).trans (h N).2,
    (sub_le_self _ (h N).1).trans (h 0).2⟩

/-- A limit of past-weighted rows is a stationary *sub*law. Use the two
directions about the midpoint to avoid conditioning on a null cylinder. -/
private theorem extreme_cesaro {ν : StationaryLaw} (ho : Optimal q ν) (hr : F.Rows ν.mass)
    (hm : ∀ u ∈ F.face q, u z ≤ ν z)
    (he : ν.mass ∈ Set.extremePoints ℝ {u ∈ F.face q | u z = ν z}) :
    ν.CesaroIndependent := by
  intro x y
  change Tendsto (fun N => avg ν x N y) atTop _
  by_contra h
  obtain ⟨s, hs, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨t, ht, htopen, htmem⟩ := mem_nhds_iff.mp hs
  have ha : ∃ᶠ N in atTop, avg ν x N ∈ box ∩ {u | u y ∉ t} :=
    hf.mono fun N hN => ⟨fun w _ =>
      ⟨avg_nonneg .., (avg_le ..).trans (prob_le ..)⟩, fun e => hN (ht e)⟩
  obtain ⟨v, hv, φ, hφ, lim⟩ :=
    (compact_box.inter_right ((htopen.preimage (continuous_apply y)).isClosed_compl)).tendsto_subseq' ha
  have hl (w) : Tendsto (fun j => avg ν x (φ j) w) atTop (𝓝 (v w)) := tendsto_pi_nhds.mp lim w
  have h0 : v [] = ν x := by
    apply tendsto_nhds_unique (hl [])
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
    simp [avg, sum_gaps, ν.sum_suffix, (Nat.cast_pos.mpr hj : 0 < (φ j:ℝ)).ne']
  have hL (w) : v (false :: w) + v (true :: w) = v w := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply tendsto_nhds_unique ((((hl _).add (hl _)).sub (hl _)).abs)
    exact tendsto_const_nhds.squeeze (tendsto_one_div_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun _ => abs_nonneg _) fun j => avg_left ν x (φ j) w
  have hR (w) : v (w ++ [false]) + v (w ++ [true]) = v w := by
    apply tendsto_nhds_unique ((hl _).add (hl _))
    simp only [avg, ← mul_add, ← sum_add_distrib, ← List.append_assoc, ν.right]
    exact hl w
  have hr' : F.Rows v := Rows.limit (fun _ => F.avg_rows hr _ _) hl
  have hv' (w) := le_of_tendsto' (hl w) (fun j => avg_le ν x (φ j) w)
  let u (a : ℝ) (w : Word) := ν w + a*(v w - ν x * ν w)
  have hu (a : ℝ) (ea : a = 1 ∨ a = -1) : u a ∈ F.face q := by
    have hb (w) : 0 ≤ u a w ∧ 1/2 * u a w ≤ ν w := by
      have h1 := mul_le_of_le_one_left (ν.nonneg w) (prob_le ν x)
      have h2 := mul_nonneg (ν.nonneg x) (ν.nonneg w)
      have h3 := (hv.1 w (Set.mem_univ _)).1
      dsimp [u]
      rcases ea with rfl | rfl <;> constructor <;> linarith only [h1, h2, h3, hv' w]
    let ω : StationaryLaw := {
      mass := u a
      nonneg := fun w => (hb w).1
      empty := by simp [u, h0, ν.empty]
      left := fun w => by
        dsimp [u]
        rw [← hL w, ← ν.left w]
        ring
      right := fun w => by
        dsimp [u]
        rw [← hR w, ← ν.right w]
        ring }
    refine ⟨ω, rfl, ho.of_dom (p := 1/2) (by norm_num) (by norm_num) (fun w => (hb w).2), ?_⟩
    intro l r
    simp only [ω, u, hr l r, hr' l r, add_mul, mul_assoc, sub_mul, sum_add_distrib,
      sum_sub_distrib, ← mul_sum]
  have hp := hu 1 (.inl rfl)
  have hn := hu (-1) (.inr rfl)
  have em (w) : u 1 w + u (-1) w = 2 * ν w := by dsimp [u]; ring
  have ep := hm _ hp
  have en := hm _ hn
  have heq : u 1 = ν.mass := by
    refine he.2 (x₁ := u 1) ⟨hp, by linarith [em z]⟩ (x₂ := u (-1))
      ⟨hn, by linarith [em z]⟩ ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [em w]
  have hxy := congrFun heq y
  dsimp [u] at hxy
  exact hv.2 (show v y ∈ t by rw [show v y = ν x * ν y by linarith]; exact htmem)

theorem select (ho : Optimal q μ) :
    ∃ ν : StationaryLaw, Optimal q ν ∧ μ z ≤ ν z ∧ F.Rows ν.mass ∧ ν.CesaroIndependent := by
  have hc := F.compact_face q
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨μ.mass, μ, rfl, ho, F.rows_self⟩
    (continuous_apply z).continuousOn
  have he : IsCompact {v ∈ F.face q | v z = u z} :=
    hc.inter_right (isClosed_eq (continuous_apply z) continuous_const)
  obtain ⟨v, ⟨⟨ν, rfl, hν, hr⟩, hmax⟩, hx⟩ := he.extremePoints_nonempty ⟨u, hu, rfl⟩
  have h (w) (hw : w ∈ F.face q) : w z ≤ ν z := (hm hw).trans_eq hmax.symm
  refine ⟨ν, hν, h _ ⟨μ, rfl, ho, F.rows_self⟩, hr, F.extreme_cesaro hν hr h ?_⟩
  rw [hmax]
  exact ⟨⟨⟨ν, rfl, hν, hr⟩, hmax⟩, hx⟩

end MarkerFrame

theorem RankLE.cesaro_optimal (hr : RankLE (markerHankel μ z) r) (ho : Optimal q μ)
    (hz : 0 < μ z) :
    ∃ ν : StationaryLaw, Optimal q ν ∧ 0 < ν z ∧ RankLE (markerHankel ν z) r ∧
      ν.CesaroIndependent := by
  obtain ⟨_, hn, ⟨F⟩⟩ := hr.frame hz
  obtain ⟨ν, hν, hm, hs, he⟩ := F.select ho
  exact ⟨ν, hν, hz.trans_le hm, hs.rank.mono hn, he⟩

namespace Rays

open MeasureTheory

theorem past_succ (ω : Rays) (i : ℕ) : past (i+1) ω = ω.1 i :: past i ω := by
  induction i generalizing ω with
  | zero => rfl
  | succ i ih =>
    have e (k) : past (k+1) ω = past k (fun j => ω.1 (j+1), ω.2) ++ [ω.1 0] :=
      List.reverse_cons ..
    rw [e (i+1), ih (fun j => ω.1 (j+1), ω.2), e i]
    rfl

theorem future_succ (ω : Rays) (i : ℕ) : future (i+1) ω = future i ω ++ [ω.2 i] := by
  induction i generalizing ω with
  | zero => rfl
  | succ i ih =>
    have e (k) : future (k+1) ω = ω.2 0 :: future k (ω.1, fun j => ω.2 (j+1)) := rfl
    rw [e (i+1), ih (ω.1, fun j => ω.2 (j+1)), e i]
    rfl

theorem measurable_rect (μ : StationaryLaw) (z l r : Word) : MeasurableSet (rect l r) := by
  let E := model μ z
  rw [E.generates]
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨l, r, rfl⟩)

def table (A : Measure Rays) (l r : Word) := A.real (rect l r) / A.real Set.univ

theorem joint_table (μ : StationaryLaw) (z : Word) (A : Measure Rays)
    [IsFiniteMeasure A] (h : 0 < A.real Set.univ) :
    Joint (table A) := by
  have left (ω : Rays) (l r : Word) (b : Bool) :
      ω ∈ rect (b :: l) r ↔ ω.1 l.length = b ∧ ω ∈ rect l r := by
    simp only [rect, Set.mem_ofPred_eq, List.length_cons, past_succ, List.cons.injEq, and_assoc]
  have right (ω : Rays) (l r : Word) (b : Bool) :
      ω ∈ rect l (r ++ [b]) ↔ ω.2 r.length = b ∧ ω ∈ rect l r := by
    simp only [rect, Set.mem_ofPred_eq, List.length_append, List.length_singleton, future_succ]
    have e : (future r.length ω ++ [ω.2 r.length] = r ++ [b]) ↔
        future r.length ω = r ∧ ω.2 r.length = b := by
      constructor
      · intro he
        have he' := List.append_inj he (by
          have hh := congrArg List.length he
          simpa using hh)
        exact ⟨he'.1, (List.cons.inj he'.2).1⟩
      · rintro ⟨he, hb⟩; rw [he, hb]
    rw [e]
    tauto
  refine ⟨by rw [table, full, div_self h.ne'], fun _ _ =>
    div_nonneg measureReal_nonneg h.le, fun l r => ?_, fun l r => ?_⟩
  · have e : rect (false :: l) r ∪ rect (true :: l) r = rect l r := by
      ext ω; rw [Set.mem_union, left, left]; cases ω.1 l.length <;> simp
    have hd : Disjoint (rect (false :: l) r) (rect (true :: l) r) := by
      refine Set.disjoint_left.mpr fun ω hf ht => ?_
      exact Bool.false_ne_true (((left ..).mp hf).1.symm.trans ((left ..).mp ht).1)
    rw [table, table, ← add_div, ← measureReal_union hd (measurable_rect μ z _ _), e]
    rfl
  · have e : rect l (r ++ [false]) ∪ rect l (r ++ [true]) = rect l r := by
      ext ω; rw [Set.mem_union, right, right]; cases ω.2 r.length <;> simp
    have hd : Disjoint (rect l (r ++ [false])) (rect l (r ++ [true])) := by
      refine Set.disjoint_left.mpr fun ω hf ht => ?_
      exact Bool.false_ne_true (((right ..).mp hf).1.symm.trans ((right ..).mp ht).1)
    rw [table, table, ← add_div, ← measureReal_union hd (measurable_rect μ z _ _), e]
    rfl

theorem mass_le {A D : Measure Rays} [IsFiniteMeasure D] {u : ℝ} (hu : 0 ≤ u)
    (h : A ≤ u.toNNReal • D) (s : Set Rays) : A.real s ≤ u * D.real s := by
  have h' : A.real s ≤ (u.toNNReal • D).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h s)
  rwa [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hu] at h'

end Rays

namespace MarkerFrame

variable (F : MarkerFrame μ z n)

/-- A family of rescaled arcs close to one representative. The marker
is counted as part of the slot, so neither exterior needs conditioning. -/
def Close (v : Word) (u γ a : ℝ) (x : Word) : Prop :=
  ∃ w, x = z ++ w ∧ Arc z w ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ a ∧
    F.K * ‖u • F.T v - t • F.T w‖ ≤ γ/2

theorem table_of_close {v : Word} (hv : Arc z v) {u γ a b : ℝ}
    (hu : 0 ≤ u) (hγ : 0 < γ) (ha : 0 < a) (hm : γ ≤ u * arcProb μ z v)
    (hb : F.K * ‖u • F.T v‖ ≤ b) :
    ∃ R, Joint R ∧ (∀ x, R x [] ≤ (b / (μ z * (γ/2))) * μ x) ∧
      (∀ x, R [] x ≤ (b / (μ z * (γ/2))) * μ x) ∧
      ∀ x, F.Close v u γ a x → ∀ l r, (μ z * (γ/2) / a) * R l r ≤ μ (l ++ x ++ r) := by
  let E := Rays.model μ z
  let A := E.common v u γ
  have : MeasureTheory.IsFiniteMeasure A := by unfold A ExteriorModel.common; infer_instance
  obtain ⟨hA, hB, hS⟩ := E.common_submeasure F hv hu hγ hm
  have h0 := half_pos hγ
  have h1 : 0 < A.real Set.univ := h0.trans_le hA
  have hz := F.pos
  have hb' : 0 ≤ b := (mul_nonneg F.K_pos.le (norm_nonneg _)).trans hb
  have h (l r : Word) : Rays.table A l r ≤ b * reference μ z l r / (γ/2) := by
    have hh := Rays.mass_le (mul_nonneg F.K_pos.le (norm_nonneg _)) hB (E.rect l r)
    have h' := hh.trans (mul_le_mul_of_nonneg_right hb MeasureTheory.measureReal_nonneg)
    rw [E.base_apply] at h'
    exact div_le_div₀ ((MeasureTheory.measureReal_nonneg).trans h') h' h0 hA
  refine ⟨Rays.table A, Rays.joint_table μ z A h1, fun x => (h x []).trans ?_,
    fun x => (h [] x).trans ?_, ?_⟩
  · rw [reference, μ.empty, mul_one]
    calc
      _ ≤ b * (μ x / μ z) / (γ/2) := by gcongr; exact μ.append_le_left ..
      _ = _ := by ring
  · rw [reference, List.nil_append, div_self hz.ne', one_mul]
    have h' := mul_le_of_le_one_right (mul_nonneg hb' (μ.nonneg x)) (prob_le μ z)
    field_simp
    linarith
  rintro _ ⟨w, rfl, hw, t, ht, hta, he⟩ l r
  have e := (Rays.mass_le ht (hS w hw t ht he) (E.rect l r)).trans
    (mul_le_mul_of_nonneg_right hta MeasureTheory.measureReal_nonneg)
  rw [E.slot_apply, exterior, List.append_assoc] at e
  have h' : γ/2 * Rays.table A l r ≤ A.real (Rays.rect l r) := by
    unfold Rays.table
    rw [← mul_div_assoc, div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hA MeasureTheory.measureReal_nonneg
  have h'' := h'.trans e
  simp only [List.append_assoc]
  field_simp at h'' ⊢
  linarith

/-- A uniform O(1) bill for close families on which the rescaling and
the length, multiplied by the corresponding output TV, are controlled. -/
theorem bounded_bill (hμ : Optimal q μ) (hg : GapBill q) {γ b : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 1) (D : ℝ) :
    ∃ M : ℝ, ∀ {t : ℕ} (P Q : Law (BitWord t)) {v : Word} {u a : ℝ},
      Arc z v → 0 ≤ u → γ ≤ u * arcProb μ z v → F.K * ‖u • F.T v‖ ≤ b → 1 ≤ a →
      (∀ w, 0 < P.mass w → F.Close v u γ a (List.ofFn w)) →
      (∀ w, 0 < Q.mass w → F.Close v u γ a (List.ofFn w)) →
      gapTV q P Q * ((t:ℝ)+1) ≤ D → gapTV q P Q * lg a ≤ D →
      |bill q Q - bill q P| ≤ M := by
  obtain ⟨K, hk, h⟩ := hg
  let c := μ z * (γ/2)
  let B := max 1 (b/c)
  have hc : 0 < c := mul_pos F.pos (half_pos hγ)
  have hc' : c ≤ 1 :=
    (mul_le_of_le_one_right F.pos.le (by linarith : γ/2 ≤ 1)).trans (prob_le ..)
  have hn : lg c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc.le hc') log_two.le
  refine ⟨K + 2*fee (lg B) + 2*(K*D+D+(-lg c)*D), ?_⟩
  intro t P Q v u a hv hu hm hb ha hP hQ hD hL
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨R, hR, h₁, h₂, h₃⟩ := F.table_of_close hv hu hγ ha' hm hb
  have hB : b/c ≤ B := le_max_right ..
  have he := h μ hμ t P Q R (c/a) B hR (div_pos hc ha')
    ((div_le_one ha').mpr (hc'.trans ha)) (le_max_left ..)
    (fun w hw => h₃ _ (hP w hw)) (fun w hw => h₃ _ (hQ w hw))
    (fun x => (h₁ x).trans (mul_le_mul_of_nonneg_right hB (μ.nonneg _)))
    (fun x => (h₂ x).trans (mul_le_mul_of_nonneg_right hB (μ.nonneg _)))
  have hd : 0 ≤ gapTV q P Q := div_nonneg (Packet.variation_nonneg _) (by norm_num)
  have hd' : gapTV q P Q ≤ D :=
    (le_mul_of_one_le_right hd (le_add_of_nonneg_left (Nat.cast_nonneg t))).trans hD
  have e : lg (1/(c/a)) = lg a - lg c := by
    rw [one_div, inv_div, lg, lg, lg, Real.log_div ha'.ne' hc.ne', sub_div]
  rw [e] at he
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hD hk.le, hL,
    mul_le_mul_of_nonneg_left hd' (neg_nonneg.mpr hn)]

end MarkerFrame

end
end DeletionCapacity.Structural
