import Marton.Mixture
import Marton.Word
import Mathlib.Topology.Order.Monotone

/-! Operational private-message capacity. The input and all messages live
on one finite probability space, so encoder randomization is allowed.
Only the marginal channels occur in the individual error probabilities. -/

noncomputable section
open Finset Filter Topology
namespace Marton
open Sig

theorem entropy_uniform {m : ℕ} (hm : 0 < m) :
    (Dist.unif m hm).H = Real.log m := by
  simp only [Dist.H, Dist.unif, Real.negMulLog, Real.log_inv, neg_mul_neg,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem guess_entropy {Ω : Type} [Fintype Ω] {m : ℕ} (hm : 0 < m) (x : Ω → Fin m)
    (g : Fin m) (p : Dist Ω) :
    (see x).I p ≤ 2 + Real.log m * p.E (fun i => if x i = g then 0 else 1) := by
  let q := p.map x
  have ht (a : Fin m) :
      Real.negMulLog (q a) ≤ (if a = g then 1 else 0) + (m : ℝ)⁻¹ +
        Real.log m * (q a * (if a = g then 0 else 1)) := by
    have hp : 0 < (m : ℝ) := by positivity
    split
    · linarith [Real.negMulLog_le_one_sub_self (q.nn a), q.nn a, inv_pos.mpr hp]
    · have h := Real.negMulLog_le_one_sub_self (mul_nonneg hp.le (q.nn a))
      rw [Real.negMulLog_mul, show Real.negMulLog m = -(m : ℝ) * Real.log m by rfl] at h
      apply le_of_mul_le_mul_left _ hp
      linarith [mul_inv_cancel₀ hp.ne', mul_nonneg hp.le (q.nn a)]
  rw [see_I, ← Dist.map_E p x (fun a => if a = g then 0 else 1)]
  have h := sum_le_sum (s := univ) fun a _ => ht a
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  simpa [Dist.H, Dist.E, q, ne_of_gt hm, one_add_one_eq_two] using h

theorem fano {Ω : Type} [Fintype Ω] {m : ℕ} (hm : 0 < m) (x : Ω → Fin m)
    (p : Dist Ω) (hu : p.map x = Dist.unif m hm) (A : Sig Ω) (d : A.Out → Fin m) :
    Real.log m * (1 - (A.out p).E (fun o =>
      (A.post p o).E fun i => if x i = d o then 0 else 1)) - 2 ≤ (see x).cor A p := by
  have h := (A.out p).E_mono fun o => guess_entropy hm x (d o) (A.post p o)
  rw [Dist.E_add, Dist.E_const, Dist.E_mul] at h
  rw [cor, see_I, hu, entropy_uniform, av]
  linarith

structure Code (X ι : Type) where
  Ω : Type
  [fin : Fintype Ω]
  p : Dist Ω
  n : ℕ
  hn : 0 < n
  x : Fin n → Ω → X
  m : ι → ℕ
  hm : ∀ i, 0 < m i
  msg : ∀ i, Ω → Fin (m i)
  uniform : ∀ i, p.map (msg i) = Dist.unif (m i) (hm i)
  indep : ∀ i j, i ≠ j → (see (msg i)).cor (see (msg j)) p = 0
  indep3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ((see (msg i)) ⋈ (see (msg j))).cor (see (msg k)) p = 0

attribute [instance] Code.fin
variable {X ι : Type} [Fintype X]

abbrev Profile (ι : Type) := ι → ℝ × ℝ
abbrev rates (v : Profile ι) : ι → ℝ := fun i => (v i).1
abbrev cuts (v : Profile ι) : ι → ℝ := fun i => (v i).2
abbrev slack (v : Profile ι) : ι → ℝ := fun i => cuts v i - rates v i

namespace Code
variable (c : Code X ι) (W : ι → Sig X)

abbrev M (i : ι) := see (c.msg i)
abbrev Y (i : ι) := fun t => (W i).pull (c.x t)
abbrev obs (i : ι) := word (c.Y W i)
def rate (i : ι) : ℝ := Real.log (c.m i) / c.n
def err (i : ι) (d : (c.obs W i).Out → Fin (c.m i)) : ℝ :=
  ((c.obs W i).out c.p).E fun o => ((c.obs W i).post c.p o).E fun a =>
    if c.msg i a = d o then 0 else 1

def profile : Profile ι := fun i =>
  ((c.M i).cor (c.obs W i) c.p / c.n, bank (c.Y W i) c.p / c.n)

omit [Fintype X] in
theorem npos : (0 : ℝ) < c.n := by exact_mod_cast c.hn

omit [Fintype X] in
theorem fano_rate (i : ι) (d : (c.obs W i).Out → Fin (c.m i)) :
    (1 - c.err W i d) * c.rate i - 2 / c.n ≤ rates (c.profile W) i := by
  unfold rate
  rw [← mul_div_assoc, ← sub_div, mul_comm (1 - _)]
  exact div_le_div_of_nonneg_right (fano (c.hm i) _ c.p (c.uniform i) _ d) c.npos.le

omit [Fintype X] in
theorem bounds (i : ι) : 0 ≤ rates (c.profile W) i ∧ rates (c.profile W) i ≤
    cuts (c.profile W) i ∧ cuts (c.profile W) i ≤ Fintype.card (W i).Out := by
  refine ⟨div_nonneg (cor_nn _ _ _) c.npos.le,
    div_le_div_of_nonneg_right (low_cut _ _ _) c.npos.le, (div_le_iff₀ c.npos).mpr ?_⟩
  calc
    bank (c.Y W i) c.p ≤ ∑ _t : Fin c.n, (Fintype.card (W i).Out : ℝ) :=
      sum_le_sum fun _ _ => I_card _ _
    _ = _ := by simp [mul_comm]

end Code

variable [Fintype ι] (W : ι → Sig X)

/-- Rates approximable at arbitrarily large blocklength with vanishing
individual average error. For two or three users the independence
conditions on `Code` are exactly joint independence. -/
def Achievable (r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∀ ε : ℝ, 0 < ε → ∃ c : Code X ι, 1 / (c.n : ℝ) ≤ ε ∧
    ∀ i, r i - ε ≤ c.rate i ∧ ∃ d, c.err W i d ≤ ε

def Csum : ℝ := sSup ((fun r : ι → ℝ => ∑ i, r i) '' {r | Achievable W r})

def profiles : Set (Profile ι) := closure (Set.range fun c : Code X ι => c.profile W)

omit [Fintype X] [Fintype ι] in
theorem of_profiles {P : Profile ι → Prop} (hc : IsClosed {v | P v})
    (h : ∀ c : Code X ι, P (c.profile W)) {v} (hv : v ∈ profiles W) : P v :=
  closure_minimal (Set.range_subset_iff.mpr h) hc hv

omit [Fintype X] [Fintype ι] in
theorem profile_bounds {v : Profile ι} (hv : v ∈ profiles W) (i : ι) :
    0 ≤ rates v i ∧ rates v i ≤ cuts v i ∧ cuts v i ≤ Fintype.card (W i).Out := by
  revert hv
  apply of_profiles W (P := fun v => 0 ≤ rates v i ∧ rates v i ≤ cuts v i ∧
    cuts v i ≤ Fintype.card (W i).Out)
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const (by unfold rates; fun_prop)).inter
      ((isClosed_le (by unfold rates; fun_prop) (by unfold cuts; fun_prop)).inter
        (isClosed_le (by unfold cuts; fun_prop) continuous_const))
  · exact fun c => c.bounds W i

omit [Fintype X] [Fintype ι] in
theorem profiles_compact : IsCompact (profiles W) := by
  let u (i : ι) : ℝ := Fintype.card (W i).Out
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : Profile ι)) (b := fun i => (u i, u i))) isClosed_closure ?_
  intro v hv
  constructor
  · intro i; obtain ⟨a,b,_⟩ := profile_bounds W hv i; exact ⟨a, a.trans b⟩
  · intro i; obtain ⟨_,b,d⟩ := profile_bounds W hv i; exact ⟨b.trans d, d⟩

def envelope : Set (ι → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∃ v ∈ profiles W, ∀ i, r i ≤ rates v i}

omit [Fintype X] [Fintype ι] in
theorem envelope_compact : IsCompact (envelope W) := by
  let u (i : ι) : ℝ := Fintype.card (W i).Out
  let s := Set.Icc (0 : ι → ℝ) u ×ˢ profiles W
  let t : Set ((ι → ℝ) × Profile ι) := {z | ∀ i, z.1 i ≤ rates z.2 i}
  have ht : IsClosed t := by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by unfold rates; fun_prop)
  have h : envelope W = Prod.fst '' (s ∩ t) := by
    ext r
    constructor
    · rintro ⟨hr,v,hv,he⟩
      exact ⟨(r,v), ⟨⟨⟨hr, fun i => (he i).trans
        ((profile_bounds W hv i).2.1.trans (profile_bounds W hv i).2.2)⟩, hv⟩, he⟩, rfl⟩
    · rintro ⟨⟨r,v⟩,⟨⟨hr,hv⟩,he⟩,rfl⟩; exact ⟨hr.1,v,hv,he⟩
  rw [h]
  exact (((isCompact_Icc.prod (profiles_compact W)).inter_right ht).image continuous_fst)

omit [Fintype X] [Fintype ι] in
theorem achievable_envelope {r : ι → ℝ} (hr : Achievable W r) : r ∈ envelope W := by
  let f (ε : ℝ) (i : ι) := max 0 ((1-ε) * (r i - ε) - 2 * ε)
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ∈ envelope W := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with ε (hε : 0 < ε) (h1 : ε < 1)
    obtain ⟨c,hn,h⟩ := hr.2 ε hε
    refine ⟨fun _ => le_max_left _ _, c.profile W, subset_closure ⟨c,rfl⟩, fun i => ?_⟩
    obtain ⟨hi,d,hd⟩ := h i
    have hrate : 0 ≤ c.rate i := div_nonneg (Real.log_nonneg (by exact_mod_cast c.hm i)) c.npos.le
    apply max_le (c.bounds W i).1
    apply le_trans _ (c.fano_rate W i d)
    refine sub_le_sub ((mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h1.le)).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) hrate
    · rw [← mul_one (2 : ℝ), mul_div_assoc, mul_one]
      exact mul_le_mul_of_nonneg_left hn (by norm_num)
  have h := (envelope_compact W).isClosed.mem_of_tendsto
    (hf.continuousAt.continuousWithinAt (s := Set.Ioi 0)) he
  simpa [f, fun i => max_eq_right (hr.1 i)] using h

omit [Fintype X] in
theorem at_Csum (hp : 0 < Csum W) :
    ∃ v ∈ profiles W, Csum W ≤ ∑ i, rates v i := by
  let S := (fun r : ι → ℝ => ∑ i, r i) '' {r | Achievable W r}
  have ne : S.Nonempty := by
    by_contra! h
    have hz : Csum W = 0 := by change sSup S = 0; rw [h, Real.sSup_empty]
    linarith
  have hc := (envelope_compact W).image (show Continuous (fun r : ι → ℝ => ∑ i, r i) by fun_prop)
  have hs : S ⊆ _ := Set.image_mono (show {r | Achievable W r} ⊆ envelope W from
    fun _ => achievable_envelope W)
  have hb := hc.bddAbove.mono hs
  obtain ⟨r, ⟨_,v,hv,h⟩, e⟩ := closure_minimal hs hc.isClosed (csSup_mem_closure ne hb)
  exact ⟨v,hv, e.ge.trans (sum_le_sum fun i _ => h i)⟩

end Marton
