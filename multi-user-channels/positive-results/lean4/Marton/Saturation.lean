import Marton.Word

/-! Saturation on a fixed finite table. The wringing transcript is selected
by descent. We keep the row satellites correlated and pay their binning
cost directly; no approximation of their law in total variation is needed. -/

noncomputable section
open Finset
namespace Marton.Sig
variable {X Ω : Type} [Fintype X] [Fintype Ω] {n : ℕ}

open scoped Classical
abbrev label (A : Sig X) : Sig X := see (Set.rangeFactorization A.row)

theorem label_zero (A : Sig X) (x : Ω → X) (p : Dist Ω) :
    (A.label.pull x).av (A.pull x).I p = 0 :=
  see_av_zero (fun i => Set.rangeFactorization A.row (x i)) (A.pull x) p
    (fun _ _ h => congrArg Subtype.val h)

theorem label_self (A : Sig X) (x : Ω → X) (p : Dist Ω) :
    (A.label.pull x).av (A.label.pull x).I p = 0 :=
  see_av_self (fun i => Set.rangeFactorization A.row (x i)) p

private def raw (A : Sig X) (w : X → ℝ) : ℝ :=
  (∑ o, Real.negMulLog (∑ i, w i * A.row i o)) - ∑ i, w i * (A.row i).H

private theorem raw_cont (A : Sig X) : Continuous A.raw := by
  unfold raw; fun_prop

private theorem compact_probs (X : Type) [Fintype X] :
    IsCompact {w : X → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have h : IsClosed {w : X → ℝ | ∀ i, 0 ≤ w i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : X → ℝ)) (b := 1))
    (h.inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  exact fun w hw => ⟨hw.1, (Dist.mk w hw.1 hw.2).le_one⟩

theorem label_control (A : Sig X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Dist X, A.label.I p ≤ ε + K * A.I p := by
  let S := {w : X → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ∩ {w | ε ≤ A.label.raw w}
  have hc : IsCompact S := (compact_probs X).inter_right
    (isClosed_le continuous_const A.label.raw_cont)
  rcases S.eq_empty_or_nonempty with hs|hs
  · refine ⟨1, one_pos, fun p => ?_⟩
    have h : A.label.I p < ε := by
      by_contra! h
      have hm : p.mass ∈ S := ⟨⟨p.nn, p.total⟩, h⟩
      rw [hs] at hm; exact hm
    linarith [A.I_nn p]
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn hs A.raw_cont.continuousOn
  let q : Dist X := ⟨w, hw.1.1, hw.1.2⟩
  have hp : 0 < A.I q := by
    refine (A.I_nn q).lt_of_ne ?_
    intro he
    have hz : A.label.I q = 0 := by
      refine (I_zero _ _).mpr fun i hi j hj => ?_
      have e := (A.I_zero q).mp he.symm i hi j hj
      exact congrArg Dist.pure (Subtype.ext e)
    exact hε.not_ge (hz ▸ (show ε ≤ A.label.I q from hw.2))
  refine ⟨(Fintype.card A.label.Out + 1) / A.I q, by positivity, fun p => ?_⟩
  by_cases he : ε ≤ A.label.I p
  · have hm : A.I q ≤ A.I p := hmin (show p.mass ∈ S from ⟨⟨p.nn, p.total⟩, he⟩)
    have h := mul_le_mul_of_nonneg_left hm
      (show (0 : ℝ) ≤ (Fintype.card A.label.Out + 1) / A.I q by positivity)
    rw [div_mul_cancel₀ _ hp.ne'] at h
    linarith [A.label.I_card p]
  · exact le_add_of_le_of_nonneg (le_of_not_ge he) (mul_nonneg (by positivity) (A.I_nn p))

abbrev sites (A : Sig X) (x : Fin n → Ω → X) : Fin n → Sig Ω := fun i => A.pull (x i)

theorem label_word (A : Sig X) {ε K : ℝ} (hk : 0 ≤ K)
    (h : ∀ p : Dist X, A.label.I p ≤ ε + K * A.I p)
    (x : Fin n → Ω → X) (p : Dist Ω) :
    (word (A.label.sites x)).I p ≤ n * ε + K * (word (A.sites x)).I p := by
  induction n generalizing p with
  | zero => simp [word]
  | succ n ih =>
    let B := A.label.pull (x 0)
    let C := word (A.sites (Fin.tail x))
    have e := B.av_mono (ih (Fin.tail x)) p
    rw [av_add, av_const, av_mul] at e
    have a : B.I p ≤ ε + K * (A.pull (x 0)).I p := by
      simp only [B, pull_I]; exact h _
    have d := mul_le_mul_of_nonneg_left (av_dpi B (A.pull (x 0)) C p
      (A.label_zero _ _)) hk
    rw [word, word, chain, chain, Nat.cast_succ]
    change B.I p + B.av (word (A.label.sites (Fin.tail x))).I p ≤
      _ + K * ((A.pull (x 0)).I p + (A.pull (x 0)).av C.I p)
    dsimp only [C] at *
    linarith

theorem word_knows (Y : Fin n → Sig Ω) (h : ∀ i q, (Y i).av (Y i).I q = 0)
    (i : Fin n) (p : Dist Ω) : (word Y).av (Y i).I p = 0 := by
  induction n generalizing p with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [word, prod_av]
    refine le_antisymm ?_ (av_nn _ (av_nn _ (I_nn _)) _)
    cases i using Fin.cases with
    | zero => exact (av_av_le' _ _ _ _).trans_eq (h 0 p)
    | succ i => exact (av_av_le _ _ _ _).trans_eq (ih (Fin.tail Y) (fun j => h j.succ) i p)

theorem cor_replace (A B M : Sig Ω) (p : Dist Ω) :
    A.cor B p ≤ M.cor B p + M.av A.I p := by
  rw [cor_comm, cor_comm M]
  have h := M.av_mono (fun q => (cor_comm B A q).le.trans (cor_le A B q)) p
  rw [av_cor] at h
  unfold cor
  linarith [av_av_le M A B p]

theorem cor_indep (A B M N : Sig Ω) (p : Dist Ω) (h : M.cor N p = 0) :
    A.cor B p ≤ M.av A.I p + N.av B.I p := by
  linarith [cor_replace A B M p, cor_replace B M N p, cor_comm B M p, cor_comm N M p]

theorem wring_drop (A B a b : Sig Ω) (p : Dist Ω)
    (ha : A.av a.I p = 0) (hb : B.av b.I p = 0) :
    (a ⋈ b).av (A.cor B) p + a.cor b p ≤ A.cor B p := by
  have j (U V : Sig Ω) : (U ⋈ V).I p = U.I p + V.I p - U.cor V p := by
    rw [chain, cor_comm]; unfold cor; ring
  have e (U V F : Sig Ω) : U.cor V p - F.av (U.cor V) p =
      F.cor U p + F.cor V p - F.cor (U ⋈ V) p := by
    rw [funext (cor_comm U V), cor_comm F, cor_comm F, cor_comm F, av_cor]
    unfold cor; rw [chain, av_chain]; ring
  have l : a.I p ≤ (a ⋈ b).cor A p := by
    rw [cor, chain, av_chain, ha]
    linarith [av_av_le A a b p]
  have r : b.I p ≤ (a ⋈ b).cor B p := by
    rw [cor, funext (prod_I_comm a b), chain, av_chain, hb]
    linarith [av_av_le B b a p]
  linarith [e A B (a ⋈ b), cor_le (a ⋈ b) (A ⋈ B) p, j a b]

private theorem descend {α : Type*} (cost : α → ℝ) (nn : ∀ a, 0 ≤ cost a) (a : α) :
    ∃ b, cost b ≤ cost a ∧ ∀ c, cost b ≤ cost c + 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (cost a)
  induction n generalizing a with
  | zero => exact False.elim ((nn a).not_gt (by simpa using hn))
  | succ n ih =>
    by_cases h : ∀ c, cost a ≤ cost c + 1
    · exact ⟨a, le_rfl, h⟩
    push Not at h
    obtain ⟨c, hc⟩ := h
    rw [Nat.cast_succ] at hn
    obtain ⟨b, hb, h⟩ := ih c (by linarith)
    exact ⟨b, by linarith, h⟩

theorem wringing (Y Z : Fin n → Sig Ω) (p : Dist Ω)
    (hy : ∀ i q, (Y i).av (Y i).I q = 0) (hz : ∀ i q, (Z i).av (Z i).I q = 0)
    {D ε : ℝ} (he : 0 < ε) (hd : 0 < D)
    (hb : ∀ i, ((Y i) ⋈ (Z i)).I p + 1 ≤ D) :
    ∃ F : Sig Ω, F.I p ≤ D / ε * (word Y).cor (word Z) p ∧
      ∀ i, F.av ((Y i).cor (Z i)) p ≤ ε := by
  let R := (word Y).cor (word Z)
  let cost (F : Sig Ω) := F.I p + D / ε * F.av R p
  have hk := div_pos hd he
  have h (F : Sig Ω) : 0 ≤ F.av R p := F.av_nn (cor_nn _ _) _
  obtain ⟨F, hf, hm⟩ := descend cost
    (fun F => add_nonneg (I_nn _ _) (mul_nonneg hk.le (h F))) (nil Ω)
  refine ⟨F, ?_, fun i => ?_⟩
  · simp only [cost, nil_I, nil_av, zero_add] at hf
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hk.le (h F))) hf
  let C := Y i ⋈ Z i
  have step := hm (F ⋈ C)
  simp only [cost, chain F C, prod_av] at step
  have d := F.av_mono (fun q => wring_drop _ _ _ _ q (word_knows Y hy i q)
    (word_knows Z hz i q)) p
  rw [av_add] at d
  have h' : F.av C.I p + 1 ≤ D := by linarith [av_I_le F C p, show C.I p + 1 ≤ D from hb i]
  apply le_of_mul_le_mul_left _ hk
  rw [div_mul_cancel₀ _ he.ne']
  change F.av (C.av R) p + _ ≤ F.av R p at d
  linarith [mul_le_mul_of_nonneg_left d hk.le]

end Marton.Sig
