import Marton.Entropy

/-! A joint-output DMBC, with block error defined as the probability
that *any* receiver errs. The operational region agrees with the one
computed from marginal channels even when the noises are coupled. -/

noncomputable section
namespace Marton
open Finset Sig

namespace Dist
variable {ι Ω Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Y]

def product (p : ι → Dist Ω) : Dist (ι → Ω) where
  mass z := ∏ i, p i (z i)
  nn z := prod_nonneg fun i _ => (p i).nn _
  total := by
    rw [← Fintype.prod_sum (fun i z => p i z)]
    simp [total]

theorem product_map (p : ι → Dist Ω) (f : Ω → Y) (g : (ι → Y) → ℝ) :
    (product fun i => (p i).map f).E g = (product p).E (fun z => g (f ∘ z)) := by
  classical
  have e (y : ι → Y) : (∏ i, (p i).map f (y i)) =
      ∑ z : ι → Ω, if y = f ∘ z then ∏ i, p i (z i) else 0 := by
    simp only [map,bind,E,pure,mul_ite,mul_one,mul_zero]
    rw [Fintype.prod_sum (fun i a => if y i = f a then p i a else 0)]
    apply sum_congr rfl; intro z _
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  simp only [E,product,e,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]; simp

end Dist

variable {X ι Ω : Type}

/-- The nested product used for `word` is just a finite output vector. -/
def Sig.vector (W : Sig X) : {n : ℕ} → (x : Fin n → Ω → X) →
    (word (fun t => W.pull (x t))).Out ≃ (Fin n → W.Out)
  | 0, _ => Equiv.ofUnique Unit _
  | _+1, x => ((Equiv.refl W.Out).prodCongr (W.vector (Fin.tail x))).trans
      (Fin.consEquiv fun _ => W.Out)

theorem Sig.word_mass (W : Sig X) {n : ℕ} (x : Fin n → Ω → X) (a : Ω)
    (z : (word fun t => W.pull (x t)).Out) :
    (word fun t => W.pull (x t)).row a z = ∏ t, W.row (x t a) (W.vector x z t) := by
  induction n with
  | zero =>
    cases z
    rw [Fintype.prod_empty]
    exact ite_eq_left rfl
  | succ n ih =>
    rcases z with ⟨b,z⟩
    rw [Fin.prod_univ_succ,vector]
    exact congrArg (W.row (x 0 a) b * ·) (ih (Fin.tail x) z)

namespace Code
variable (c : Code X ι)

theorem pair_mass {i j : ι} (h : i ≠ j) (a : Fin (c.m i)) (b : Fin (c.m j)) :
    (c.M i ⋈ c.M j).out c.p (a,b) = (c.m i : ℝ)⁻¹ * (c.m j : ℝ)⁻¹ := by
  rw [(cor_zero_iff _ _ _).mp (c.indep i j h)]
  change (c.p.map (c.msg i)) a * (c.p.map (c.msg j)) b = _
  rw [c.uniform i,c.uniform j]; rfl

theorem triple_mass {i j k : ι} (h : i ≠ j) (g : i ≠ k) (u : j ≠ k)
    (a : Fin (c.m i)) (b : Fin (c.m j)) (d : Fin (c.m k)) :
    (c.M i ⋈ c.M j ⋈ c.M k).out c.p ((a,b),d) =
      (c.m i : ℝ)⁻¹ * (c.m j : ℝ)⁻¹ * (c.m k : ℝ)⁻¹ := by
  rw [(cor_zero_iff _ _ _).mp (c.indep3 i j k h g u), c.pair_mass h]
  change _ * (c.p.map (c.msg k)) d = _
  rw [c.uniform k]; rfl

theorem err_word (W : ι → Sig X) (i : ι) (d : (Fin c.n → (W i).Out) → Fin (c.m i)) :
    c.err W i (d ∘ (W i).vector c.x) =
      c.p.E fun a => (Dist.product fun t => (W i).row (c.x t a)).E fun z =>
        if c.msg i a = d z then 0 else 1 := by
  simp only [err, Dist.E, mul_sum, ← mul_assoc, bayes]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply Fintype.sum_equiv ((W i).vector c.x)
  intro z
  rw [word_mass (W i) c.x a z]; rfl

end Code

variable [Fintype ι] [DecidableEq ι]

structure DMBC (X ι : Type) [Fintype ι] [DecidableEq ι] where
  Out : ι → Type
  [fin : ∀ i, Fintype (Out i)]
  row : X → Dist ((i : ι) → Out i)

attribute [instance] DMBC.fin

namespace DMBC
variable (B : DMBC X ι)

abbrev marginal (i : ι) : Sig X := ⟨B.Out i, fun x => (B.row x).map (· i)⟩

abbrev Decoders (c : Code X ι) := ∀ i, (Fin c.n → B.Out i) → Fin (c.m i)
def outputs (c : Code X ι) (a : c.Ω) := Dist.product fun t => B.row (c.x t a)

def anyError (c : Code X ι) (D : B.Decoders c) :=
  c.p.E fun a => (B.outputs c a).E fun z =>
    if ∀ i, c.msg i a = D i (fun t => z t i) then 0 else 1

theorem error_bounds (c : Code X ι) (D : B.Decoders c) :
    let err (i : ι) := c.err B.marginal i (D i ∘ (B.marginal i).vector c.x)
    (∀ i, err i ≤ B.anyError c D) ∧ B.anyError c D ≤ ∑ i, err i := by
  let good (a : c.Ω) (z : Fin c.n → (i : ι) → B.Out i) (i : ι) :=
    c.msg i a = D i (fun t => z t i)
  classical
  let loss (i : ι) (a : c.Ω) (z : Fin c.n → (i : ι) → B.Out i) : ℝ :=
    if good a z i then 0 else 1
  have e (i : ι) : c.err B.marginal i (D i ∘ (B.marginal i).vector c.x) =
      c.p.E fun a => (B.outputs c a).E (loss i a) := by
    rw [c.err_word B.marginal i (D i)]
    apply Dist.E_congr; intro a _
    exact Dist.product_map (fun t => B.row (c.x t a)) (fun y => y i)
      (fun z => if c.msg i a = D i z then 0 else 1)
  dsimp only
  simp_rw [e]
  constructor
  · intro i; apply c.p.E_mono; intro a; apply Dist.E_mono; intro z
    change loss i a z ≤ if ∀ j, good a z j then 0 else 1
    by_cases h : ∀ j, good a z j
    · simp [loss,h]
    · rw [ite_eq_right h]; unfold loss; split <;> norm_num
  rw [← Dist.E_sum c.p (fun i a => (B.outputs c a).E (loss i a))]
  apply c.p.E_mono; intro a
  rw [← Dist.E_sum (B.outputs c a) (fun i => loss i a)]
  apply Dist.E_mono; intro z
  have nn (i) (_ : i ∈ univ) : 0 ≤ loss i a z := by unfold loss; split <;> norm_num
  change (if ∀ i, good a z i then (0 : ℝ) else 1) ≤ _
  split
  · exact sum_nonneg nn
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    simpa only [loss,hi,↓reduceIte] using single_le_sum nn (mem_univ i)

/-- Operational achievability using the original joint rows and separate
decoders, with no recoupling or independence assumption on the noises. -/
def Achieves (r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∀ ε : ℝ, 0 < ε → ∃ c : Code X ι, 1 / (c.n : ℝ) ≤ ε ∧
    (∀ i, r i - ε ≤ c.rate i) ∧ ∃ D, B.anyError c D ≤ ε

def capacity := sSup ((fun r : ι → ℝ => ∑ i, r i) '' {r | B.Achieves r})

theorem achieves_iff (r : ι → ℝ) : B.Achieves r ↔ Achievable B.marginal r := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun ε he => ?_⟩
    obtain ⟨c,hn,hc,D,hD⟩ := h ε he
    exact ⟨c,hn,fun i => ⟨hc i,_,((B.error_bounds c D).1 i).trans hD⟩⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,fun ε he => ?_⟩
  let δ := ε / (Fintype.card ι + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ * (Fintype.card ι + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have le : δ ≤ ε := by linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  obtain ⟨c,hn,hc⟩ := h δ hd
  choose d hD using fun i => (hc i).2
  let D : B.Decoders c := fun i => d i ∘ ((B.marginal i).vector c.x).symm
  refine ⟨c,hn.trans le,fun i => (sub_le_sub_left le _).trans (hc i).1,D,
    (B.error_bounds c D).2.trans ?_⟩
  have e (i : ι) : D i ∘ (B.marginal i).vector c.x = d i := by
    funext z
    exact congrArg (d i) (((B.marginal i).vector c.x).symm_apply_apply z)
  simp_rw [e]
  have u := sum_le_sum (s := univ) fun i _ => hD i
  rw [sum_const,card_univ,nsmul_eq_mul] at u
  linarith

theorem capacity_eq : B.capacity = Csum B.marginal := by
  simp only [capacity,Csum,achieves_iff]

end DMBC
end Marton
