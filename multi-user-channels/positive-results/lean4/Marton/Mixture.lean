import Marton.Signal

/-! Finite selectors, allowing a different finite alphabet in every cell. -/

noncomputable section
open Finset
namespace Marton
namespace Dist
variable {X : Type} [Fintype X]

def unif (n : ℕ) (hn : 0 < n) : Dist (Fin n) where
  mass _ := (n : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [ne_of_gt hn]

theorem unif_E {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (unif n hn).E f = (∑ i, f i) / n := by
  rw [E, div_eq_inv_mul, mul_sum]; rfl

def coin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Dist Bool where
  mass b := if b then t else 1-t
  nn b := by split; exact ht.1; exact sub_nonneg.mpr ht.2
  total := by simp

theorem coin_E (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (coin t ht).E f = t * f true + (1-t) * f false := by simp [E, coin]

theorem I_bind {Y : Type} [Fintype Y] (p : Dist X) (f : X → Dist Y) (A : Sig Y) :
    p.E (fun i => A.I (f i)) ≤ A.I (p.bind f) := by
  have h : A.out (p.bind f) = p.bind (fun i => A.out (f i)) :=
    ext fun o => p.bind_E f (fun j => A.row j o)
  unfold Sig.I
  rw [E_sub, bind_E, h]
  exact sub_le_sub (p.bind_H _) le_rfl

end Dist

structure Mix (α : Type*) where
  Idx : Type
  [fin : Fintype Idx]
  w : Dist Idx
  draw : Idx → α

attribute [instance] Mix.fin

namespace Mix
variable {α β : Type*} {X : Type} [Fintype X]

def E (c : Mix α) (f : α → ℝ) : ℝ := c.w.E fun i => f (c.draw i)
def prior (c : Mix α) (x : α → Dist X) : Dist X := c.w.bind fun i => x (c.draw i)

theorem cut (c : Mix α) (x : α → Dist X) (A : Sig X) :
    c.E (fun a => A.I (x a)) ≤ A.I (c.prior x) := c.w.I_bind _ A

theorem mono (c : Mix α) {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : c.E f ≤ c.E g :=
  c.w.E_mono fun _ => h _

theorem nn (c : Mix α) {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ c.E f :=
  c.w.E_nonneg fun _ => h _

@[simp] theorem E_const (c : Mix α) (a : ℝ) : c.E (fun _ => a) = a := c.w.E_const _

theorem E_add (c : Mix α) (f g : α → ℝ) :
    c.E (fun i => f i + g i) = c.E f + c.E g := c.w.E_add _ _

theorem E_sub (c : Mix α) (f g : α → ℝ) :
    c.E (fun i => f i - g i) = c.E f - c.E g := c.w.E_sub _ _

def one (x : α) : Mix α := ⟨Unit, Dist.pure (), fun _ => x⟩

def bind {ι : Type} [Fintype ι] (p : Dist ι) (f : ι → Mix α) : Mix α :=
  { Idx := Σ i, (f i).Idx
    w :=
      { mass := fun ij => p ij.1 * (f ij.1).w ij.2
        nn := fun ij => mul_nonneg (p.nn _) ((f _).w.nn _)
        total := by
          rw [Fintype.sum_sigma, ← p.total]
          apply sum_congr rfl
          intro i _
          change (∑ y, p i * (f i).w y) = _
          rw [← mul_sum, (f i).w.total, mul_one] }
    draw := fun ij => (f ij.1).draw ij.2 }

@[simp] theorem one_E (x : α) (g : α → ℝ) : (one x).E g = g x :=
  (Dist.pure ()).E_const (g x)

theorem bind_E {ι : Type} [Fintype ι] (p : Dist ι) (f : ι → Mix α) (g : α → ℝ) :
    (bind p f).E g = p.E fun i => (f i).E g := by
  change (∑ ij : Σ i, (f i).Idx, p ij.1 * (f ij.1).w ij.2 * g ((f ij.1).draw ij.2)) = _
  rw [Fintype.sum_sigma]
  simp only [E, Dist.E, mul_sum, mul_assoc]

theorem bind_prior {ι : Type} [Fintype ι] (p : Dist ι) (f : ι → Mix α) (x : α → Dist X) :
    (bind p f).prior x = p.bind (fun i => (f i).prior x) :=
  Dist.ext fun j => bind_E p f (fun a => x a j)

def blend (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c d : Mix α) : Mix α :=
  bind (Dist.coin t ht) (fun b => if b then c else d)

theorem blend_E (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c d : Mix α) (g : α → ℝ) :
    (blend t ht c d).E g = t * c.E g + (1-t) * d.E g := by
  simp [blend, bind_E, Dist.coin_E]

theorem blend_cut (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c d : Mix α)
    (x : α → Dist X) (A : Sig X) :
    t * A.I (c.prior x) + (1-t) * A.I (d.prior x) ≤
      A.I ((blend t ht c d).prior x) := by
  rw [blend, bind_prior]
  simpa [Dist.coin_E] using (Dist.coin t ht).I_bind
    (fun b => (if b then c else d).prior x) A

def observe {Ω : Type} [Fintype Ω] (p : Dist Ω) (A : Sig Ω) (f : Dist Ω → α) : Mix α :=
  ⟨A.Out, A.out p, fun i => f (A.post p i)⟩

theorem observe_E {Ω : Type} [Fintype Ω] (p : Dist Ω) (A : Sig Ω) (f : Dist Ω → α)
    (g : α → ℝ) : (observe p A f).E g = A.av (fun q => g (f q)) p := rfl

theorem observe_prior {Ω : Type} [Fintype Ω] (p : Dist Ω) (A : Sig Ω) (f : Dist Ω → α)
    (x : α → Dist X) (u : Ω → X) (h : ∀ q, x (f q) = q.map u) :
    (observe p A f).prior x = p.map u := by
  apply Dist.ext; intro j
  change (observe p A f).E (fun a => x a j) = _
  rw [observe_E]
  simp only [h]
  exact A.av_E p fun i => Dist.pure (u i) j

end Mix
end Marton
