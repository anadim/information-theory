import Marton.Entropy
import Marton.Seven

/-! The pre-elimination seven-layer region in ordinary entropies.
The root is the selector of `C`, so `C.E` conditions on the root.
The equivalence below checks the change of variables used by `Seven.Rows`
in both directions, including the nonnegativity of the redundancies. -/

noncomputable section
namespace Marton.Seven
open Sig Finset
variable {X : Type} [Fintype X]

/-- Singleton, pair and root rates, then singleton and pair redundancies.
Pair index i always denotes the pair not containing i. -/
structure Split where
  r : Tri → ℝ
  s : Tri → ℝ
  t : ℝ
  b : Tri → ℝ
  d : Tri → ℝ

def Split.sum (R : Split) := (∑ i, (R.r i + R.s i)) + R.t

def gP (C : Law X) (i : Tri) := C.E fun c => (c.P i).H c.p
def gU (C : Law X) (i : Tri) :=
  C.E fun c => (c.P (i+1) ⋈ c.P (i+2)).av (c.U i).H c.p

/-- All subsets of each nonroot level for covering, then all downward
closed packing errors at i. Swapping j and k supplies the other incident
pair error. In the last row H(T) - H(T | Y) is written as I(T;Y). -/
def EntropyRows (C : Law X) (Y : Sig X) (R : Split) (i j k : Tri) : Prop :=
  gP C i - C.E (fun c => (c.P i).H c.p) ≤ R.d i ∧
  gP C i + gP C j - C.E (fun c => (c.P i ⋈ c.P j).H c.p) ≤ R.d i + R.d j ∧
  gP C i + gP C j + gP C k - C.E (fun c => (c.P i ⋈ c.P j ⋈ c.P k).H c.p) ≤
    R.d i + R.d j + R.d k ∧
  gU C i - C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i).H c.p) ≤ R.b i ∧
  gU C i + gU C j -
    C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i ⋈ c.U j).H c.p) ≤ R.b i + R.b j ∧
  gU C i + gU C j + gU C k -
    C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i ⋈ c.U j ⋈ c.U k).H c.p) ≤
    R.b i + R.b j + R.b k ∧
  R.r i + R.b i ≤ gU C i -
    C.E (fun c => (c.P j ⋈ c.P k ⋈ Y.pull c.x).av (c.U i).H c.p) ∧
  R.r i + R.b i + R.s j + R.d j ≤ gU C i + gP C j -
    C.E (fun c => (c.P k ⋈ Y.pull c.x).av (c.P j ⋈ c.U i).H c.p) ∧
  R.r i + R.b i + R.s j + R.d j + R.s k + R.d k ≤ gU C i + gP C j + gP C k -
    C.E (fun c => (Y.pull c.x).av (c.P j ⋈ c.P k ⋈ c.U i).H c.p) ∧
  R.t + R.r i + R.b i + R.s j + R.d j + R.s k + R.d k ≤
    C.info prior Y + gU C i + gP C j + gP C k -
      C.E (fun c => (Y.pull c.x).av (c.P j ⋈ c.P k ⋈ c.U i).H c.p)

def Feasible (W : Tri → Sig X) (C : Law X) (R : Split) : Prop :=
  (∀ i, 0 ≤ R.r i ∧ 0 ≤ R.s i) ∧ 0 ≤ R.t ∧ (∀ i, 0 ≤ R.b i ∧ 0 ≤ R.d i) ∧
  ∀ i j k, Order3 i j k → EntropyRows C (W i) R i j k

def entropySums (W : Tri → Sig X) : Set ℝ :=
  {m | ∃ (C : Law X) (R : Split), Feasible W C R ∧ m = R.sum}

/-- Subtract the conditional row noise of each variable as well as its
redundancy. Row noise need not vanish for a stochastic auxiliary. -/
def Split.ledger (R : Split) (C : Law X) : Ledger :=
  ⟨R.r, R.s, fun i => gU C i - R.b i - C.E (fun c => (c.U i).noise c.p),
    fun i => gP C i - R.d i - C.E (fun c => (c.P i).noise c.p)⟩

theorem entropyRows_iff (C : Law X) (Y : Sig X) (R : Split) (i j k : Tri) :
    EntropyRows C Y R i j k ↔ Rows C Y (R.ledger C) i j k ∧
      R.t ≤ root C Y + room C Y (R.ledger C) i j k := by
  simp only [EntropyRows, Rows, room, post, Split.ledger, Mix.info_eq, root,
    av_H, H_eq, prod_noise, Mix.E_add, and_assoc]
  repeat' first | apply and_congr | (constructor <;> intro h <;> linarith only [h])

theorem feasible_iff (W : Tri → Sig X) (C : Law X) (R : Split) :
    Feasible W C R ↔ Allowed W C (R.ledger C) R.t := by
  constructor
  · rintro ⟨hr,ht,_,h⟩
    have e (i j k : Tri) (o : Order3 i j k) := (entropyRows_iff _ _ _ _ _ _).mp (h i j k o)
    exact ⟨⟨hr,fun i j k o => (e i j k o).1⟩,ht,fun i j k o => (e i j k o).2⟩
  rintro ⟨⟨hr,h⟩,ht,hroot⟩
  have e (i j k : Tri) (o : Order3 i j k) :=
    (entropyRows_iff _ _ _ _ _ _).mpr ⟨h i j k o,hroot i j k o⟩
  refine ⟨hr,ht,fun i => ?_,e⟩
  have o : Order3 i (i+1) (i+2) := by
    exact (show ∀ a : Tri, Order3 a (a+1) (a+2) by unfold Order3; decide +kernel) i
  have rows := e _ _ _ o
  constructor
  · have hcond : C.E (fun c => (c.P (i+1) ⋈ c.P (i+2) ⋈ c.P i).av (c.U i).H c.p)
        ≤ gU C i := by
      apply C.mono; intro c
      rw [av_H,av_H,prod_av]
      exact add_le_add (av_av_le' _ _ _ _) le_rfl
    exact (sub_nonneg.mpr hcond).trans rows.2.2.2.1
  · simpa only [gP,sub_self] using rows.1

theorem sums_eq_entropy (W : Tri → Sig X) : sums W = entropySums W := by
  ext m
  constructor
  · rintro ⟨C,L,t,h,rfl⟩
    let R : Split := ⟨L.r,L.s,t,
      fun i => gU C i - L.h i - C.E (fun c => (c.U i).noise c.p),
      fun i => gP C i - L.g i - C.E (fun c => (c.P i).noise c.p)⟩
    have e : R.ledger C = L := by
      unfold Split.ledger
      dsimp only [R]
      congr 1 <;> funext i <;> ring
    refine ⟨C,R,(feasible_iff _ _ _).mpr ?_,rfl⟩
    rw [e]; exact h
  · rintro ⟨C,R,h,rfl⟩
    exact ⟨C,R.ledger C,R.t,(feasible_iff _ _ _).mp h,rfl⟩

end Marton.Seven
