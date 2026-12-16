module

public import K2.ZPCtoFA
public import IC.FourColor
public import IC.Registry
public import IC.Defs
public import ExtraChannels.SourceCoding3Budget
public import Relay.ClockAndReplication

/-!
# Three separate encoders with joint distortion

A rational law is given by a finite deck of equiprobable tickets. Equal observation
triples on different tickets add their masses. The distortion is a function of
the observations, not of the ticket. Neither the encoders nor the decoder get
the ticket number.
-/

@[expose] public section

namespace ExtraChannels

open Finset
open scoped Classical BigOperators
noncomputable section

structure DistSource3 where
  Ω : Type
  S₁ : Type
  S₂ : Type
  S₃ : Type
  Out : Type
  [samples : Fintype Ω]
  [inhabitedSamples : Nonempty Ω]
  [finite₁ : Finite S₁]
  [finite₂ : Finite S₂]
  [finite₃ : Finite S₃]
  [finiteOut : Finite Out]
  obs₁ : Ω → S₁
  obs₂ : Ω → S₂
  obs₃ : Ω → S₃
  d : S₁ → S₂ → S₃ → Out → ℚ
  nonneg : ∀ x y z o, 0 ≤ d x y z o

namespace DistSource3

attribute [instance] samples inhabitedSamples finite₁ finite₂ finite₃ finiteOut

variable (W : DistSource3)

def loss (x : W.Ω) (y : W.Out) : ℚ :=
  W.d (W.obs₁ x) (W.obs₂ x) (W.obs₃ x) y

theorem bounded : ∃ D : ℚ, ∀ a b c y, W.d a b c y ≤ D := by
  let f (p : W.S₁ × W.S₂ × W.S₃ × W.Out) := W.d p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨D, h⟩ := (Set.finite_range f).bddAbove
  exact ⟨D, fun a b c y => h ⟨(a,b,c,y),rfl⟩⟩

/-- The probability of a triple is its multiplicity divided by the deck size. -/
def mass (a : W.S₁) (b : W.S₂) (c : W.S₃) : ℚ :=
  (#{x | W.obs₁ x = a ∧ W.obs₂ x = b ∧ W.obs₃ x = c} : ℚ) / Fintype.card W.Ω

/-- One row per ticket: the three symbol numbers and all rational losses,
in a common order of reproduction symbols. -/
abbrev Raw := List ((ℕ × ℕ × ℕ) × List (ℕ × ℕ))

def Presents (t : Raw) : Prop :=
  ∃ (a : W.S₁ → ℕ) (b : W.S₂ → ℕ) (c : W.S₃ → ℕ)
    (xs : List W.Ω) (ys : List W.Out),
    Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
    xs.Nodup ∧ (∀ x, x ∈ xs) ∧ ys.Nodup ∧ (∀ y, y ∈ ys) ∧
    t = xs.map fun x => ((a (W.obs₁ x), b (W.obs₂ x), c (W.obs₃ x)),
      ys.map fun y => ((W.loss x y).num.natAbs, (W.loss x y).den))

structure Code (n : ℕ) (I J K : Type) where
  enc₁ : (Fin n → W.S₁) → I
  enc₂ : (Fin n → W.S₂) → J
  enc₃ : (Fin n → W.S₃) → K
  dec : I → J → K → Fin n → W.Out

variable {W} {n : ℕ} {I J K : Type}

namespace Code

variable (C : Code W n I J K)

def reconstruct (x : Fin n → W.Ω) : Fin n → W.Out :=
  C.dec (C.enc₁ (W.obs₁ ∘ x)) (C.enc₂ (W.obs₂ ∘ x)) (C.enc₃ (W.obs₃ ∘ x))

def ZeroDistortion : Prop :=
  ∀ x i, W.loss (x i) (C.reconstruct x i) = 0

def distortion : ℝ :=
  𝔼 x : Fin n → W.Ω, 𝔼 i, (W.loss (x i) (C.reconstruct x i) : ℝ)

theorem distortion_eq_zero (h : C.ZeroDistortion) : C.distortion = 0 := by
  unfold ZeroDistortion at h
  simp [distortion, h]

end Code

abbrev bits (A : Type) [Fintype A] : ℝ := SC3.width A

variable (W)

/-- Arbitrarily long block codes, with slack on both rate and expected
per-letter distortion. The three message alphabet sizes are unrestricted. -/
def Achievable (D R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (n : ℕ) (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K)
      (C : W.Code n I J K), N ≤ n ∧ 0 < n ∧
      bits I + bits J + bits K ≤ n * (R + ε) ∧ C.distortion ≤ D + ε

def minSumRate (D : ℝ) : ℝ := sInf {R | W.Achievable D R}

def zeroRates : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ (n : ℕ) (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K)
    (C : W.Code n I J K), 0 < n ∧ bits I + bits J + bits K ≤ n * R ∧ C.ZeroDistortion}

def zeroSumRate : ℝ := sInf W.zeroRates

theorem minSumRate_le {D R : ℝ} (h : W.Achievable D R) : W.minSumRate D ≤ R :=
  csInf_le ⟨0, fun _ hr => hr.1⟩ h

/-- A fair shared bit, observed separately at terminals 1 and 3. The middle
terminal sees only a constant. -/
def sharedBit : DistSource3 where
  Ω := Bool
  S₁ := Bool
  S₂ := Unit
  S₃ := Bool
  Out := Bool
  obs₁ := id
  obs₂ := fun _ => ()
  obs₃ := id
  d x _ _ y := if x = y then 0 else 1
  nonneg := by intros; split <;> norm_num

theorem sharedBit_exact (n : ℕ) :
    ∃ C : sharedBit.Code n (Fin n → Bool) Unit Unit,
      C.ZeroDistortion ∧ C.distortion = 0 ∧
      bits (Fin n → Bool) + bits Unit + bits Unit = n := by
  let C : sharedBit.Code n (Fin n → Bool) Unit Unit :=
    ⟨id, fun _ => (), fun _ => (), fun x _ _ => x⟩
  have h : C.ZeroDistortion := by
    intro x i
    simp [loss, sharedBit, Code.reconstruct, C]
    rfl
  refine ⟨C, h, C.distortion_eq_zero h, ?_⟩
  have hb : bits (Fin n → Bool) = n :=
    Relay.Budget.log_card_pow (by simp)
  simp [hb, show bits Unit = 0 by simp [bits, SC3.width]]

theorem sharedBit_achievable : sharedBit.Achievable 0 1 := by
  refine ⟨by norm_num, fun ε hε N => ?_⟩
  obtain ⟨C, _, hd, hr⟩ := sharedBit_exact (N + 1)
  refine ⟨N + 1, _, _, _, inferInstance, inferInstance, inferInstance, C,
    Nat.le_succ _, Nat.succ_pos _, ?_, by simpa [hd] using hε.le⟩
  rw [hr, mul_add, mul_one]
  exact le_add_of_nonneg_right (by positivity)

end DistSource3

#print axioms DistSource3.sharedBit_exact
#print axioms DistSource3.sharedBit_achievable

end
end ExtraChannels
