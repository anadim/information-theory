module
public import K2.MainTheorem
@[expose] public section
namespace Row11
open K2
/-- Two-receiver noisy index coding over a DM broadcast table `I.1`: receiver `Y` wants `m₁`
and may use `m₂` iff `I.2.1`; receiver `Z` wants `m₂` and may use `m₁` iff `I.2.2`. -/
abbrev NIC := RationalDMBC × Bool × Bool
structure NICode (I : NIC) (n A B : ℕ) where
  enc : Fin A → Fin B → (Fin n → Fin I.1.a)
  decY : (Fin n → Fin I.1.b) → Fin B → Fin A
  decZ : (Fin n → Fin I.1.c) → Fin A → Fin B
  noSideY : I.2.1 = false → ∀ y b b', decY y b = decY y b'
  noSideZ : I.2.2 = false → ∀ z a a', decZ z a = decZ z a'
/-- Decoders specialised to the side information actually present for `(m₁, m₂)`. -/
def NICode.spec {I : NIC} {n A B : ℕ} (C : NICode I n A B) (m₁ : Fin A) (m₂ : Fin B) :
    Code I.1 n A B := ⟨C.enc, fun y => C.decY y m₂, fun z => C.decZ z m₁⟩
noncomputable def NICode.avgJointError {I : NIC} {n A B : ℕ} (C : NICode I n A B) : ℝ :=
  1 - ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, (C.spec m₁ m₂).jointSuccessProb m₁ m₂
def InRegion (I : NIC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
    ∃ (A B : ℕ) (C : NICode I n A B), 0 < A ∧ 0 < B ∧ R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
      R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧ C.avgJointError ≤ ε
noncomputable def NICSumCapacity (I : NIC) : ℝ :=
  sSup {s : ℝ | ∃ R : ℝ × ℝ, InRegion I R ∧ s = R.1 + R.2}
/-- Empty side information is exactly the private-message broadcast channel. -/
theorem inRegion_empty (W : RationalDMBC) (R : ℝ × ℝ) :
    InRegion (W, false, false) R ↔ InCapacityRegion W R := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun ε _ => exists_congr fun N =>
    forall₃_congr fun n _ _ => ⟨?_, ?_⟩))
  · rintro ⟨A, B, C, hA, hB, h1, h2, he⟩
    let D : Code W n A B := ⟨C.enc, fun y => C.decY y ⟨0, hB⟩, fun z => C.decZ z ⟨0, hA⟩⟩
    have hs : ∀ m₁ m₂, C.spec m₁ m₂ = D := fun m₁ m₂ => by
      simp only [NICode.spec, D, Code.mk.injEq, true_and]
      exact ⟨funext fun y => C.noSideY rfl y _ _, funext fun z => C.noSideZ rfl z _ _⟩
    refine ⟨A, B, D, hA, hB, h1, h2, ?_⟩
    simpa only [NICode.avgJointError, hs, Code.avgJointError, Code.avgJointSuccess] using he
  · rintro ⟨A, B, D, hA, hB, h1, h2, he⟩
    exact ⟨A, B, ⟨D.enc, fun y _ => D.decY y, fun z _ => D.decZ z, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩, hA, hB, h1, h2, he⟩
theorem sumCapacity_empty (W : RationalDMBC) :
    NICSumCapacity (W, false, false) = SumCapacity W := by
  simp only [NICSumCapacity, SumCapacity, inRegion_empty]
/-- Row 11 (noisy index coding half): no computable fixed-accuracy sum-capacity estimator. -/
theorem nic_sum_capacity_uncomputable (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : NIC → RatRep, Computable f ∧ ∀ I, |(f I).toReal - NICSumCapacity I| ≤ ε := by
  rintro ⟨f, hf, h⟩
  exact K2_sum_capacity_uncomputable ε hε ⟨fun W => f (W, false, false),
    hf.comp (Computable.id.pair (Computable.const _)), fun W => by
      simpa only [sumCapacity_empty] using h (W, false, false)⟩
end Row11
end
