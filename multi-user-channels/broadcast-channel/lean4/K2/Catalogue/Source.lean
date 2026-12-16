module

public import K2.Catalogue.Action
public import K2.Catalogue.Sizes
public import K2.Catalogue.Scalar

@[expose] public section

/-! The choices in the verifier depend only on the source test and a gap
denominator. The routing and the action size occur only in the analysis. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue

open SubgroupTestValue (SubgroupTestData FiniteAction)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 800000

def width (T : SubgroupTestData) (η : ℕ) : ℕ :=
  max 65536 (max T.nGen (max (words (Fin T.nGen) (depth T)).card η))

theorem width_min (T : SubgroupTestData) (η : ℕ) : 65536 ≤ width T η := le_max_left _ _

theorem width_gen (T : SubgroupTestData) (η : ℕ) : Fintype.card (Fin T.nGen) ≤ width T η := by
  rw [Fintype.card_fin, width]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem width_words (T : SubgroupTestData) (η : ℕ) :
    (words (Fin T.nGen) (depth T)).card ≤ width T η :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem width_den (T : SubgroupTestData) (η : ℕ) : η ≤ width T η :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

structure Directory (G : Type) [Fintype G] (D s : ℕ) where
  A : Coeffs G D s
  θ : Targets G D s
  good : Good (blockDot (scale s)) A θ ((3*scale s)^3)

abbrev SourceBook (T : SubgroupTestData) (η : ℕ) := Directory (Fin T.nGen) (depth T) (width T η)

theorem source_exists (T : SubgroupTestData) (η : ℕ) : Nonempty (SourceBook T η) := by
  obtain ⟨A,θ,h⟩ := concrete_catalogue (width_min T η) (width_gen T η) (width_words T η)
  exact ⟨A,θ,h⟩

def Directory.table {G : Type} [Fintype G] {D s : ℕ} (C : Directory G D s) :
    PortTest (Codes G D s) (Half (Block (scale s))) :=
  (physical (blockDot (scale s))).scalar (chart C.A) C.θ

def exponent (g s : ℕ) : ℕ := 4 * scale s * g + (g+1)

def u (g s : ℕ) : ℚ := ((2:ℚ) ^ exponent g s)⁻¹

theorem u_pos (g s : ℕ) : 0 < u g s := by unfold u; positivity

theorem benchmark_eq {s : ℕ} (hs : 65536 ≤ s) (g : ℕ) :
    benchmark (price (Extension (scale s)) (Secret (scale s))) g = (u g s : ℝ) := by
  rw [benchmark, concrete_price (scale_large hs), inv_pow, ← pow_mul, u, Rat.cast_inv,
    Rat.cast_pow, Rat.cast_ofNat, exponent, pow_add (2:ℝ) (4*scale s*g), mul_inv, div_eq_mul_inv]
  rw [show 2 * scale s * (2*g) = 4 * scale s * g by ring]

theorem port_large {s : ℕ} (hs : 65536 ≤ s) : 2 ≤ Fintype.card (Port (Block (scale s))) := by
  have hr := scale_large hs
  rw [port_card, block_rank hr]
  exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide)
    (show 0 < 4 * (3*scale s)^4 by positivity))

def PortTest.honestValue {G V C H : Type} [Fintype G] [Fintype V] [Fintype C] [Fintype H]
    {D : ℕ} (M : PortTest (Label G C D) H) (P : G → Equiv.Perm V)
    (test : (↥(words G D) → Prop) → Prop) := avg (M.honestPay P test)

theorem Directory.honest_lower {G V : Type} [Fintype G] [Fintype V] {D s : ℕ}
    (C : Directory G D s) (P : G → Equiv.Perm V) (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hw : (words G D).card ≤ s)
    (hy : ∀ i, test (fun w => path P w.val i = i)) :
    (u (Fintype.card G) s : ℝ)^Fintype.card V ≤ C.table.honestValue P test := by
  rw [← benchmark_eq hs]
  exact honest_benchmark (H := Half (Block (scale s))) (physical (blockDot (scale s)))
    (chart C.A) C.θ P test hy (palette_large hs hw) (port_large hs)

theorem source_honest {T : SubgroupTestData} {η : ℕ} (C : SourceBook T η)
    (σ : FiniteAction T.nGen)
    (hy : ∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) :
    (u T.nGen (width T η) : ℝ)^σ.N ≤ C.table.honestValue σ.σ (accepts T) := by
  have h := C.honest_lower σ.σ (accepts T) (width_min T η) (width_words T η)
    (fun i => (accepts_iff T σ i).mpr (fun c hc h => hy c hc h i))
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

def legalProbability {G V : Type} [Fintype G] [Fintype V] (C : Type) [Fintype C] {D : ℕ}
    (P : G → Equiv.Perm V) (J : Finset (G × V)) (test : (↥(words G D) → Prop) → Prop) : ℝ :=
  ((univ.filter fun z : V → C => (eligible P J test z).Nonempty).card : ℝ) / Fintype.card (V → C)

theorem source_no (T : SubgroupTestData) {η : ℕ} (hw : 0 < T.totalWeight) (hη : 0 < η)
    (σ : FiniteAction T.nGen) (hgap : 1 / (η:ℝ) ≤ 1 - T.value σ)
    (J : Finset (Fin T.nGen × Fin σ.N))
    (hJ : (T.nGen * σ.N - J.card) * (width T η)^10 ≤ 2 * T.nGen * σ.N) :
    legalProbability (Palette (width T η)) σ.σ J (accepts T) ≤
      (2:ℝ) ^ (-((bits (width T η):ℝ) * σ.N / (5 * (width T η:ℝ)^2))) := by
  have hs := width_min T η
  have hn : 0 < Fintype.card (Fin σ.N) := by rw [Fintype.card_fin]; exact σ.N_pos
  have h := no_probability σ.σ J (accepts T) (C := Palette (width T η))
    (Fintype.card_fin _) (by omega : 2 ≤ width T η) (width_gen T η) (width_words T η) hn
    (bits_bound hs) (by simpa only [Fintype.card_fin] using hJ)
    (action_rejected T σ hw hη (width_den T η) hgap)
  rw [Fintype.card_fin] at h
  exact h

#print axioms source_exists
#print axioms source_honest
#print axioms source_no

end K2.Catalogue
