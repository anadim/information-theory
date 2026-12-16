module

public import K2.Catalogue.Colour
public import K2.Catalogue.Shear

@[expose] public section

/-! Instantiation at the printed sizes. `r` denotes the paper's `L` and the
field degree is `3*r`. The same coordinate space has two scalar structures. -/

open Finset Module
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

def bits (s : ℕ) := 2^(s^100)
def scale (s : ℕ) := 2^(2*s^100)
abbrev Palette (s : ℕ) := Fin (2^bits s)
abbrev Secret (r : ℕ) := Fin (2^r)
abbrev Extension (r : ℕ) := GaloisField 2 (3*r)
abbrev Block (r : ℕ) := Fin ((3*r)^3) → Extension r

scoped instance extensionFintype (r : ℕ) : Fintype (Extension r) := Fintype.ofFinite _

theorem scale_sq (s : ℕ) : scale s = bits s ^ 2 := by
  rw [scale, bits, mul_comm, pow_mul]

theorem bits_bound {s : ℕ} (hs : 65536 ≤ s) : 20 * s^2 * (1+s) ≤ bits s := by
  have h : 20*(1+s) ≤ s^2 := by nlinarith
  calc
    _ = s^2 * (20 * (1+s)) := by ring
    _ ≤ s^2 * s^2 := Nat.mul_le_mul_left _ h
    _ = s^4 := by ring
    _ ≤ (2^s)^4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul, bits]
      exact Nat.pow_le_pow_right (by decide) ((show s*4 ≤ s^2 by nlinarith).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 100)))

theorem bits_large {s : ℕ} (hs : 65536 ≤ s) : 4*s ≤ bits s := by
  apply le_trans _ (bits_bound hs)
  have h := Nat.mul_le_mul_left (20*s^2) (show 1 ≤ 1+s by omega)
  nlinarith

theorem scale_large {s : ℕ} (hs : 65536 ≤ s) : 2 ≤ scale s := by
  rw [scale_sq]
  have h := bits_large hs
  nlinarith

theorem palette_large {s w : ℕ} (hs : 65536 ≤ s) (hw : w ≤ s) :
    4*w ≤ Fintype.card (Palette s) := by
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left 4 hw).trans ((bits_large hs).trans Nat.lt_two_pow_self.le)

theorem field_card {r : ℕ} (hr : 2 ≤ r) : Fintype.card (Extension r) = 2^(3*r) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (3*r) (by omega)

theorem field_cube {r : ℕ} (hr : 2 ≤ r) : Fintype.card (Extension r) = Fintype.card (Secret r)^3 := by
  rw [field_card hr, Fintype.card_fin, ← pow_mul, mul_comm]

theorem secret_large {r : ℕ} (hr : 2 ≤ r) : 2 ≤ Fintype.card (Secret r) := by
  rw [Fintype.card_fin]
  exact hr.trans Nat.lt_two_pow_self.le

theorem block_rank {r : ℕ} (hr : 2 ≤ r) : finrank F (Block r) = (3*r)^4 := by
  apply Nat.pow_right_injective (by decide : 1 < 2)
  change 2 ^ finrank F (Block r) = 2 ^ ((3*r)^4)
  rw [← binary_card (E := Block r), Fintype.card_fun, Fintype.card_fin, field_card hr, ← pow_mul]
  ring_nf

theorem full_card {r : ℕ} (hr : 2 ≤ r) : Fintype.card (Port (Block r)) = (2^(2*(3*r)^4))^2 := by
  rw [port_card, block_rank hr, ← pow_mul]
  ring_nf

theorem concrete_price {r : ℕ} (hr : 2 ≤ r) :
    price (Extension r) (Secret r) = ((2:ℝ)^(2*r))⁻¹ := by
  rw [price_cube (field_cube hr), Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    mul_comm r]

section Counting
variable {G C J : Type} [Fintype G] [Fintype C] [Fintype J] {D b s r : ℕ}

theorem label_count (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s)
    (hc : Fintype.card C = 2^b) (hb : 0 < b) :
    Fintype.card (Label G C D) ≤ 2^(3*s*b) := by
  have hshort : (short G D).card ≤ s := (card_filter_le _ _).trans hw
  have hg' : Fintype.card G ≤ 2^(s*b) :=
    hg.trans ((Nat.le_mul_of_pos_right _ hb).trans Nat.lt_two_pow_self.le)
  have hfun : Fintype.card (↥(short G D) → C) ≤ 2^(s*b) := by
    rw [Fintype.card_fun, Fintype.card_coe, hc, ← pow_mul, mul_comm b]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hshort)
  rw [Fintype.card_prod, Fintype.card_prod]
  apply (Nat.mul_le_mul hg' (Nat.mul_le_mul hfun hfun)).trans_eq
  rw [← pow_add, ← pow_add]
  ring_nf

theorem index_count (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s)
    (hc : Fintype.card C = 2^b) (ht : Fintype.card J = 2^r)
    (hs : 2 ≤ s) (hb : 4*s ≤ b) (hr : r = b^2) :
    Fintype.card (Index (Label G C D) J) ≤ 2^(2*r) := by
  rw [Fintype.card_prod _ (J × Bool), Fintype.card_prod J Bool, ht, Fintype.card_bool]
  apply (Nat.mul_le_mul_right _ (label_count hg hw hc (by omega))).trans
  rw [← pow_succ, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_right b hb
  have h' : 1 ≤ s*b := Nat.mul_pos (by omega) (by omega)
  nlinarith

end Counting

abbrev Codes (G : Type) [Fintype G] (D s : ℕ) := Label G (Palette s) D
abbrev Coeffs (G : Type) [Fintype G] (D s : ℕ) :=
  Index (Codes G D s) (Secret (scale s)) → Tensor (Block (scale s))
abbrev Targets (G : Type) [Fintype G] (D s : ℕ) :=
  Codes G D s → Secret (scale s) → Target (Extension (scale s))

def blockDot (r : ℕ) : Pairing (Extension r) (Block r) := dot (Extension r) ((3*r)^3)

theorem concrete_catalogue {G : Type} [Fintype G] {D s : ℕ} (hs : 65536 ≤ s)
    (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s) :
    ∃ (A : Coeffs G D s) (θ : Targets G D s),
      Good (blockDot (scale s)) A θ ((3*scale s)^3) := by
  have hr := scale_large hs
  apply exists_catalogue _ hr (block_rank hr) (field_cube hr) (secret_large hr)
  exact index_count hg hw (Fintype.card_fin _) (Fintype.card_fin _) (by omega)
    (bits_large hs) (scale_sq s)

#print axioms concrete_catalogue

end K2.Catalogue
