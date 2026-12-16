import BdcUpper.BulkNat

namespace BdcUpper
open Bulk

structure BulkInput where
  width : Nat
  digits : Nat
  limit : Nat
  offset : Int

def BulkInput.radix (s : BulkInput) : Nat := 2^s.width
def BulkInput.start (s : BulkInput) (i : Nat) : Int := s.offset + (digit s.radix s.digits i : Nat)
def BulkInput.finish (s : BulkInput) (den len value i : Nat) : Int :=
  (den : ℤ)^len * s.offset + (digit s.radix value i : Nat)

theorem WindowData.vector_bound_nat {k S : Nat} (D : WindowData (2*2^k) S)
    (shift : ∀ a i, (D.obs.put a i).val = (if a then 2^k else 0)+i.val/2)
    (w : List Bool) (v : Vector Int (2*2^k)) (f : Nat → Nat) (off : Int)
    (start : ∀ i, v.get i ≤ off + (f i.val : Int)) (i : Fin (2*2^k)) :
    (D.run w v).get i ≤ (D.grid.den : Int)^w.length*off +
      (forwards D.grid.drop D.grid.keep (2^k) w f i.val : Nat) := by
  induction w generalizing v f off with
  | nil => simpa [WindowData.run, forwards] using start i
  | cons a w ih =>
    have hs (j : Fin (2*2^k)) : (D.step a v).get j ≤ (D.grid.den : Int)*off +
        (rawStep D.grid.drop D.grid.keep (2^k) a f j.val : Nat) := by
      change (Vector.ofFn (fun t => (D.grid.drop : ℤ) * v.get t +
        (D.grid.keep : ℤ)*v.get (D.obs.put a t)))[j.val] ≤ _
      rw [Vector.getElem_ofFn]
      have h := add_le_add (mul_le_mul_of_nonneg_left (start j) (Int.natCast_nonneg D.grid.drop))
        (mul_le_mul_of_nonneg_left (start (D.obs.put a j)) (Int.natCast_nonneg D.grid.keep))
      rw [shift] at h
      unfold rawStep
      push_cast
      linarith only [h]
    simpa only [WindowData.run, List.length_cons, pow_succ, mul_assoc, forwards] using
      ih (D.step a v) (rawStep D.grid.drop D.grid.keep (2^k) a f) ((D.grid.den : Int)*off) hs

theorem WindowData.bulk_bound {k S : Nat} (D : WindowData (2*2^k) S)
    (shift : ∀ a i, (D.obs.put a i).val = (if a then 2^k else 0)+i.val/2)
    (w : List Bool) (v : Vector Int (2*2^k)) (s : BulkInput) (value : Nat)
    (start : ∀ i, v.get i ≤ s.start i.val)
    (hi : ∀ i : Fin (2*2^k), digit s.radix s.digits i.val ≤ s.limit)
    (size : s.digits < s.radix^(2*2^k))
    (fit : D.grid.den^w.length*s.limit < s.radix)
    (value_ok : calculate s.radix k D.grid.drop D.grid.keep w s.digits = value)
    (i : Fin (2*2^k)) :
    (D.run w v).get i ≤ s.finish D.grid.den w.length value i.val := by
  have hr : 0 < s.radix := pow_pos (by decide : 0 < 2) _
  let f := digit s.radix s.digits
  have hf (j : Nat) (hj : j < 2*2^k) : f j ≤ s.limit := hi ⟨j,hj⟩
  obtain ⟨hc,hb⟩ := calc_enc s.radix k D.grid.drop D.grid.keep s.limit hr D.grid.den_pos w f hf fit
  have henc : enc s.radix (2*2^k) f = s.digits :=
    (enc_digits ..).trans (Nat.mod_eq_of_lt size)
  rw [henc, value_ok] at hc
  have val := digit_enc s.radix (2*2^k) hr _ (fun j hj => (hb j hj).trans_lt fit) i.val i.isLt
  rw [← hc] at val
  unfold BulkInput.finish
  rw [val]
  exact D.vector_bound_nat shift w v f s.offset start i

theorem TailIntData.row_of_bulk {k S : Nat} {W : Type*} (D : TailIntData (2*2^k) S W)
    (shift : ∀ a i, (D.base.obs.put a i).val = (if a then 2^k else 0)+i.val/2)
    (w : W) (b : Bool) (c p : BulkInput) (cv pv : Nat)
    (h₀ : ∀ i, D.base.coeff (D.raw w) b i ≤ c.start i.val)
    (h₁ : ∀ i, (D.h (D.next w b)).get i ≤ p.start i.val)
    (lim₀ : ∀ i : Fin (2*2^k), digit c.radix c.digits i.val ≤ c.limit)
    (lim₁ : ∀ i : Fin (2*2^k), digit p.radix p.digits i.val ≤ p.limit)
    (sizes : c.digits < c.radix^(2*2^k) ∧ p.digits < p.radix^(2*2^k))
    (fits : D.base.grid.den^(D.raw w).length*c.limit < c.radix ∧
      D.base.grid.den^(D.exitWord w b).length*p.limit < p.radix)
    (images : calculate c.radix k D.base.grid.drop D.base.grid.keep (D.raw w) c.digits = cv ∧
      calculate p.radix k D.base.grid.drop D.base.grid.keep (D.exitWord w b) p.digits = pv)
    (final : ∀ i : Fin (2*2^k), c.finish D.base.grid.den (D.raw w).length cv i.val *
      (D.base.grid.den : ℤ)^(D.exitWord w b).length +
      p.finish D.base.grid.den (D.exitWord w b).length pv i.val * (D.base.grid.den : ℤ)^((D.raw w).length+1) ≤
      (D.base.target + (D.h w).get i) *
        ((D.base.grid.den : ℤ)^((D.raw w).length+1) * (D.base.grid.den : ℤ)^(D.exitWord w b).length)) :
    D.row w b := by
  intro i
  let dc : ℚ := (D.base.grid.den : ℚ)^((D.raw w).length+1)
  let dp : ℚ := (D.base.grid.den : ℚ)^(D.exitWord w b).length
  have hd : (0 : ℚ) < D.base.grid.den := Nat.cast_pos.mpr D.base.grid.den_pos
  have hcpos : 0 < dc := pow_pos hd _
  have hppos : 0 < dp := pow_pos hd _
  have start (j : Fin (2*2^k)) : (Vector.ofFn (D.base.coeff (D.raw w) b)).get j ≤ c.start j.val := by
    change (Vector.ofFn (D.base.coeff (D.raw w) b))[j.val] ≤ _
    simpa only [Vector.getElem_ofFn] using h₀ j
  have cost : ((D.costs w b).get i : ℚ) ≤ (c.finish D.base.grid.den (D.raw w).length cv i.val : ℤ) := by
    exact_mod_cast D.base.bulk_bound shift _ _ c cv start lim₀ sizes.1 fits.1 images.1 i
  have pot : ((D.potentials w b).get i : ℚ) ≤ (p.finish D.base.grid.den (D.exitWord w b).length pv i.val : ℤ) := by
    exact_mod_cast D.base.bulk_bound shift _ _ p pv h₁ lim₁ sizes.2 fits.2 images.2 i
  have fin : (c.finish D.base.grid.den (D.raw w).length cv i.val : ℚ) * dp +
      (p.finish D.base.grid.den (D.exitWord w b).length pv i.val : ℚ)*dc ≤
      ((D.base.target : ℚ) + ((D.h w).get i : ℚ))*(dc*dp) := by
    dsimp only [dc,dp]; exact_mod_cast final i
  change ((D.costs w b).get i : ℚ)/dc + ((D.potentials w b).get i : ℚ)/dp -
    ((D.h w).get i : ℚ) ≤ (D.base.target : ℚ)
  apply sub_le_iff_le_add.mpr
  calc
    _ = (((D.costs w b).get i : ℚ)*dp + ((D.potentials w b).get i : ℚ)*dc)/(dc*dp) := by
      field_simp
    _ ≤ _ := (div_le_iff₀ (mul_pos hcpos hppos)).mpr ((add_le_add
      (mul_le_mul_of_nonneg_right cost hppos.le) (mul_le_mul_of_nonneg_right pot hcpos.le)).trans fin)

end BdcUpper
