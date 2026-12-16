import BdcUpper.TailWindow

/-! Proof-carrying upper vectors. The optimizer may suggest every intermediate
integer lane; the kernel checks each local transition and the final debit. -/
namespace BdcUpper

theorem finTiles {N k g : Nat} (P : Nat → Prop) (hk : 0 < k) (cover : N ≤ g*k)
    (blocks : ∀ b : Fin g, ∀ j : Fin k, P (b.val*k+j.val)) (i : Fin N) : P i.val := by
  let b : Fin g := ⟨i.val/k, (Nat.div_lt_iff_lt_mul hk).mpr (i.isLt.trans_le cover)⟩
  let j : Fin k := ⟨i.val%k, Nat.mod_lt _ hk⟩
  have he : b.val*k+j.val = i.val := by
    simpa [b,j,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val k
  simpa only [he] using blocks b j

structure SignedLanes where
  width : Nat
  offset : Int
  digits : Nat

def SignedLanes.atNat (x : SignedLanes) (i : Nat) : Int :=
  x.offset + ((x.digits >>> (x.width*i)) &&& ((1 <<< x.width)-1) : Nat)

def SignedLanes.finish (x : SignedLanes) : List SignedLanes → SignedLanes
  | [] => x
  | y :: ys => finish y ys

namespace WindowData
variable {N S : ℕ}

def tracePass (D : WindowData N S) : List Bool → SignedLanes → List SignedLanes → Bool
  | [], _, [] => true
  | a::w, x, y::ys =>
    decide (∀ i : Fin N, (D.grid.drop : ℤ)*x.atNat i.val +
      D.grid.keep*x.atNat (D.obs.put a i).val ≤ y.atNat i.val) && tracePass D w y ys
  | _, _, _ => false

private theorem fromFn {α : Type*} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

theorem trace_bound (D : WindowData N S) (w : List Bool) (v : Vector Int N)
    (x : SignedLanes) (xs : List SignedLanes) (start : ∀ i : Fin N, v.get i ≤ x.atNat i.val)
    (pass : D.tracePass w x xs = true) (i : Fin N) :
    (D.run w v).get i ≤ (x.finish xs).atNat i.val := by
  induction w generalizing v x xs with
  | nil =>
    cases xs with
    | nil => exact start i
    | cons _ _ => contradiction
  | cons a w ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      simp only [tracePass, Bool.and_eq_true, decide_eq_true_eq] at pass
      apply ih (D.step a v) y ys _ pass.2
      intro j
      simp only [step, fromFn]
      exact (add_le_add (mul_le_mul_of_nonneg_left (start j) (Int.natCast_nonneg _))
        (mul_le_mul_of_nonneg_left (start _) (Int.natCast_nonneg _))).trans (pass.1 j)

end WindowData

theorem TailIntData.row_of_trace {N S : ℕ} {W : Type*} (D : TailIntData N S W) (w : W) (b : Bool)
    (c p : SignedLanes) (cs ps : List SignedLanes)
    (hc : ∀ i : Fin N, D.base.coeff (D.raw w) b i ≤ c.atNat i.val)
    (hp : ∀ i : Fin N, (D.h (D.next w b)).get i ≤ p.atNat i.val)
    (cpass : D.base.tracePass (D.raw w) c cs = true)
    (ppass : D.base.tracePass (D.exitWord w b) p ps = true)
    (final : ∀ i : Fin N, (c.finish cs).atNat i.val * (D.base.grid.den : ℤ)^(D.exitWord w b).length +
      (p.finish ps).atNat i.val * (D.base.grid.den : ℤ)^((D.raw w).length+1) ≤
      (D.base.target + (D.h w).get i) *
        ((D.base.grid.den : ℤ)^((D.raw w).length+1) * (D.base.grid.den : ℤ)^(D.exitWord w b).length)) :
    D.row w b := by
  intro i
  let dc : ℚ := (D.base.grid.den : ℚ)^((D.raw w).length+1)
  let dp : ℚ := (D.base.grid.den : ℚ)^(D.exitWord w b).length
  have hd : (0 : ℚ) < D.base.grid.den := Nat.cast_pos.mpr D.base.grid.den_pos
  have hcpos : 0 < dc := pow_pos hd _
  have hppos : 0 < dp := pow_pos hd _
  have start (j : Fin N) : (Vector.ofFn (D.base.coeff (D.raw w) b)).get j ≤ c.atNat j.val := by
    change (Vector.ofFn (D.base.coeff (D.raw w) b))[j.val] ≤ _
    simpa only [Vector.getElem_ofFn] using hc j
  have cost : ((D.costs w b).get i : ℚ) ≤ ((c.finish cs).atNat i.val : ℚ) := by
    exact_mod_cast D.base.trace_bound _ _ c cs start cpass i
  have pot : ((D.potentials w b).get i : ℚ) ≤ ((p.finish ps).atNat i.val : ℚ) := by
    exact_mod_cast D.base.trace_bound _ _ p ps hp ppass i
  have fin : ((c.finish cs).atNat i.val : ℚ) * dp + ((p.finish ps).atNat i.val : ℚ)*dc ≤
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
