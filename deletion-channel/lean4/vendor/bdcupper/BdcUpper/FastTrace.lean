import BdcUpper.TailTrace

namespace BdcUpper

/-- This loop reduces closed integer predicates; it does not construct a
dependent finite-domain `Decidable` proof at every predecessor. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_sound (f : Nat → Bool) {n : Nat} (h : allBelow f n = true) {i : Nat}
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · simpa only [e] using h.1
    · exact ih h.2 (by omega)

def allFin {N : Nat} (f : Fin N → Bool) : Bool :=
  allBelow (fun i => if h : i < N then f ⟨i,h⟩ else true) N

theorem allFinProof {N : Nat} {P : Fin N → Prop} [DecidablePred P]
    (ok : allFin (fun i => decide (P i)) = true) (i : Fin N) : P i := by
  have h := allBelow_sound _ ok i.isLt
  exact of_decide_eq_true (by simpa only [dite_eq_left i.isLt] using h)

def WindowData.fastTrace {N S : Nat} (D : WindowData N S) :
    List Bool → SignedLanes → List SignedLanes → Bool
  | [], _, [] => true
  | a::w, x, y::ys =>
    allFin (fun i : Fin N => decide ((D.grid.drop : ℤ)*x.atNat i.val +
      D.grid.keep*x.atNat (D.obs.put a i).val ≤ y.atNat i.val)) && fastTrace D w y ys
  | _, _, _ => false

theorem WindowData.trace_of_fast {N S : Nat} (D : WindowData N S) (w : List Bool)
    (x : SignedLanes) (xs : List SignedLanes) (h : D.fastTrace w x xs = true) :
    D.tracePass w x xs = true := by
  induction w generalizing x xs with
  | nil => cases xs <;> exact h
  | cons a w ih =>
    cases xs with
    | nil => exact h
    | cons y ys =>
      simp only [fastTrace, Bool.and_eq_true] at h
      simp only [tracePass, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨allFinProof h.1, ih y ys h.2⟩

end BdcUpper
