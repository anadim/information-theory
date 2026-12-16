import BdcUpper.TailWindow

namespace BdcUpper.TailIntData
variable {N S : ℕ} {W : Type*} (D : TailIntData N S W)

private theorem get_mk' {α : Type*} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

inductive UpperPath (G : WindowData N S) :
    List Bool → (Fin N → ℤ) → (Fin N → ℤ) → Prop where
  | done (x) : UpperPath G [] x x
  | hop {a w x y z} (step : ∀ i, (G.grid.drop:ℤ)*x i +
      (G.grid.keep:ℤ)*x (G.obs.put a i) ≤ (G.grid.den:ℤ)*y i)
      (rest : UpperPath G w y z) : UpperPath G (a::w) x z

theorem UpperPath.upper {G : WindowData N S} {w x z} (h : UpperPath G w x z)
    (input : Vector ℤ N) (c : ℤ) (hc : 0 ≤ c)
    (start : ∀ i, input.get i ≤ c*x i) (i : Fin N) :
    (G.run w input).get i ≤ (G.grid.den:ℤ)^w.length*c*z i := by
  induction h generalizing input c with
  | done x => simpa [WindowData.run] using start i
  | @hop a w x y z step rest ih =>
    have hn (j : Fin N) : (G.step a input).get j ≤ ((G.grid.den:ℤ)*c)*y j := by
      rw [WindowData.step, get_mk']
      calc
        _ ≤ (G.grid.drop:ℤ)*(c*x j)+(G.grid.keep:ℤ)*(c*x (G.obs.put a j)) :=
          add_le_add (mul_le_mul_of_nonneg_left (start _) (by positivity))
            (mul_le_mul_of_nonneg_left (start _) (by positivity))
        _ = c*((G.grid.drop:ℤ)*x j+(G.grid.keep:ℤ)*x (G.obs.put a j)) := by ring
        _ ≤ c*((G.grid.den:ℤ)*y j) := mul_le_mul_of_nonneg_left (step j) hc
        _ = _ := by ring
    simpa only [WindowData.run,List.length_cons,pow_succ,mul_assoc] using
      ih (G.step a input) ((G.grid.den:ℤ)*c) (mul_nonneg (by positivity) hc) hn

theorem row_of_paths (w : W) (b : Bool) (x y u v : Fin N → ℤ)
    (start : ∀ i, D.base.coeff (D.raw w) b i ≤ (D.base.grid.den:ℤ)*x i)
    (steps : UpperPath D.base (D.raw w) x y)
    (initP : ∀ i, (D.h (D.next w b)).get i ≤ u i)
    (pot : UpperPath D.base (D.exitWord w b) u v)
    (last : ∀ i, y i+v i-(D.h w).get i ≤ D.base.target) : D.row w b := by
  intro i
  have ds : (0:ℚ) < D.base.grid.den := Nat.cast_pos.mpr D.base.grid.den_pos
  have cc (j : Fin N) : (Vector.ofFn (D.base.coeff (D.raw w) b)).get j ≤
      (D.base.grid.den:ℤ)*x j := by rw [get_mk']; exact start j
  have ch := steps.upper _ (D.base.grid.den:ℤ) (by positivity) cc i
  have ph := pot.upper (D.h (D.next w b)) 1 (by decide) (by simpa using initP) i
  have a : ((D.costs w b).get i : ℚ)/(D.base.grid.den:ℚ)^((D.raw w).length+1) ≤ y i := by
    apply (div_le_iff₀ (pow_pos ds _)).mpr
    have eq : (D.costs w b).get i ≤ y i*(D.base.grid.den:ℤ)^((D.raw w).length+1) := by
      calc
        _ ≤ _ := ch
        _ = _ := by rw [pow_succ]; ring
    exact_mod_cast eq
  have bnd : ((D.potentials w b).get i : ℚ)/(D.base.grid.den:ℚ)^(D.exitWord w b).length ≤ v i := by
    apply (div_le_iff₀ (pow_pos ds _)).mpr
    have eq : (D.potentials w b).get i ≤ v i*(D.base.grid.den:ℤ)^(D.exitWord w b).length := by
      calc
        _ ≤ _ := ph
        _ = _ := by ring
    exact_mod_cast eq
  have h : (y i:ℚ)+v i-(D.h w).get i ≤ D.base.target := by exact_mod_cast last i
  linarith

end BdcUpper.TailIntData
