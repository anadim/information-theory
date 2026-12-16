import BdcUpper.TailMirror
import BdcUpper.FoldedBelow22BankParts.Data
-- Witness SHA-256: fea106b0d67bb22a1da133d6b02d676d991129a9d91d14a9a44433d3c9196157
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.FoldedBelow22
open BDCFormal
open BdcUpper.FoldedBelow22Bank
abbrev U := Fin 3467
def opp (i : Fin 128) : Fin 128 := ⟨127-i.val, by omega⟩
def wf (w : W) : W := ⟨if w.val < 3467 then w.val+3467 else w.val-3467, by
  have h := w.isLt; change w.val < 6934 at h; split <;> omega⟩
def low (u : U) : W := ⟨u.val,by have h := u.isLt; change u.val < 3467 at h; omega⟩
def high (u : U) := wf (low u)
def idx (s : List Bool) : Nat := ix.lookup s
def nice (w : W) : Prop := (∀ b, data.row w b) ∧ (∀ j, |(data.h w).get j| ≤ 241659904)
def geom (u : U) : Prop :=
  idx (word (low u)) = (low u).val ∧ idx (word (high u)) = (high u).val ∧
  word (high u) = (word (low u)).map Bool.not ∧
  ∀ b, dest (high u) (!b) = wf (dest (low u) b) ∧
    leftOver (high u) (!b) = (leftOver (low u) b).map Bool.not
instance (u : U) : Decidable (geom u) := by unfold geom; infer_instance
def cell (i : Nat) : Prop := let u : U := Fin.ofNat 3467 i; geom u ∧ nice (high u)

theorem wfMod (w : W) : (wf w).val % 3467 = w.val % 3467 := by
  have h := w.isLt; change w.val < 6934 at h
  by_cases e : w.val < 3467
  · simp [wf,e]
  · change (if w.val < 3467 then _ else _) % 3467 = _
    simp only [e,ite_false]
    have eq : w.val-3467+3467 = w.val := by omega
    calc
      _ = ((w.val-3467)+3467) % 3467 := by simp
      _ = _ := by rw [eq]

theorem ciOpp (w : W) (i : Fin 128) : ci (wf w).val (opp i).val = ci w.val i.val := by
  have h := w.isLt; change w.val < 6934 at h
  have hi := i.isLt
  by_cases e : w.val < 3467
  · have g : ¬ w.val+3467 < 3467 := by omega
    simp only [wf,ci,opp, e,g,ite_true,ite_false]; omega
  · have g : w.val-3467 < 3467 := by omega
    simp only [wf,ci,opp,e,g,ite_true,ite_false]

theorem flagOpp (w : W) (b : Bool) :
    (if (wf w).val < 3467 then !b else !!b) = (if w.val < 3467 then b else !b) := by
  have h := w.isLt; change w.val < 6934 at h
  by_cases e : w.val < 3467
  · have g : ¬ w.val+3467 < 3467 := by omega
    simp [wf,e,g]
  · have g : w.val-3467 < 3467 := by omega
    simp [wf,e,g]

theorem maskOpp (w : W) (b : Bool) (i : Fin 128) :
    mask (wf w).val (!b) (opp i) = mask w.val b i := by
  simp only [mask, ciOpp, flagOpp, wfMod]

private theorem putOpp : ∀ a i, base.obs.put (!a) (opp i) = opp (base.obs.put a i) := by decide +kernel
private theorem outOpp : ∀ b i, ((base.output (opp i)).get (!b)).lo =
    ((base.output i).get b).lo := by decide +kernel
def hv (w : W) (z : Fin 128) : Int := (-241659904 : Int) +
  (lane 29 (hp (w.val%3467)) (ci w.val z.val) : Nat)
theorem hget (w : W) (i : Fin 128) : (data.h w).get i = hv w i := by
  change (Vector.ofFn (hv w))[i.val] = _
  exact Vector.getElem_ofFn i.isLt
theorem hOpp (w : W) (i : Fin 128) : (data.h (wf w)).get (opp i) = (data.h w).get i := by
  simp only [hget,hv,ciOpp,wfMod]

theorem cfOpp (u : U) (g : geom u) (b : Bool) (i : Fin 128) :
    base.coeff (word (high u)) (!b) (opp i) = base.coeff (word (low u)) b i := by
  have r (v : W) (a : Bool) (j : Fin 128) :
      base.posterior (word v) a j = mask (idx (word v)) a j := rfl
  have idH : idx (word (wf (low u))) = (wf (low u)).val := g.2.1
  change base.coeff (word (wf (low u))) (!b) (opp i) = _
  simp only [WindowData.coeff, r, g.1, idH, putOpp, maskOpp, outOpp]

theorem inferLow (u : U) (g : geom u) (h : nice (high u)) : nice (low u) := by
  constructor
  · intro b
    apply data.row_of_mirror (low u) (high u) b opp putOpp g.2.2.1 (g.2.2.2 b).2 (cfOpp u g b)
    · intro i
      change (data.h (dest (high u) (!b))).get (opp i) = (data.h (dest (low u) b)).get i
      rw [(g.2.2.2 b).1]; exact hOpp _ _
    · exact hOpp (low u)
    · exact h.1 (!b)
  · intro i; simpa only [high, hOpp] using h.2 (opp i)

theorem allNice (h : ∀ u : U, cell u.val) (w : W) : nice w := by
  have paired (u : U) : geom u ∧ nice (high u) := by
    simpa [cell,Fin.ofNat,Nat.mod_eq_of_lt u.isLt] using h u
  have hw := w.isLt; change w.val < 6934 at hw
  by_cases e : w.val < 3467
  · let u : U := ⟨w.val,e⟩
    exact inferLow u (paired u).1 (paired u).2
  · let u : U := ⟨w.val-3467,by omega⟩
    have hu : high u = w := by
      apply Fin.ext
      change (if w.val-3467 < 3467 then w.val-3467+3467 else _) = w.val
      have hu' : w.val-3467 < 3467 := by omega
      simp only [hu',ite_true]; omega
    rw [← hu]; exact (paired u).2
end BdcUpper.FoldedBelow22
