import BdcUpper.Main

namespace BdcUpper
open BDCFormal

/-- Bayes mask code for a completely arbitrary full-support reference law on
the observer. On coordinates that cannot follow a keep, use a positive pair
and charge its exact deletion cost (as in the integer witness contract). -/
noncomputable def bayesPosterior {I : Type*} [Fintype I] [DecidableEq I]
    (p : Anchor) (o : Observer I) (ν : Law I) (positive : ∀ i, 0 < ν.mass i)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (b : Bool) (i : I) : BinaryCode := by
  let x := p.d * ν.mass i
  let y := p.s * (ν.map (o.put b)).mass i
  have hx : 0 < x := mul_pos p.pos (positive i)
  by_cases hy : 0 < y
  · have hxy : 0 < x+y := add_pos hx hy
    refine ⟨fun keep => if keep then y/(x+y) else x/(x+y), ?_, ?_⟩
    · intro keep; cases keep
      · exact div_pos hx hxy
      · exact div_pos hy hxy
    · change x/(x+y)+y/(x+y) ≤ 1
      rw [← add_div, div_self hxy.ne']
  · refine ⟨fun keep => if keep then ε else 1-ε, ?_, ?_⟩
    · intro keep; cases keep
      · exact sub_pos.mpr hε₁
      · exact hε
    · change 1-ε+ε ≤ 1; linarith

noncomputable def Adaptive.ofReference {I : Type*} [Fintype I] [DecidableEq I]
    (tree : Tree) (o : Observer I) (p : Anchor) (q : I → BinaryCode)
    (ν : List Bool → Law I) (positive : ∀ w i, 0 < (ν w).mass i)
    (v : List Bool → ℝ) (ε : ℝ) (he : 0 < ε) (he₁ : ε < 1) : Adaptive I where
  tree := tree
  obs := o
  q := q
  r w := bayesPosterior p o (ν w) (positive w) ε he he₁
  v := v

theorem Adaptive.capacity_of_rows {I : Type*} (A : Adaptive I) (p : Anchor) {θ B β : ℝ}
    (rows : A.rows p θ) (radius : ∀ w ∈ A.tree.words, |A.v w| ≤ B)
    (target : θ ≤ p.s*β*Real.log 2) {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) :
    operationalCapacity d (p.pos.le.trans hd) hd1.le ≤ (1-d)*β :=
  normalized_bound (A.ambient p rows radius) target hd hd1

end BdcUpper
