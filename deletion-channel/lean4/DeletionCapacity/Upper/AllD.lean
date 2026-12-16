import DeletionCapacity.Upper.Routing
import DeletionCapacity.Upper.Trie
import DeletionCapacity.Upper.Quarter

/-! A single operational envelope from one anchor, including identity
routing on its left and preliminary thinning on its right. -/

namespace DeletionCapacity.Upper
open BdcUpper BDCFormal

noncomputable def upper (p β d : ℝ) :=
  if d < p then
    let a := d/p
    1-a + a*(1-p)*β + (1-d)*Routing.binaryEntropy (a*(1-p)/(1-d))
  else (1-d)*β

theorem all_d {p : Anchor} {θ B β : ℝ} (h : AmbientEnvelope p θ B)
    (ht : θ ≤ p.s*β*Real.log 2) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper p.d β d := by
  unfold upper
  split
  next e => exact Routing.below_anchor p h ht hd e
  next e =>
    exact including_one p.pos.le (fun _ h₀ h₁ => normalized_bound h ht h₀ h₁)
      d (le_of_not_gt e) hd1

theorem tick_bound {S : ℕ} (g : Grid S) (hs : 0 < S)
    (c : ℤ) (β : ℚ) (hb : 0 ≤ β)
    (ht : (c : ℚ) ≤ S*g.s.prob*β*logTwoLower) :
    (c : ℝ)/S ≤ g.anchor.s*(β : ℝ)*Real.log 2 := by
  rw [g.sd]
  have ss : 0 < (S : ℝ) := Nat.cast_pos.mpr hs
  apply (div_le_iff₀ ss).mpr
  have h : (c : ℝ) ≤ S*(g.s.prob : ℝ)*(β : ℝ)*(logTwoLower : ℝ) := by exact_mod_cast ht
  have pos : 0 ≤ (g.s.prob : ℝ) := by exact_mod_cast g.s.pos.le
  have e := mul_le_mul_of_nonneg_left log_two_enclosure.1
    (mul_nonneg (mul_nonneg ss.le pos) (show (0 : ℝ) ≤ β by exact_mod_cast hb))
  linarith only [h,e]

theorem of_tail {N S : ℕ} {W : Type*} (D : TailIntData N S W)
    (ok : ∀ w b, D.row w b) (rad : ℤ)
    (hr : ∀ w i, |(D.h w).get i| ≤ rad) (β : ℚ) (hb : 0 ≤ β)
    (ht : (D.base.target : ℚ) ≤ S*D.base.grid.s.prob*β*logTwoLower)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper D.base.grid.d.prob β d := by
  have hv (w : W) (i : Fin N) : |D.model.v w i| ≤ (rad : ℝ)/S := by
    have ss : 0 < (S : ℝ) := Nat.cast_pos.mpr D.base.scale_pos
    change |((D.h w).get i : ℝ)/(S:ℝ)| ≤ _
    rw [abs_div, abs_of_pos ss]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr w i) ss.le
  exact all_d (D.model.ambient _ (D.rows_sound ok) hv)
    (tick_bound _ D.base.scale_pos _ β hb ht) d hd hd1

open Trie in
theorem Trie.all_d {k L S : ℕ} {T : Trie k L S} (r : T.Ready)
    (pass : ∀ i : Fin L, T.test i.val = true)
    (β : ℚ) (hb : 0 ≤ β) (ht : (T.spec.target : ℚ) ≤ S*T.grid.s.prob*β*logTwoLower)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper T.grid.d.prob β d := by
  obtain ⟨h,rows⟩ := accepted r pass
  apply of_tail (data r h) rows (2^32) _ β hb _ d hd hd1
  · intro w i
    rw [hget, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (value_bound (T := T) w i.val).le
  · exact_mod_cast ht

open TraceQuarter TraceQuarterBank in
theorem Quarter.all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (13/20) (248947855/1000000000) d := by
  have h := allNice (fun u => by simpa only [zero_add] using Quarter.covered u)
  have result := of_tail data (fun w => (h w).1) 197646336 (fun w => (h w).2)
    (248947855/1000000000) (by decide +kernel) (by decide +kernel) d hd hd1
  simpa [data, base, e0, LogTick.ofEntry] using result

end DeletionCapacity.Upper
