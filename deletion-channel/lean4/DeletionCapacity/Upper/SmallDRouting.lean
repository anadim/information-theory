import DeletionCapacity.Operational.Basic
import DeletionCapacity.Upper.Spectral
import BdcUpper.HalfTwelveTwentyFive

/-! Combine raw reference bounds, not just capacity endpoints. The minimum
includes every single-anchor transport and every admissible pair. -/

namespace DeletionCapacity.Upper.Bounds
open BdcUpper BDCFormal
noncomputable section

def Certified (p β : ℝ) : Prop :=
  ∃ (a : Anchor) (θ B : ℝ), a.d = p ∧ AmbientEnvelope a θ B ∧ θ ≤ a.s*β*Real.log 2

theorem of_spectral {k J S : ℕ} {T : Trie k J S} (r : T.Ready)
    (pass : ∀ i : Fin J, T.test i.val = true) (P : Spectral.Witness) (e : Spectral.checked r P)
    (β : ℚ) (hb : 0 ≤ β)
    (ht : (T.spec.target : ℚ) ≤ S*T.grid.s.prob*(β*logTwoLower + 1 - P.scale)) :
    Certified T.grid.d.prob β := by
  obtain ⟨h,rows⟩ := Trie.accepted r pass
  have ss : 0 < (S : ℝ) := Nat.cast_pos.mpr r.pos
  have hv (w i) : |(Trie.data r h).model.v w i| ≤ (2:ℝ)^32/S := by
    change |(((Trie.data r h).h w).get i : ℝ)/S| ≤ _
    rw [abs_div, abs_of_pos ss, Trie.hget]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Trie.value_bound (T := T) w i.val).le) ss.le
  have t := Spectral.test r h P e
  obtain ⟨B,env⟩ := Pressure.ambient t ((Trie.data r h).rows_sound rows) hv
  refine ⟨T.grid.anchor,_,B,rfl,env,?_⟩
  change (↑(T.spec.target : ℤ) : ℝ)/S + T.grid.anchor.s*Real.log P.scale ≤
    T.grid.anchor.s*(β:ℝ)*Real.log 2
  rw [T.grid.sd]
  push_cast
  have g : 0 < (T.grid.s.prob : ℝ) := by exact_mod_cast T.grid.s.pos
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos t.scale) g.le
  have h₂ := mul_le_mul_of_nonneg_left log_two_enclosure.1
    (mul_nonneg g.le (show 0 ≤ (β:ℝ) by exact_mod_cast hb))
  have h₃ : (T.spec.target : ℝ)/S ≤ (T.grid.s.prob : ℝ) *
      ((β:ℝ)*(logTwoLower:ℝ) + 1 - P.scale) := by
    apply (div_le_iff₀ ss).mpr
    rw [mul_comm _ (S:ℝ),← mul_assoc]
    exact_mod_cast ht
  linarith only [h₁,h₂,h₃]

theorem of_tail {N S : ℕ} {W : Type*} (D : TailIntData N S W)
    (ok : ∀ w b, D.row w b) (rad : ℤ)
    (hr : ∀ w i, |(D.h w).get i| ≤ rad) (β : ℚ) (hb : 0 ≤ β)
    (ht : (D.base.target : ℚ) ≤ S*D.base.grid.s.prob*β*logTwoLower) :
    Certified D.base.grid.d.prob β := by
  have hv (w : W) (i : Fin N) : |D.model.v w i| ≤ (rad : ℝ)/S := by
    have ss : 0 < (S : ℝ) := Nat.cast_pos.mpr D.base.scale_pos
    change |((D.h w).get i : ℝ)/(S:ℝ)| ≤ _
    rw [abs_div,abs_of_pos ss]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr w i) ss.le
  exact ⟨_,_,_,rfl,D.model.ambient _ (D.rows_sound ok) hv,
    tick_bound _ D.base.scale_pos _ β hb ht⟩

theorem of_window {N S : ℕ} (D : WindowData N S)
    (ok : D.tree.every (fun w => D.row w false ∧ D.row w true))
    (β : ℚ) (hb : 0 ≤ β) (ht : (D.target : ℚ) ≤ S*D.grid.s.prob*β*logTwoLower) :
    Certified D.grid.d.prob β := by
  let B := D.tree.words.toFinset.sum (fun w => |D.model.v w|)
  have hv (w : List Bool) (hw : w ∈ D.tree.words) : |D.model.v w| ≤ B :=
    Finset.single_le_sum (fun x _ => abs_nonneg (D.model.v x)) (List.mem_toFinset.mpr hw)
  exact ⟨_,_,_,rfl,D.model.ambient _ (D.rows_of_ticks ok) hv,
    tick_bound _ D.scale_pos _ β hb ht⟩

abbrev Point := ℝ × ℝ

def route (a b : Point) (d : ℝ) : ℝ :=
  if a.1 < d ∧ d < b.1 then
    let r := (b.1-d)/(b.1-a.1)
    r*(1-a.1)*a.2 + (1-r)*(1-b.1)*b.2 + (1-d)*Routing.binaryEntropy (r*(1-a.1)/(1-d))
  else 1-d

def panel (a : Point) (qs : List Point) (d : ℝ) :=
  qs.foldr (fun b acc => min (route a b d) acc) (upper a.1 a.2 d)

def envelope : List Point → ℝ → ℝ
  | [], d => 1-d
  | a::qs, d => min (panel a qs d) (envelope qs d)

variable {a b : Point} {d : ℝ}

theorem pair (ha : Certified a.1 a.2) (hb : Certified b.1 b.2) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d hd hd1 ≤ route a b d := by
  obtain ⟨p,θ,B,ep,hp,ht⟩ := ha
  obtain ⟨q,φ,D,eq,hq,hf⟩ := hb
  rw [route,← ep,← eq]
  split
  next h => exact Routing.two_anchor p q hp hq ht hf h.1 h.2
  next => exact (capacity_bounds d hd hd1).2

theorem envelope_le (qs : List Point) (h : ∀ q ∈ qs, Certified q.1 q.2)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ envelope qs d := by
  induction qs with
  | nil => exact (capacity_bounds d hd.le hd1).2
  | cons a qs ih =>
    rw [List.forall_mem_cons] at h
    rw [envelope]
    refine le_min ?_ (ih h.2)
    clear ih
    induction qs with
    | nil =>
      obtain ⟨p,θ,B,e,env,rate⟩ := h.1
      rw [panel,List.foldr_nil,← e]
      exact DeletionCapacity.Upper.all_d env rate d hd hd1
    | cons b qs ih =>
      rw [List.forall_mem_cons] at h
      exact le_min (pair h.1 h.2.1 hd.le hd1) (ih ⟨h.1,h.2.2⟩)

end
end DeletionCapacity.Upper.Bounds
