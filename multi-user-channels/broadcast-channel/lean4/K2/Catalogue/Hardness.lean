module

public import K2.Catalogue.Enumeration
import K2.PartitionSum
import K2.ZPCtoFA

@[expose] public section

/-! A separator would enumerate nonhalting programs: run it on the printed
games until it rejects one of them. No computable choice of an index for
the probabilistically constructed quadratic catalogue is needed. -/

namespace K2.Catalogue

theorem no_game_separator (reject : RatFreeGame → ℕ → Bool) (hc : Computable₂ reject)
    (yes : ∀ (G : RatFreeGame) (d : ℕ), 0 < d →
      (∃ n, 0 < n ∧ (1 / (d:ℝ))^n ≤ G.val n) → reject G d = false)
    (no : ∀ (G : RatFreeGame) (d : ℕ), 0 < d →
      (∀ n, 0 < n → G.val n ≤ (1 / (d:ℝ) / 4)^n) → reject G d = true) :
    False := by
  obtain ⟨G,hG,hs⟩ := enumeration
  have hu (T) : 1 / (denominator T 2 : ℝ) = (u T.nGen (width T 2) : ℝ) := by
    rw [u_fraction, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hd (T) : 0 < denominator T 2 := by unfold denominator; positivity
  apply FA.no_enumerated_separator (fun T k => reject (G T k) (denominator T 2))
    (hc.comp (hG.comp Computable.fst Computable.snd)
      (primrec_denominator.to_comp.comp Computable.fst (Computable.const 2))).to₂
  · intro T _ _ σ hy k
    apply yes _ _ (hd T)
    exact ⟨σ.N, σ.N_pos, by rw [hu]; exact (hs T).1 σ hy k⟩
  · intro T hg hw gap
    obtain ⟨k,hk⟩ := PartitionSum.enumerated_no (G T) (hs T).2 hg hw (by decide : 0 < 2)
      (by simpa using gap)
    exact ⟨k,no _ _ (hd T) (by rw [hu]; exact hk)⟩

/-- Even with inverse-integer tolerances there is no uniform numerical
evaluator for the classical repetition root of rational free games. -/
theorem root_uncomputable :
    ¬ ∃ f : RatFreeGame → ℕ → RatRep, Computable₂ f ∧
      ∀ G d, 0 < d → |(f G d).toReal - G.root| ≤ 1 / (d:ℝ) := by
  rintro ⟨f,hf,ha⟩
  let half := fun d : ℕ => RatRep.mk false 1 (2*d-1)
  have hc : Primrec half :=
    RatRep.primrec_mk.comp ((Primrec.const false).pair ((Primrec.const 1).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))))
  have hb (d : ℕ) (hd : 0 < d) : (half d).toReal = 1 / (d:ℝ) / 2 := by
    rw [RatRep.toReal_of_false (by rfl)]
    simp only [half, RatRep.den, Nat.sub_add_cancel (show 1 ≤ 2*d by omega), Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have he (G : RatFreeGame) (d : ℕ) (hd : 0 < d) :
      |(f G (8*d)).toReal - G.root| ≤ 1 / (d:ℝ) / 8 := by
    refine (ha G (8*d) (by positivity)).trans_eq ?_
    push_cast
    ring
  apply no_game_separator (fun G d => (f G (8*d)).leBool (half d))
    (RatRep.primrec₂_leBool.to_comp.comp
      (hf.comp Computable.fst (Primrec.nat_mul.to_comp.comp (Computable.const 8) Computable.snd))
      (hc.to_comp.comp Computable.snd)).to₂
  · rintro G d hd ⟨n,hn,h⟩
    have h₀ : 0 < 1 / (d:ℝ) := by positivity
    have hroot := G.le_root_of_pow_le_val hn h₀.le h
    rw [Bool.eq_false_iff, ne_eq, RatRep.leBool_eq_true_iff, hb d hd]
    linarith [(abs_le.mp (he G d hd)).1]
  · intro G d hd h
    have h₀ : 0 < 1 / (d:ℝ) := by positivity
    have hroot := G.root_le_of_val_le_pow (by positivity) h
    rw [RatRep.leBool_eq_true_iff, hb d hd]
    linarith [(abs_le.mp (he G d hd)).2]

#print axioms no_game_separator
#print axioms root_uncomputable

end K2.Catalogue
