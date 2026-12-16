import BDCFormal.DeletionChannel

/-! Operational definitions. No coding theorem or headline capacity bound is asserted
in this file. These fix the meaning of the outstanding formalization targets. -/
namespace BDCFormal
open Finset Filter

structure BlockCode (n : ℕ) where
  messages : ℕ
  messages_pos : 0 < messages
  encode : Fin messages → BitWord n
  decode : Output n → Fin messages

/-- Average error for equiprobable messages through the concrete deletion channel. -/
noncomputable def BlockCode.error {n : ℕ} (code : BlockCode n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  (∑ m : Fin code.messages, ∑ y : Output n,
    if code.decode y = m then 0 else
      (deletionChannel n d hd hd1 (code.encode m)).mass y) / code.messages

noncomputable def BlockCode.rate {n : ℕ} (code : BlockCode n) : ℝ :=
  Real.log code.messages / Real.log 2 / n

/-- Fixed input length, arbitrary decoder, uniform-message average error, bits per
input bit. A code is supplied at every length; its error tends to zero and rate to R. -/
def Achievable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ codes : (n : ℕ) → BlockCode n,
    Tendsto (fun n => (codes n).error d hd hd1) atTop (nhds 0) ∧
    Tendsto (fun n => (codes n).rate) atTop (nhds R)

noncomputable def operationalCapacity (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  sSup {R : ℝ | Achievable d hd hd1 R}

theorem BlockCode.error_nonneg {n : ℕ} (code : BlockCode n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : 0 ≤ code.error d hd hd1 := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro m _
  apply sum_nonneg
  intro y _
  split
  · exact le_rfl
  · exact (deletionChannel n d hd hd1 (code.encode m)).nonneg y

theorem BlockCode.error_le_one {n : ℕ} (code : BlockCode n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : code.error d hd hd1 ≤ 1 := by
  have hm : (0 : ℝ) < code.messages := Nat.cast_pos.mpr code.messages_pos
  apply (div_le_one hm).mpr
  calc
    _ ≤ ∑ m : Fin code.messages, ∑ y : Output n,
        (deletionChannel n d hd hd1 (code.encode m)).mass y := by
      apply sum_le_sum
      intro m _
      apply sum_le_sum
      intro y _
      split
      · exact (deletionChannel n d hd hd1 (code.encode m)).nonneg y
      · exact le_rfl
    _ = code.messages := by simp only [Law.total, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]

def trivialCode (n : ℕ) : BlockCode n where
  messages := 1
  messages_pos := by decide
  encode _ _ := false
  decode _ := 0

theorem zero_achievable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Achievable d hd hd1 0 := by
  refine ⟨le_rfl, trivialCode, ?_, ?_⟩
  · have h (n : ℕ) : (trivialCode n).error d hd hd1 = 0 := by
      unfold BlockCode.error
      apply div_eq_zero_iff.mpr
      left
      apply sum_eq_zero
      intro m _
      apply sum_eq_zero
      intro y _
      let : Subsingleton (Fin (trivialCode n).messages) :=
        show Subsingleton (Fin 1) from inferInstance
      exact ite_eq_left (Subsingleton.elim _ _)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  · have h (n : ℕ) : (trivialCode n).rate = 0 := by simp [BlockCode.rate, trivialCode]
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

/-- Unproved target: a definition of a proposition is not a theorem. -/
def LowerTarget : Prop := ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1),
  0.12592169*(1-d) ≤ operationalCapacity d hd.le hd1.le

/-- Unproved target. The endpoint d=1 is excluded, as in the paper's headline. -/
def UpperTarget : Prop := ∀ (d : ℝ) (hd : 13/20 ≤ d) (hd1 : d < 1),
  operationalCapacity d (by linarith) hd1.le ≤ (1-d)/4

end BDCFormal
