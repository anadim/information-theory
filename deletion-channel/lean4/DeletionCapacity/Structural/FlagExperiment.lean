import DeletionCapacity.Structural.StationaryInformation

/-! # Randomized selection of correlated raw blocks

The flags are a product *given* the raw input. Their unconditioned law
need not be a product. Null posterior rows are immaterial.
-/

namespace DeletionCapacity.Structural.Information.Flags

open BDCFormal Finset

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] {n b : ℕ} {p : ℝ}

def bit (c : Bool) : ℝ := if c then 1 else 0

theorem bit_nonneg (c : Bool) : 0 ≤ bit c := by cases c <;> simp [bit]

private def coins (r : Fin b → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) : Law (BitWord b) where
  mass f := ∏ i, if f i then r i else 1 - r i
  nonneg f := prod_nonneg fun i _ => by
    split
    · exact (hr i).1
    · exact sub_nonneg.mpr (hr i).2
  total := by
    have h := Fintype.prod_sum (fun (i : Fin b) (c : Bool) => if c then r i else 1 - r i)
    simpa using h.symm

private theorem coins_mean (r : Fin b → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (i : Fin b) :
    ∑ f, (coins r hr).mass f * bit (f i) = r i := by
  let t := fun (j : Fin b) (c : Bool) =>
    (if c then r j else 1-r j) * if j=i then bit c else 1
  have e (j) : (∑ c, t j c) = if j = i then r i else 1 := by
    by_cases h : j = i <;> simp [t, bit, h]
  have h := Fintype.prod_sum t
  simp only [e, Fintype.prod_ite_eq'] at h
  simpa only [coins, t, prod_mul_distrib, Fintype.prod_ite_eq'] using h.symm

private theorem entropy_bit (P : Law Bool) (h : ∑ c, P.mass c * bit c = p) :
    P.entropy = Real.binEntropy p := by
  simp [bit] at h
  have ht := P.total
  simp [h] at ht
  have he : P.mass false = 1-p := by linarith
  simp [Law.entropy_eq_negMulLog, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, he, h]

theorem entropy_le (P : Law (BitWord b))
    (h : ∀ i, ∑ f, P.mass f * bit (f i) = p) :
    P.entropy ≤ b * Real.binEntropy p := by
  induction b with
  | zero =>
    simpa [BitWord, Fintype.card_fun] using entropy_card P
  | succ b ih =>
    let g := fun f : BitWord (b+1) => (f 0, fun i : Fin b => f i.succ)
    have hg : Function.Injective g := by
      intro f f' e
      funext i
      exact Fin.cases (Prod.mk.inj e).1 (fun j => congrFun (Prod.mk.inj e).2 j) i
    have hs := entropy_split (P.map g)
    rw [Law.entropy_map_injective _ _ hg, Law.map_comp, Law.map_comp] at hs
    have h0 : (P.map (Prod.fst ∘ g)).entropy = Real.binEntropy p := by
      apply entropy_bit
      rw [Law.map_expectation]
      exact h 0
    have h1 := ih (P.map (Prod.snd ∘ g)) (fun i => by
      rw [Law.map_expectation P (Prod.snd ∘ g) (fun f : BitWord b => bit (f i))]
      exact h i.succ)
    rw [h0] at hs
    rw [Nat.cast_succ]
    linarith

private theorem posterior (A : Law α) (K : α → Law β) :
    ∃ Q : β → Law α, (A.mix K).mix Q = A ∧
      ∀ f x, (A.mix K).mass f * (Q f).mass x = A.mass x * (K x).mass f := by
  let F := A.mix K
  have cond (f : β) : ∃ R : Law α, ∀ x,
      F.mass f * R.mass x = A.mass x * (K x).mass f := by
    rcases (F.nonneg f).eq_or_lt with h | h
    · refine ⟨A, fun x => ?_⟩
      rw [← h, zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg (s := univ)
        (fun a _ => mul_nonneg (A.nonneg a) ((K a).nonneg f))).mp h.symm x (mem_univ x)).symm
    let R : Law α := {
      mass := fun x => (A.mass x * (K x).mass f) * (F.mass f)⁻¹
      nonneg := fun x => mul_nonneg (mul_nonneg (A.nonneg _) ((K x).nonneg _)) (inv_pos.mpr h).le
      total := by rw [← sum_mul]; exact mul_inv_cancel₀ h.ne' }
    refine ⟨R, fun x => ?_⟩
    simp only [R, mul_left_comm (F.mass f), mul_inv_cancel₀ h.ne', mul_one]
  choose Q hQ using cond
  refine ⟨Q, ?_, hQ⟩
  ext x
  change (∑ f, F.mass f * (Q f).mass x) = A.mass x
  rw [sum_congr rfl (fun f _ => hQ f x), ← mul_sum, Law.total, mul_one]

theorem weighted (q : DeletionRate) (hp : 0 < p) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (Q : α → Law (BitWord n)) (V : Law (BitWord n))
    (h : ∀ x, ∑ i, w i * (Q i).mass x = p * V.mass x) :
    (∑ i, w i) = p ∧ ∑ i, w i * I q (Q i) ≤ p * I q V := by
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [sum_comm] at ht
  simp only [← mul_sum, Law.total, mul_one] at ht
  let R : Law α := {
    mass := fun i => p⁻¹ * w i
    nonneg := fun i => mul_nonneg (inv_pos.mpr hp).le (hw _)
    total := by rw [← mul_sum, ht, inv_mul_cancel₀ hp.ne'] }
  have he : R.mix Q = V := by
    ext x
    simp only [Law.mix, R, mul_assoc, ← mul_sum, h, inv_mul_cancel_left₀ hp.ne']
  have hu := I_mix q R Q
  rw [he] at hu
  simp only [R, mul_assoc, ← mul_sum, inv_mul_le_iff₀ hp] at hu
  exact ⟨ht, hu⟩

private theorem flag_mass (A : Law α) (K : α → Law (BitWord b)) (Q : BitWord b → Law α)
    (hQ : ∀ f x, (A.mix K).mass f * (Q f).mass x = A.mass x * (K x).mass f)
    (L : α → BitWord n) (i : Fin b) (r : BitWord n → ℝ)
    (hK : ∀ a, ∑ f, (K a).mass f * bit (f i) = r (L a)) (x : BitWord n) :
    (∑ f, ((A.mix K).mass f * bit (f i)) * ((Q f).map L).mass x) =
      (A.map L).mass x * r x := by
  simp only [Law.map, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : L a = x
  · rw [← h, ← hK, mul_sum]
    simp only [h, ↓reduceIte]
    apply sum_congr rfl
    intro f _
    rw [mul_right_comm, hQ, mul_assoc]
  · simp [h]

/-- Construction of the flag vector and the conditional raw priors.
`L i` is a block projection; only its one-block law is specified. -/
theorem experiment (q : DeletionRate) (A : Law α) (L : Fin b → α → BitWord n)
    (R V : Law (BitWord n)) (hL : ∀ i, A.map (L i) = R)
    (hp : 0 < p) (h : ∀ x, p * V.mass x ≤ R.mass x) :
    ∃ (F : Law (BitWord b)) (Q : BitWord b → Law α),
      F.mix Q = A ∧ F.entropy ≤ b * Real.binEntropy p ∧
      (∀ i, ∑ f, F.mass f * bit (f i) = p) ∧
      ∀ i, ∑ f, F.mass f * bit (f i) * I q ((Q f).map (L i)) ≤ p * I q V := by
  let r := fun x => p * V.mass x / R.mass x
  have hr (x) : 0 ≤ r x ∧ r x ≤ 1 := by
    refine ⟨div_nonneg (mul_nonneg hp.le (V.nonneg _)) (R.nonneg _), ?_⟩
    rcases (R.nonneg x).eq_or_lt with hx | hx
    · simp [r, ← hx]
    exact (div_le_one hx).mpr (h _)
  have he (x) : R.mass x * r x = p * V.mass x := by
    rcases (R.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
      exact le_antisymm (mul_nonneg hp.le (V.nonneg _)) ((h x).trans_eq hx.symm)
    exact mul_div_cancel₀ _ hx.ne'
  let K := fun a => coins (fun i => r (L i a)) (fun i => hr _)
  obtain ⟨Q, hA, hQ⟩ := posterior A K
  have key (i : Fin b) := weighted q hp (fun f => (A.mix K).mass f * bit (f i))
    (fun f => mul_nonneg ((A.mix K).nonneg f) (bit_nonneg _)) (fun f => (Q f).map (L i)) V
    (fun x => (flag_mass A K Q hQ (L i) i r (fun a => coins_mean _ _ i) x).trans
      (by rw [hL, he]))
  exact ⟨A.mix K, Q, hA, entropy_le _ (fun i => (key i).1), fun i => (key i).1,
    fun i => (key i).2⟩

end
end DeletionCapacity.Structural.Information.Flags
