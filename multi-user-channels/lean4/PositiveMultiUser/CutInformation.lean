module

public import IndexCoding.TypeAchievability

/-!
# Finite Shannon information for a marginal-preserving cut

Laws are real probability vectors. Variables on a finite sample space
need not be surjective, or even have a specified finite output alphabet.
Entropy is expected surprisal in bits, as in `IndexCoding.entropyProfile`.
The data-processing inequality below uses the project's Shannon submodularity.
-/

@[expose] public section

noncomputable section

namespace PositiveMultiUser.UpSetCutTest

open Finset
open scoped Classical

def simplex (Ω : Type) [Fintype Ω] : Set (Ω → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

abbrev Law (Ω : Type) [Fintype Ω] := ↥(simplex Ω)

variable {Ω Ψ α β γ δ : Type} [Fintype Ω] [Fintype Ψ]

instance : CoeFun (Law Ω) (fun _ => Ω → ℝ) := ⟨Subtype.val⟩

theorem Law.zero_le (p : Law Ω) (i : Ω) : 0 ≤ p i := p.2.1 i
theorem Law.sum_eq_one (p : Law Ω) : ∑ i, p i = 1 := p.2.2

instance Law.compact : CompactSpace (Law Ω) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : Ω → ℝ)) (b := 1)).of_isClosed_subset
  · have he : simplex Ω = {p : Ω → ℝ | 0 ≤ p} ∩ {p : Ω → ℝ | ∑ i, p i = 1} := rfl
    rw [he]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro f hf
    exact ⟨hf.1, fun i => (single_le_sum (f := f) (fun i _ => hf.1 i) (mem_univ i)).trans hf.2.le⟩

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω :=
  ⟨fun _ => (Fintype.card Ω : ℝ)⁻¹, fun _ => by positivity, by
    simp [Fintype.card_ne_zero]⟩

def prodLaw (p : Law Ω) (q : Law Ψ) : Law (Ω × Ψ) :=
  ⟨fun w => p w.1 * q w.2, fun w => mul_nonneg (p.zero_le _) (q.zero_le _), by
    simp only [Fintype.sum_prod_type, ← mul_sum, q.sum_eq_one, mul_one, p.sum_eq_one]⟩

def expected (p : Law Ω) (f : Ω → ℝ) := ∑ w, p w * f w

def mass (p : Law Ω) (X : Ω → α) (x : α) := ∑ w ∈ univ.filter (fun w => X w = x), p w

def H (p : Law Ω) (X : Ω → α) :=
  -expected p fun w => Real.logb 2 (mass p X (X w))

def info (p : Law Ω) (X : Ω → α) (Y : Ω → β) :=
  H p X + H p Y - H p (fun w => (X w, Y w))

variable (p : Law Ω) (q : Law Ψ)

def push (X : Ω → Ψ) : Law Ψ :=
  ⟨mass p X, fun _ => sum_nonneg fun _ _ => p.zero_le _,
    (sum_fiberwise univ X p).trans p.sum_eq_one⟩

theorem push_apply (X : Ω → Ψ) (x : Ψ) : push p X x = mass p X x := rfl

theorem expected_map (X : Ω → Ψ) (f : Ψ → ℝ) :
    expected (push p X) f = expected p (fun w => f (X w)) := by
  unfold expected
  rw [← sum_fiberwise univ X (fun w => p w * f (X w))]
  refine sum_congr rfl fun x _ => ?_
  rw [push_apply, mass, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

theorem mass_expected (X : Ω → α) (x : α) :
    mass p X x = expected p (fun w => if X w = x then 1 else 0) := by
  simp [mass, expected, sum_filter]

theorem H_map (X : Ω → Ψ) (Y : Ψ → α) :
    H (push p X) Y = H p (fun w => Y (X w)) := by
  have hm (y) : mass (push p X) Y y = mass p (fun w => Y (X w)) y := by
    rw [mass_expected, expected_map, mass_expected]
  simp only [H, expected_map, hm]

theorem H_congr (X : Ω → α) (Y : Ω → β) (h : ∀ i k, X i = X k ↔ Y i = Y k) :
    H p X = H p Y := by
  have hm (i) : mass p X (X i) = mass p Y (Y i) := by
    unfold mass
    apply sum_congr _ fun _ _ => rfl
    ext k
    simp only [mem_filter, h]
  simp only [H, hm]

theorem H_const (x : α) : H p (fun _ => x) = 0 := by
  simp [H, expected, mass, p.sum_eq_one]

theorem H_continuous [Fintype α] (X : Ω → α) : Continuous (fun p : Law Ω => H p X) := by
  have he (p : Law Ω) : H p X = ∑ x, Real.negMulLog (mass p X x) / Real.log 2 := by
    unfold H
    rw [← expected_map p X (fun x => Real.logb 2 (mass p X x)), expected, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [push_apply, Real.negMulLog_eq_neg, Real.logb]
    ring
  simp_rw [he]
  refine continuous_finsetSum _ fun x _ => Continuous.div_const (Real.continuous_negMulLog.comp ?_) _
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

private theorem profile_eq {n : ℕ} (T : Ω → Fin n → γ) (S : Finset (Fin n)) (X : Ω → α)
    (h : ∀ i k, (∀ j ∈ S, T i j = T k j) ↔ X i = X k) :
    IndexCoding.entropyProfile p T S = H p X := by
  unfold IndexCoding.entropyProfile H expected mass
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hf : univ.filter (fun k => ∀ j ∈ S, T k j = T i j) =
      univ.filter (fun k => X k = X i) := by ext k; simp only [mem_filter, h]
  rw [hf]

theorem info_comm (X : Ω → α) (Y : Ω → β) : info p X Y = info p Y X := by
  rw [info, info, add_comm (H p X)]
  rw [H_congr p (fun w => (X w, Y w)) (fun w => (Y w, X w)) (by simp [and_comm])]

/-- The coarser variable is specified by a fiber implication; no inverse
or positive-probability assumption is required on the rest of its range. -/
theorem info_mono_left (X : Ω → α) (X' : Ω → γ) (Y : Ω → β)
    (h : ∀ i k, X' i = X' k → X i = X k) : info p X Y ≤ info p X' Y := by
  let T (w : Ω) : Fin 3 → α ⊕ β ⊕ γ :=
    ![.inl (X w), .inr (.inl (Y w)), .inr (.inr (X' w))]
  have he : IndexCoding.entropyProfile p T ∈ IndexCoding.entropyCone 3 :=
    subset_closure (show IndexCoding.entropyProfile p T ∈ IndexCoding.entropicProfiles 3 from
      ⟨Ω, _, inferInstance, p, T, p.zero_le, p.sum_eq_one, rfl⟩)
  have hs := IndexCoding.entropyCone_submod he {0, 1} {0, 2}
  have hu : ({0, 1} ∪ {0, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hi : ({0, 1} ∩ {0, 2} : Finset (Fin 3)) = {0} := by decide
  rw [hu, hi, profile_eq p T {0, 1, 2} (fun w => (X' w, Y w)) (by
    intro i k
    simp [T]
    exact ⟨fun hh => ⟨hh.2.2, hh.2.1⟩, fun hh => ⟨h i k hh.1, hh.2, hh.1⟩⟩),
    profile_eq p T {0} X (by simp [T]),
    profile_eq p T {0, 1} (fun w => (X w, Y w)) (by simp [T]),
    profile_eq p T {0, 2} X' (by
      intro i k
      simp [T]
      exact h i k)] at hs
  unfold info
  linarith

theorem info_mono (X : Ω → α) (Y : Ω → β) (X' : Ω → γ) (Y' : Ω → δ)
    (hx : ∀ i k, X' i = X' k → X i = X k) (hy : ∀ i k, Y' i = Y' k → Y i = Y k) :
    info p X Y ≤ info p X' Y' := by
  refine (info_mono_left p X X' Y hx).trans ?_
  rw [info_comm p X' Y, info_comm p X' Y']
  exact info_mono_left p Y Y' X' hy

theorem info_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ info p X Y := by
  have h := info_mono_left p (fun _ => ()) X Y (by simp)
  rw [info, H_const, H_congr p (fun w => ((), Y w)) Y (by simp), zero_add, sub_self] at h
  exact h

theorem mass_pos (X : Ω → α) {w : Ω} (h : p w ≠ 0) : 0 < mass p X (X w) :=
  ((p.zero_le w).lt_of_ne h.symm).trans_le
    (single_le_sum (f := p) (fun i _ => p.zero_le i) (by simp))

/-- A constant likelihood ratio on the observed atoms is enough. Atoms
of zero sample mass contribute zero, even when their logarithms vanish. -/
theorem info_of_ratio (X : Ω → α) (Y : Ω → β) {c : ℝ} (hc : 0 < c)
    (hr : ∀ w, mass p (fun z => (X z, Y z)) (X w, Y w) =
      c * (mass p X (X w) * mass p Y (Y w))) :
    info p X Y = Real.logb 2 c := by
  have ht (w) :
      p w * Real.logb 2 (mass p (fun z => (X z, Y z)) (X w, Y w)) =
        p w * Real.logb 2 c + p w * Real.logb 2 (mass p X (X w)) +
        p w * Real.logb 2 (mass p Y (Y w)) := by
    by_cases h : p w = 0
    · simp [h]
    have hx := (mass_pos p X h).ne'
    have hy := (mass_pos p Y h).ne'
    rw [hr, Real.logb_mul hc.ne' (mul_ne_zero hx hy), Real.logb_mul hx hy]
    ring
  simp only [info, H, expected, ht, sum_add_distrib, ← sum_mul, p.sum_eq_one]
  ring

theorem expected_fst (f : Ω → ℝ) :
    expected (prodLaw p q) (fun w => f w.1) = expected p f := by
  simp only [expected, prodLaw, Fintype.sum_prod_type, ← sum_mul, ← mul_sum, q.sum_eq_one, mul_one]

theorem expected_snd (f : Ψ → ℝ) :
    expected (prodLaw p q) (fun w => f w.2) = expected q f := by
  simp only [expected, prodLaw, Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul,
    p.sum_eq_one, one_mul]

theorem mass_fst (X : Ω → α) (x : α) :
    mass (prodLaw p q) (fun w => X w.1) x = mass p X x := by
  rw [mass_expected, mass_expected]
  exact expected_fst p q (fun i => if X i = x then 1 else 0)

theorem mass_snd (Y : Ψ → β) (y : β) :
    mass (prodLaw p q) (fun w => Y w.2) y = mass q Y y := by
  rw [mass_expected, mass_expected]
  exact expected_snd p q (fun i => if Y i = y then 1 else 0)

theorem mass_prod (X : Ω → α) (Y : Ψ → β) (x : α) (y : β) :
    mass (prodLaw p q) (fun w => (X w.1, Y w.2)) (x, y) = mass p X x * mass q Y y := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodLaw]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hi : X i = x <;> by_cases hk : Y k = y <;> simp [hi, hk]

theorem mass_mixture (X : Ω → Ψ → α) (x : α) :
    mass (prodLaw p q) (fun w => X w.1 w.2) x = ∑ b, p b * mass q (X b) x := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodLaw, mul_sum, mul_ite_zero]

theorem H_prod (X : Ω → α) (Y : Ψ → β) :
    H (prodLaw p q) (fun w => (X w.1, Y w.2)) = H p X + H q Y := by
  have h := info_of_ratio (prodLaw p q) (fun w => X w.1) (fun w => Y w.2)
    (show (0 : ℝ) < 1 by norm_num) (fun w => by rw [mass_prod, mass_fst, mass_snd, one_mul])
  have hX : H (prodLaw p q) (fun w => X w.1) = H p X := by
    simp only [H, mass_fst]
    exact congrArg Neg.neg (expected_fst p q (fun i => Real.logb 2 (mass p X (X i))))
  have hY : H (prodLaw p q) (fun w => Y w.2) = H q Y := by
    simp only [H, mass_snd]
    exact congrArg Neg.neg (expected_snd p q (fun i => Real.logb 2 (mass q Y (Y i))))
  rw [info, hX, hY, Real.logb_one, sub_eq_zero] at h
  exact h.symm

/-! ## Two independent randomizers with a shared fair bit -/

abbrev Bit := Fin 2

def common (p : Law Ω) : Law (Bit × Ω × Ω) := prodLaw (uniform Bit) (prodLaw p p)

def readL (X : Bit → Ω → α) (w : Bit × Ω × Ω) := X w.1 w.2.1
def readR (X : Bit → Ω → α) (w : Bit × Ω × Ω) := X w.1 w.2.2

theorem common_left (X : Bit → Ω → α) (x : α) :
    mass (common p) (readL X) x = ∑ b, (1 / 2 : ℝ) * mass p (X b) x := by
  unfold common readL
  rw [mass_mixture (X := fun b (z : Ω × Ω) => X b z.1)]
  simp [uniform, Bit, mass_fst, one_div]

theorem common_right (X : Bit → Ω → α) (x : α) :
    mass (common p) (readR X) x = ∑ b, (1 / 2 : ℝ) * mass p (X b) x := by
  unfold common readR
  rw [mass_mixture (X := fun b (z : Ω × Ω) => X b z.2)]
  simp [uniform, Bit, mass_snd, one_div]

theorem common_pair (X : Bit → Ω → α) (x y : α) :
    mass (common p) (fun w => (readL X w, readR X w)) (x, y) =
      ∑ b, (1 / 2 : ℝ) * (mass p (X b) x * mass p (X b) y) := by
  unfold common readL readR
  rw [mass_mixture (X := fun b (z : Ω × Ω) => (X b z.1, X b z.2))]
  simp [uniform, Bit, mass_prod, one_div]

/-- Each side recovers the bit, so the observed joint atoms are twice
the product of their marginal masses. -/
theorem info_recovered (X : Bit → Ω → α)
    (hr : ∀ b c i k, X b i = X c k → b = c) :
    info (common p) (readL X) (readR X) = 1 := by
  have zero (b c : Bit) (h : c ≠ b) (i : Ω) : mass p (X c) (X b i) = 0 := by
    have ht (k) : X c k ≠ X b i := fun he => h (hr c b k i he)
    simp [mass, ht]
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  apply info_of_ratio _ _ _ (by norm_num)
  rintro ⟨b, i, k⟩
  rw [common_pair, common_left, common_right]
  simp only [readL, readR]
  rw [sum_eq_single_of_mem b (mem_univ _) (fun c _ h => by rw [zero b c h, zero_mul, mul_zero]),
    sum_eq_single_of_mem b (mem_univ _) (fun c _ h => by rw [zero b c h, mul_zero]),
    sum_eq_single_of_mem b (mem_univ _) (fun c _ h => by rw [zero b c h, mul_zero])]
  ring

/-- If each conditional observation law is independent of the bit,
the two observations are independent without conditioning. -/
theorem info_hidden (X : Bit → Ω → α)
    (hh : ∀ b c x, mass p (X b) x = mass p (X c) x) :
    info (common p) (readL X) (readR X) = 0 := by
  rw [← Real.logb_one (b := 2)]
  apply info_of_ratio _ _ _ zero_lt_one
  intro w
  rw [common_pair, common_left, common_right]
  have h (b x) : mass p (X b) x = mass p (X 0) x := hh _ _ _
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem mass_uniform_perm [Nonempty Ω] (X Y : Ω → α) (e : Equiv.Perm Ω)
    (he : ∀ i, X i = Y (e i)) (x : α) :
    mass (uniform Ω) X x = mass (uniform Ω) Y x := by
  unfold mass
  refine sum_equiv e (fun i => ?_) (fun _ _ => rfl)
  simp [he]

#print axioms Law.zero_le
#print axioms Law.sum_eq_one
#print axioms Law.compact
#print axioms push_apply
#print axioms expected_map
#print axioms mass_expected
#print axioms H_map
#print axioms H_congr
#print axioms H_const
#print axioms H_continuous
#print axioms profile_eq
#print axioms info_comm
#print axioms info_mono_left
#print axioms info_mono
#print axioms info_nonneg
#print axioms mass_pos
#print axioms info_of_ratio
#print axioms expected_fst
#print axioms expected_snd
#print axioms mass_fst
#print axioms mass_snd
#print axioms mass_prod
#print axioms mass_mixture
#print axioms H_prod
#print axioms common_left
#print axioms common_right
#print axioms common_pair
#print axioms info_recovered
#print axioms info_hidden
#print axioms mass_uniform_perm

end PositiveMultiUser.UpSetCutTest
