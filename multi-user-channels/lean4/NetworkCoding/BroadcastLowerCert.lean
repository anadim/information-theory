module

public import K2.Defs

/-!
# Certified computable lower bounds for broadcast sum capacity

Provides an elementary finite-sum outer-code achievability lemma (Chebyshev +
Hamming-ball union bound averaged over uniform outer encoders, using only
`Fintype.prod_sum` and `K2.inCapacityRegion_of_step`) together with a primitive
recursive enumerator `certSumLower : K2.RationalDMBC → ℕ → K2.RatRep` whose
outputs are always `≤ K2.SumCapacity W` and approach `K2.SumCapacity W` from
below arbitrarily closely. Internally defines a self-contained base-`d` digit
bijection `decodeDigits : Fin (d ^ n) ≃ (Fin n → Fin d)` for code table encoding.
-/

@[expose] public section

namespace NetworkCoding.BroadcastLowerCert

open scoped BigOperators Classical

/-! ## Base-`d` digit bijection -/

/-- Recursive base-`d` encoding of `x : Fin n → Fin d` into `ℕ`. -/
def encodeDigitsNat (d : ℕ) : ∀ {n : ℕ}, (Fin n → Fin d) → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).val + d * encodeDigitsNat d (fun i => x i.succ)

lemma encodeDigitsNat_lt {d : ℕ} (hd : 0 < d) :
    ∀ {n : ℕ} (x : Fin n → Fin d), encodeDigitsNat d x < d ^ n
  | 0, _ => by simp [encodeDigitsNat]
  | n + 1, x => by
    have ih := encodeDigitsNat_lt hd (fun i : Fin n => x i.succ)
    have h0 := (x 0).isLt
    simp only [encodeDigitsNat, pow_succ']
    calc (x 0).val + d * encodeDigitsNat d (fun i => x i.succ)
        < d + d * encodeDigitsNat d (fun i => x i.succ) := by omega
      _ = d * (encodeDigitsNat d (fun i => x i.succ) + 1) := by ring
      _ ≤ d * d ^ n := Nat.mul_le_mul_left d ih

/-- Extract digit `i` of `c : ℕ` in base `d`. -/
def digitOf (d : ℕ) (hd : 0 < d) (c : ℕ) (i : ℕ) : Fin d :=
  ⟨(c / d ^ i) % d, Nat.mod_lt _ hd⟩

lemma digitOf_encodeDigitsNat {d : ℕ} (hd : 0 < d) :
    ∀ {n : ℕ} (x : Fin n → Fin d) (i : Fin n),
      digitOf d hd (encodeDigitsNat d x) i.val = x i
  | 0, _, i => i.elim0
  | n + 1, x, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [digitOf, encodeDigitsNat, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt]
    · have ih := digitOf_encodeDigitsNat hd (fun k : Fin n => x k.succ) j
      apply Fin.ext
      have hdiv :
          (encodeDigitsNat d x) / d ^ (j.succ : ℕ) =
            (encodeDigitsNat d (fun k : Fin n => x k.succ)) / d ^ (j : ℕ) := by
        simp only [encodeDigitsNat, Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt (x 0).isLt, zero_add]
      simpa only [digitOf, hdiv] using congrArg Fin.val ih

lemma encodeDigitsNat_digitOf {d : ℕ} (hd : 0 < d) :
    ∀ {n : ℕ} {c : ℕ}, c < d ^ n →
      encodeDigitsNat d (fun i : Fin n => digitOf d hd c i.val) = c
  | 0, c, hc => by
    simp only [pow_zero] at hc
    simp [encodeDigitsNat]; omega
  | n + 1, c, hc => by
    have hq : c / d < d ^ n := by
      rw [Nat.div_lt_iff_lt_mul hd]
      simpa [pow_succ, Nat.mul_comm] using hc
    have hshift :
        (fun i : Fin n => digitOf d hd c i.succ.val) =
          (fun i : Fin n => digitOf d hd (c / d) i.val) := by
      funext i
      apply Fin.ext
      simp only [digitOf, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    simp only [encodeDigitsNat, digitOf, Fin.val_zero, pow_zero, Nat.div_one]
    change c % d + d * encodeDigitsNat d (fun i : Fin n => digitOf d hd c i.succ.val) = c
    rw [hshift, encodeDigitsNat_digitOf hd hq, Nat.mod_add_div]

/-- Base-`d` bijection `Fin (d ^ n) ≃ (Fin n → Fin d)` with explicit `(c / d ^ i) % d` digits. -/
def decodeDigits (d : ℕ) (hd : 0 < d) (n : ℕ) : Fin (d ^ n) ≃ (Fin n → Fin d) where
  toFun c i := digitOf d hd c.val i.val
  invFun x := ⟨encodeDigitsNat d x, encodeDigitsNat_lt hd x⟩
  left_inv c := Fin.ext (encodeDigitsNat_digitOf hd c.isLt)
  right_inv x := funext fun i => digitOf_encodeDigitsNat hd x i

@[simp] lemma decodeDigits_apply_val {d : ℕ} (hd : 0 < d) (n : ℕ)
    (c : Fin (d ^ n)) (i : Fin n) :
    (decodeDigits d hd n c i).val = (c.val / d ^ i.val) % d := rfl

/-! ## Finite-sum outer-code achievability -/

section OuterCode

/-- Hamming distance between two `k`-tuples. -/
def hammingDist {α : Type*} [DecidableEq α] {k : ℕ} (u v : Fin k → α) : ℕ :=
  (Finset.univ.filter fun j : Fin k => u j ≠ v j).card

/-- Trivial Hamming ball volume bound `|Ball(c, t)| ≤ 2 ^ k * A ^ t`. -/
lemma hammingBall_card_le {k A : ℕ} (hA : 0 < A) (c : Fin k → Fin A) (t : ℕ) :
    (Finset.univ.filter fun w : Fin k → Fin A => hammingDist w c ≤ t).card ≤ 2 ^ k * A ^ t := by
  let Sset := Finset.univ.filter fun S : Finset (Fin k) => S.card ≤ t
  let fiber (S : Finset (Fin k)) :=
    Finset.univ.filter fun w : Fin k → Fin A =>
      (Finset.univ.filter fun j : Fin k => w j ≠ c j) = S
  have hsub : (Finset.univ.filter fun w : Fin k → Fin A => hammingDist w c ≤ t) ⊆
      Sset.biUnion fiber := by
    intro w hw
    have hw' : (Finset.univ.filter fun j : Fin k => w j ≠ c j).card ≤ t :=
      (Finset.mem_filter.mp hw).2
    exact Finset.mem_biUnion.mpr
      ⟨Finset.univ.filter fun j => w j ≠ c j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfib : ∀ S ∈ Sset, (fiber S).card ≤ A ^ t := by
    intro S hS
    have hcard : S.card ≤ t := (Finset.mem_filter.mp hS).2
    let φ : (Fin k → Fin A) → (↥S → Fin A) := fun w j => w j.1
    have hinj : Set.InjOn φ (fiber S) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have h1 : (Finset.univ.filter fun j => w₁ j ≠ c j) = S := (Finset.mem_filter.mp hw₁).2
      have h2 : (Finset.univ.filter fun j => w₂ j ≠ c j) = S := (Finset.mem_filter.mp hw₂).2
      funext j
      by_cases hj : j ∈ S
      · exact congrFun hEq ⟨j, hj⟩
      · have hw1j : w₁ j = c j := by
          by_contra hne
          exact hj (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hw2j : w₂ j = c j := by
          by_contra hne
          exact hj (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hw1j, hw2j]
    have hle : (fiber S).card ≤ Fintype.card (↥S → Fin A) := by
      calc (fiber S).card = ((fiber S).image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (↥S → Fin A) := Finset.card_univ
    calc (fiber S).card ≤ Fintype.card (↥S → Fin A) := hle
      _ = A ^ S.card := by simp
      _ ≤ A ^ t := Nat.pow_le_pow_right hA hcard
  calc (Finset.univ.filter fun w : Fin k → Fin A => hammingDist w c ≤ t).card
      ≤ (Sset.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Sset, (fiber S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ Sset, A ^ t := Finset.sum_le_sum hfib
    _ = Sset.card * A ^ t := by simp
    _ ≤ (Fintype.card (Finset (Fin k))) * A ^ t :=
        Nat.mul_le_mul_right _ (by simpa using Sset.card_le_univ)
    _ = 2 ^ k * A ^ t := by simp

/-- Finite-sum Chebyshev bound for `k` i.i.d. `{0,1}`-valued indicators. -/
lemma iid_chebyshev {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (I : Ω → ℝ) (hI : ∀ ω, I ω = 0 ∨ I ω = 1)
    {δ : ℝ} (hδ : 0 < δ) (hmean : ∑ ω, q ω * I ω ≤ δ)
    {k : ℕ} (hk : 0 < k) :
    let Q : (Fin k → Ω) → ℝ := fun ωs => ∏ j : Fin k, q (ωs j)
    let t : ℕ := Nat.floor (2 * δ * (k : ℝ))
    ∑ ωs : Fin k → Ω,
      (if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0) ≤
      1 / (δ * (k : ℝ)) := by
  intro Q t
  set p : ℝ := ∑ ω, q ω * I ω
  have hQ_nn : ∀ ωs, 0 ≤ Q ωs := fun ωs => Finset.prod_nonneg fun j _ => hq_nn _
  have hI_sq : ∀ ω, I ω * I ω = I ω := fun ω => by rcases hI ω with h | h <;> simp [h]
  have hI_nn : ∀ ω, 0 ≤ I ω := fun ω => by rcases hI ω with h | h <;> linarith
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun ω _ => mul_nonneg (hq_nn ω) (hI_nn ω)
  have hzero : ∑ ω, q ω * (I ω - p) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, p, sub_self]
  have hvar1 : ∑ ω, q ω * (I ω - p) ^ 2 ≤ p := by
    have hexp : ∀ ω, q ω * (I ω - p) ^ 2 = q ω * I ω - 2 * p * (q ω * I ω) + p ^ 2 * q ω := by
      intro ω
      rcases hI ω with h | h <;> rw [h] <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
    change p - 2 * p * p + p ^ 2 * 1 ≤ p
    nlinarith [sq_nonneg p]
  have hcross : ∀ j₁ j₂ : Fin k,
      ∑ ωs : Fin k → Ω, Q ωs * ((I (ωs j₁) - p) * (I (ωs j₂) - p)) =
        if j₁ = j₂ then ∑ ω, q ω * (I ω - p) ^ 2 else 0 := by
    intro j₁ j₂
    by_cases hEq : j₁ = j₂
    · subst hEq
      simp only [↓reduceIte]
      have hterm : ∀ ωs : Fin k → Ω,
          Q ωs * ((I (ωs j₁) - p) * (I (ωs j₁) - p)) =
            ∏ j : Fin k, (if j = j₁ then q (ωs j) * (I (ωs j) - p) ^ 2 else q (ωs j)) := by
        intro ωs
        have hprod :
            (∏ j : Fin k, if j = j₁ then q (ωs j) * (I (ωs j) - p) ^ 2 else q (ωs j)) =
            (q (ωs j₁) * (I (ωs j₁) - p) ^ 2) * ∏ j ∈ Finset.univ.erase j₁, q (ωs j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          simp [(Finset.mem_erase.mp hj).1]
        have hsplit : Q ωs = q (ωs j₁) * ∏ j ∈ Finset.univ.erase j₁, q (ωs j) := by
          simpa [Q] using (Finset.mul_prod_erase Finset.univ (fun j => q (ωs j)) (Finset.mem_univ j₁)).symm
        rw [hsplit, hprod]; ring
      simp_rw [hterm]
      rw [show (∑ ωs : Fin k → Ω,
          ∏ j : Fin k, if j = j₁ then q (ωs j) * (I (ωs j) - p) ^ 2 else q (ωs j)) =
          ∏ j : Fin k, ∑ ω : Ω, if j = j₁ then q ω * (I ω - p) ^ 2 else q ω from
        (Fintype.prod_sum fun j ω =>
          if j = j₁ then q ω * (I ω - p) ^ 2 else q ω).symm]
      rw [Finset.prod_eq_single j₁]
      · simp
      · intro j _ hne; simp [hne, hq_sum]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · simp only [hEq, ↓reduceIte]
      have hterm : ∀ ωs : Fin k → Ω,
          Q ωs * ((I (ωs j₁) - p) * (I (ωs j₂) - p)) =
            ∏ j : Fin k,
              (if j = j₁ then q (ωs j) * (I (ωs j) - p)
               else if j = j₂ then q (ωs j) * (I (ωs j) - p)
               else q (ωs j)) := by
        intro ωs
        have h1 : Q ωs = q (ωs j₁) * (q (ωs j₂) * ∏ j ∈ (Finset.univ.erase j₁).erase j₂, q (ωs j)) := by
          have ha := (Finset.mul_prod_erase Finset.univ (fun j => q (ωs j)) (Finset.mem_univ j₁)).symm
          have hmem2 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hEq, Finset.mem_univ _⟩
          have hb := (Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j => q (ωs j)) hmem2).symm
          simpa [Q, hb] using ha
        have hprod :
            (∏ j : Fin k,
              if j = j₁ then q (ωs j) * (I (ωs j) - p)
              else if j = j₂ then q (ωs j) * (I (ωs j) - p)
              else q (ωs j)) =
            (q (ωs j₁) * (I (ωs j₁) - p)) *
              ((q (ωs j₂) * (I (ωs j₂) - p)) *
                ∏ j ∈ (Finset.univ.erase j₁).erase j₂, q (ωs j)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
          simp only [↓reduceIte]
          have hmem2 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hEq, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hmem2]
          simp only [Ne.symm hEq, ↓reduceIte]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj1, hj2]
        rw [h1, hprod]; ring
      simp_rw [hterm]
      rw [show (∑ ωs : Fin k → Ω,
          ∏ j : Fin k,
            if j = j₁ then q (ωs j) * (I (ωs j) - p)
            else if j = j₂ then q (ωs j) * (I (ωs j) - p)
            else q (ωs j)) =
          ∏ j : Fin k, ∑ ω : Ω,
            if j = j₁ then q ω * (I ω - p)
            else if j = j₂ then q ω * (I ω - p)
            else q ω from
        (Fintype.prod_sum fun j ω =>
          if j = j₁ then q ω * (I ω - p)
          else if j = j₂ then q ω * (I ω - p)
          else q ω).symm]
      exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hzero])
  have hvarK :
      ∑ ωs : Fin k → Ω, Q ωs * (∑ j : Fin k, (I (ωs j) - p)) ^ 2 ≤ (k : ℝ) * δ := by
    have hsq : ∀ ωs : Fin k → Ω,
        Q ωs * (∑ j : Fin k, (I (ωs j) - p)) ^ 2 =
          ∑ j₁ : Fin k, ∑ j₂ : Fin k, Q ωs * ((I (ωs j₁) - p) * (I (ωs j₂) - p)) := by
      intro ωs
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap :
        (∑ j₁ : Fin k, ∑ ωs : Fin k → Ω, ∑ j₂ : Fin k,
            Q ωs * ((I (ωs j₁) - p) * (I (ωs j₂) - p))) =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, ∑ ωs : Fin k → Ω,
            Q ωs * ((I (ωs j₁) - p) * (I (ωs j₂) - p)) := by
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [hcross]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hvar1.trans hmean) (Nat.cast_nonneg k)
  have hmarkov :
      (δ * (k : ℝ)) ^ 2 *
          ∑ ωs : Fin k → Ω,
            (if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0) ≤
        ∑ ωs : Fin k → Ω, Q ωs * (∑ j : Fin k, (I (ωs j) - p)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ωs _ => ?_
    split_ifs with hgt
    · have hsumI : ∑ j : Fin k, I (ωs j) =
          ((Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card : ℝ) := by
        have h1 : (∑ j : Fin k, I (ωs j)) =
            ∑ j : Fin k, if I (ωs j) = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by rcases hI (ωs j) with h | h <;> simp [h]
        rw [h1, Finset.sum_boole]
      have hcard_gt : 2 * δ * (k : ℝ) < ((Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card : ℝ) := by
        have hlt1 : 2 * δ * (k : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (t : ℝ) + 1 ≤ ((Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card : ℝ) := by
          exact_mod_cast hgt
        linarith
      have hdiff : δ * (k : ℝ) ≤ ∑ j : Fin k, (I (ωs j) - p) := by
        rw [Finset.sum_sub_distrib, hsumI, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hkp : (k : ℝ) * p ≤ (k : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k)
        linarith
      have hdk_nn : 0 ≤ δ * (k : ℝ) := by positivity
      have hsq_le : (δ * (k : ℝ)) ^ 2 ≤ (∑ j : Fin k, (I (ωs j) - p)) ^ 2 := by
        nlinarith
      calc (δ * (k : ℝ)) ^ 2 * Q ωs = Q ωs * (δ * (k : ℝ)) ^ 2 := mul_comm _ _
        _ ≤ Q ωs * (∑ j : Fin k, (I (ωs j) - p)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (hQ_nn ωs)
    · rw [mul_zero]
      exact mul_nonneg (hQ_nn ωs) (sq_nonneg _)
  have hdk_pos : 0 < δ * (k : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hk)
  have hcomb :
      (δ * (k : ℝ)) ^ 2 *
          ∑ ωs : Fin k → Ω,
            (if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0) ≤
        (k : ℝ) * δ := hmarkov.trans hvarK
  rw [le_div_iff₀ hdk_pos]
  have : (δ * (k : ℝ)) *
      ((∑ ωs : Fin k → Ω,
          if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0) *
        (δ * (k : ℝ))) ≤ (δ * (k : ℝ)) * 1 := by
    calc (δ * (k : ℝ)) *
          ((∑ ωs : Fin k → Ω,
              if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0) *
            (δ * (k : ℝ)))
        = (δ * (k : ℝ)) ^ 2 *
            ∑ ωs : Fin k → Ω,
              if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card then Q ωs else 0 := by ring
      _ ≤ (k : ℝ) * δ := hcomb
      _ = (δ * (k : ℝ)) * 1 := by ring
  exact le_of_mul_le_mul_left this hdk_pos

/-- Uniform average of a one-coordinate function over `Fin M → α`. -/
lemma avg_eval_one {M : ℕ} {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (u : Fin M) (g : α → ℝ) :
    ((Fintype.card (Fin M → α) : ℝ)⁻¹) * ∑ f : Fin M → α, g (f u) =
      ((Fintype.card α : ℝ)⁻¹) * ∑ a : α, g a := by
  let e : (Fin M → α) ≃ α × ({ v : Fin M // v ≠ u } → α) :=
    { toFun := fun f => (f u, fun v => f v.1)
      invFun := fun p v => if hv : v = u then p.1 else p.2 ⟨v, hv⟩
      left_inv := fun f => by funext v; by_cases hv : v = u <;> simp [hv]
      right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun v => by simp [v.2]) }
  have hsum : ∑ f : Fin M → α, g (f u) =
      (Fintype.card ({ v : Fin M // v ≠ u } → α) : ℝ) * ∑ a : α, g a := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hval : ∀ a : α, ∀ r : { v : Fin M // v ≠ u } → α, g (e.symm (a, r) u) = g a := by
      intro a r; simp [e]
    simp_rw [hval]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin M → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card ({ v : Fin M // v ≠ u } → α) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hcard_rest_ne : (Fintype.card ({ v : Fin M // v ≠ u } → α) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ({ v : Fin M // v ≠ u } → α) := by
      rw [Fintype.card_fun]; exact pow_pos hα _
    exact ne_of_gt (Nat.cast_pos.mpr this)
  rw [hsum, hcard, mul_inv_rev]
  field_simp [hcard_rest_ne]

/-- Uniform average of a two-coordinate function over `Fin M → α` for distinct coordinates `u ≠ v`. -/
lemma avg_eval_two {M : ℕ} {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {u v : Fin M} (huv : u ≠ v) (g : α → α → ℝ) :
    ((Fintype.card (Fin M → α) : ℝ)⁻¹) * ∑ f : Fin M → α, g (f u) (f v) =
      ((Fintype.card α : ℝ)⁻¹) * ((Fintype.card α : ℝ)⁻¹) * ∑ a : α, ∑ b : α, g a b := by
  let R := { w : Fin M // w ≠ u ∧ w ≠ v }
  let e : (Fin M → α) ≃ α × α × (R → α) :=
    { toFun := fun f => (f u, f v, fun w => f w.1)
      invFun := fun p w =>
        if hu : w = u then p.1
        else if hv : w = v then p.2.1
        else p.2.2 ⟨w, hu, hv⟩
      left_inv := fun f => by
        funext w
        dsimp only
        by_cases hu : w = u
        · simp only [hu, ↓reduceDIte]
        · by_cases hv : w = v
          · subst hv; simp only [hu, ↓reduceDIte]
          · simp only [hu, hv, ↓reduceDIte]
      right_inv := fun p => by
        rcases p with ⟨a, b, r⟩
        refine Prod.ext (by simp) (Prod.ext (by simp [Ne.symm huv]) ?_)
        funext w
        simp [w.2.1, w.2.2] }
  have hsum : ∑ f : Fin M → α, g (f u) (f v) =
      (Fintype.card (R → α) : ℝ) * ∑ a : α, ∑ b : α, g a b := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hval : ∀ a b : α, ∀ r : R → α,
        g (e.symm (a, b, r) u) (e.symm (a, b, r) v) = g a b := by
      intro a b r; simp [e, Ne.symm huv]
    simp_rw [hval]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin M → α) : ℝ) =
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * (Fintype.card (R → α) : ℝ)) := by
    exact_mod_cast (Fintype.card_congr e).trans
      ((Fintype.card_prod _ _).trans (congrArg _ (Fintype.card_prod _ _)))
  have hcard_rest_ne : (Fintype.card (R → α) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (R → α) := by
      rw [Fintype.card_fun]; exact pow_pos hα _
    exact ne_of_gt (Nat.cast_pos.mpr this)
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hα)
  rw [hsum, hcard]
  field_simp [hcard_rest_ne, hα_ne]

/-- Grouping coordinates `(Fin (n * k) → α) ≃ (Fin k → Fin n → α)`. -/
def blockSplitEquiv (n k : ℕ) (α : Type*) : (Fin (n * k) → α) ≃ (Fin k → Fin n → α) :=
  ((finProdFinEquiv (m := k) (n := n)).trans (finCongr (Nat.mul_comm k n))).symm.arrowCongr
    (Equiv.refl α) |>.trans (Equiv.curry (Fin k) (Fin n) α)

lemma blockProbY_split (W : K2.RationalDMBC) (n k : ℕ)
    (x : Fin k → Fin n → Fin W.a) (y : Fin k → Fin n → Fin W.b) :
    W.blockProbY ((blockSplitEquiv n k _).symm x) ((blockSplitEquiv n k _).symm y) =
      ∏ j : Fin k, W.blockProbY (x j) (y j) := by
  unfold K2.RationalDMBC.blockProbY
  let e : Fin k × Fin n ≃ Fin (n * k) :=
    (finProdFinEquiv (m := k) (n := n)).trans (finCongr (Nat.mul_comm k n))
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  have hx : (blockSplitEquiv n k (Fin W.a)).symm x (e (j, i)) = x j i := by
    simp [blockSplitEquiv, e]
  have hy : (blockSplitEquiv n k (Fin W.b)).symm y (e (j, i)) = y j i := by
    simp [blockSplitEquiv, e]
  rw [hx, hy]

lemma blockProbZ_split (W : K2.RationalDMBC) (n k : ℕ)
    (x : Fin k → Fin n → Fin W.a) (z : Fin k → Fin n → Fin W.c) :
    W.blockProbZ ((blockSplitEquiv n k _).symm x) ((blockSplitEquiv n k _).symm z) =
      ∏ j : Fin k, W.blockProbZ (x j) (z j) := by
  unfold K2.RationalDMBC.blockProbZ
  let e : Fin k × Fin n ≃ Fin (n * k) :=
    (finProdFinEquiv (m := k) (n := n)).trans (finCongr (Nat.mul_comm k n))
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  have hx : (blockSplitEquiv n k (Fin W.a)).symm x (e (j, i)) = x j i := by
    simp [blockSplitEquiv, e]
  have hz : (blockSplitEquiv n k (Fin W.c)).symm z (e (j, i)) = z j i := by
    simp [blockSplitEquiv, e]
  rw [hx, hz]

/-- Build an outer `k`-block broadcast code from inner code `C` and outer tables `(f₁, f₂)`
using bounded-distance Hamming decoding of radius `t`. -/
noncomputable def outerCode {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (k A' B' t : ℕ) (hA' : 0 < A') (hB' : 0 < B')
    (f₁ : Fin A' → Fin k → Fin A) (f₂ : Fin B' → Fin k → Fin B) :
    K2.Code W (n * k) A' B' where
  enc u₁ u₂ := (blockSplitEquiv n k _).symm (fun j => C.enc (f₁ u₁ j) (f₂ u₂ j))
  decY y :=
    let yHat : Fin k → Fin A := fun j => C.decY (blockSplitEquiv n k _ y j)
    let S := Finset.univ.filter fun u : Fin A' => hammingDist (f₁ u) yHat ≤ t
    if h : ∃ u : Fin A', S = {u} then Classical.choose h else ⟨0, hA'⟩
  decZ z :=
    let zHat : Fin k → Fin B := fun j => C.decZ (blockSplitEquiv n k _ z j)
    let S := Finset.univ.filter fun u : Fin B' => hammingDist (f₂ u) zHat ≤ t
    if h : ∃ u : Fin B', S = {u} then Classical.choose h else ⟨0, hB'⟩

/-- Pointwise failure upper bound for `outerCode`: receiver `Y` fails only if either
the true codeword has `> t` block errors or some distinct rival lies within distance `≤ t`. -/
lemma outerCode_avgErrorY_le {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (k A' B' t : ℕ) (hA' : 0 < A') (hB' : 0 < B')
    (f₁ : Fin A' → Fin k → Fin A) (f₂ : Fin B' → Fin k → Fin B) :
    (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorY ≤
      ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
        ∑ y : Fin k → Fin n → Fin W.b,
          (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
            ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
             ∑ u₁' ∈ Finset.univ.erase u₁,
               if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) := by
  let C' := outerCode C k A' B' t hA' hB' f₁ f₂
  have hAB' : (0 : ℝ) < ((A' * B' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA' hB')
  have h1 : (1 : ℝ) = ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ _u₁ : Fin A', ∑ _u₂ : Fin B', (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hAB')]
  change 1 - C'.avgSuccessY ≤ _
  conv_lhs => rw [h1, K2.Code.avgSuccessY]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u₁ _ => ?_) (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u₂ _ => ?_
  have hsumP : ∑ y : Fin k → Fin n → Fin W.b,
      ∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j) = 1 := by
    rw [← Fintype.prod_sum]
    simp [W.sum_blockProbY]
  have hsucc :
      C'.successProbY u₁ u₂ =
        ∑ y : Fin k → Fin n → Fin W.b,
          if C'.decY ((blockSplitEquiv n k _).symm y) = u₁
          then ∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)
          else 0 := by
    unfold K2.Code.successProbY
    rw [← Equiv.sum_comp (blockSplitEquiv n k (Fin W.b)).symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [C', outerCode, blockProbY_split]
  conv_lhs => rw [← hsumP, hsucc, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  set P := ∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ => W.blockProbY_nonneg _ _
  set yHat : Fin k → Fin A := fun j => C.decY (y j)
  by_cases hdec : C'.decY ((blockSplitEquiv n k _).symm y) = u₁
  · simp only [hdec, ↓reduceIte, sub_self]
    refine mul_nonneg hP_nn (add_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
  · simp only [hdec, ↓reduceIte, sub_zero]
    -- Since `decY ≠ u₁`, either `hammingDist (f₁ u₁) yHat > t` or some `u₁' ≠ u₁` has distance `≤ t`.
    have hbad : t < hammingDist (f₁ u₁) yHat ∨
        ∃ u₁' ∈ Finset.univ.erase u₁, hammingDist (f₁ u₁') yHat ≤ t := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hle, hfar⟩
      have hS : (Finset.univ.filter fun u : Fin A' => hammingDist (f₁ u) yHat ≤ t) = {u₁} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hu
          by_contra hne
          exact absurd hu (not_le.mpr (hfar u (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
        · rintro rfl; exact hle
      have hex : ∃ u : Fin A',
          (Finset.univ.filter fun u : Fin A' => hammingDist (f₁ u) yHat ≤ t) = {u} := ⟨u₁, hS⟩
      have hchoose : Classical.choose hex = u₁ :=
        (Finset.singleton_injective (hS.symm.trans (Classical.choose_spec hex))).symm
      have hdec_eq : C'.decY ((blockSplitEquiv n k _).symm y) = u₁ := by
        change (if h : ∃ u : Fin A',
            (Finset.univ.filter fun u : Fin A' =>
              hammingDist (f₁ u) (fun j => C.decY (blockSplitEquiv n k _ ((blockSplitEquiv n k _).symm y) j)) ≤ t) = {u}
          then Classical.choose h else ⟨0, hA'⟩) = u₁
        simp only [Equiv.apply_symm_apply]
        change (if h : ∃ u : Fin A',
            (Finset.univ.filter fun u : Fin A' => hammingDist (f₁ u) yHat ≤ t) = {u}
          then Classical.choose h else ⟨0, hA'⟩) = u₁
        simp only [hex, ↓reduceDIte, hchoose]
      exact hdec hdec_eq
    have hge1 : (1 : ℝ) ≤
        (if t < hammingDist (f₁ u₁) yHat then (1 : ℝ) else 0) +
        ∑ u₁' ∈ Finset.univ.erase u₁,
          if hammingDist (f₁ u₁') yHat ≤ t then (1 : ℝ) else 0 := by
      rcases hbad with hgt | ⟨u₁', hu₁', hle'⟩
      · have hsum_nn : 0 ≤ ∑ u₁' ∈ Finset.univ.erase u₁,
            if hammingDist (f₁ u₁') yHat ≤ t then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        simp only [hgt, ↓reduceIte]
        linarith
      · have h1_nn : 0 ≤ if t < hammingDist (f₁ u₁) yHat then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hsingle : (1 : ℝ) ≤ ∑ u₁' ∈ Finset.univ.erase u₁,
            if hammingDist (f₁ u₁') yHat ≤ t then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun u : Fin A' => if hammingDist (f₁ u) yHat ≤ t then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hu₁'
          simpa [hle'] using this
        linarith
    calc P = P * 1 := (mul_one P).symm
      _ ≤ P * ((if t < hammingDist (f₁ u₁) yHat then (1 : ℝ) else 0) +
          ∑ u₁' ∈ Finset.univ.erase u₁,
            if hammingDist (f₁ u₁') yHat ≤ t then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hge1 hP_nn

/-- Pointwise failure upper bound for `outerCode` at receiver `Z`. -/
lemma outerCode_avgErrorZ_le {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (k A' B' t : ℕ) (hA' : 0 < A') (hB' : 0 < B')
    (f₁ : Fin A' → Fin k → Fin A) (f₂ : Fin B' → Fin k → Fin B) :
    (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorZ ≤
      ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
        ∑ z : Fin k → Fin n → Fin W.c,
          (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
            ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
             ∑ u₂' ∈ Finset.univ.erase u₂,
               if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) := by
  let C' := outerCode C k A' B' t hA' hB' f₁ f₂
  have hAB' : (0 : ℝ) < ((A' * B' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA' hB')
  have h1 : (1 : ℝ) = ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ _u₁ : Fin A', ∑ _u₂ : Fin B', (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hAB')]
  change 1 - C'.avgSuccessZ ≤ _
  conv_lhs => rw [h1, K2.Code.avgSuccessZ]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u₁ _ => ?_) (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u₂ _ => ?_
  have hsumP : ∑ z : Fin k → Fin n → Fin W.c,
      ∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j) = 1 := by
    rw [← Fintype.prod_sum]
    simp [W.sum_blockProbZ]
  have hsucc :
      C'.successProbZ u₁ u₂ =
        ∑ z : Fin k → Fin n → Fin W.c,
          if C'.decZ ((blockSplitEquiv n k _).symm z) = u₂
          then ∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)
          else 0 := by
    unfold K2.Code.successProbZ
    rw [← Equiv.sum_comp (blockSplitEquiv n k (Fin W.c)).symm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [C', outerCode, blockProbZ_split]
  conv_lhs => rw [← hsumP, hsucc, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  set P := ∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ => W.blockProbZ_nonneg _ _
  set zHat : Fin k → Fin B := fun j => C.decZ (z j)
  by_cases hdec : C'.decZ ((blockSplitEquiv n k _).symm z) = u₂
  · simp only [hdec, ↓reduceIte, sub_self]
    refine mul_nonneg hP_nn (add_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
  · simp only [hdec, ↓reduceIte, sub_zero]
    have hbad : t < hammingDist (f₂ u₂) zHat ∨
        ∃ u₂' ∈ Finset.univ.erase u₂, hammingDist (f₂ u₂') zHat ≤ t := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hle, hfar⟩
      have hS : (Finset.univ.filter fun u : Fin B' => hammingDist (f₂ u) zHat ≤ t) = {u₂} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hu
          by_contra hne
          exact absurd hu (not_le.mpr (hfar u (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
        · rintro rfl; exact hle
      have hex : ∃ u : Fin B',
          (Finset.univ.filter fun u : Fin B' => hammingDist (f₂ u) zHat ≤ t) = {u} := ⟨u₂, hS⟩
      have hchoose : Classical.choose hex = u₂ :=
        (Finset.singleton_injective (hS.symm.trans (Classical.choose_spec hex))).symm
      have hdec_eq : C'.decZ ((blockSplitEquiv n k _).symm z) = u₂ := by
        change (if h : ∃ u : Fin B',
            (Finset.univ.filter fun u : Fin B' =>
              hammingDist (f₂ u) (fun j => C.decZ (blockSplitEquiv n k _ ((blockSplitEquiv n k _).symm z) j)) ≤ t) = {u}
          then Classical.choose h else ⟨0, hB'⟩) = u₂
        simp only [Equiv.apply_symm_apply]
        change (if h : ∃ u : Fin B',
            (Finset.univ.filter fun u : Fin B' => hammingDist (f₂ u) zHat ≤ t) = {u}
          then Classical.choose h else ⟨0, hB'⟩) = u₂
        simp only [hex, ↓reduceDIte, hchoose]
      exact hdec hdec_eq
    have hge1 : (1 : ℝ) ≤
        (if t < hammingDist (f₂ u₂) zHat then (1 : ℝ) else 0) +
        ∑ u₂' ∈ Finset.univ.erase u₂,
          if hammingDist (f₂ u₂') zHat ≤ t then (1 : ℝ) else 0 := by
      rcases hbad with hgt | ⟨u₂', hu₂', hle'⟩
      · have hsum_nn : 0 ≤ ∑ u₂' ∈ Finset.univ.erase u₂,
            if hammingDist (f₂ u₂') zHat ≤ t then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        simp only [hgt, ↓reduceIte]; linarith
      · have h1_nn : 0 ≤ if t < hammingDist (f₂ u₂) zHat then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hsingle : (1 : ℝ) ≤ ∑ u₂' ∈ Finset.univ.erase u₂,
            if hammingDist (f₂ u₂') zHat ≤ t then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun u : Fin B' => if hammingDist (f₂ u) zHat ≤ t then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hu₂'
          simpa [hle'] using this
        linarith
    calc P = P * 1 := (mul_one P).symm
      _ ≤ P * ((if t < hammingDist (f₂ u₂) zHat then (1 : ℝ) else 0) +
          ∑ u₂' ∈ Finset.univ.erase u₂,
            if hammingDist (f₂ u₂') zHat ≤ t then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hge1 hP_nn

/-- Helper: the `Y`-channel Chebyshev bound for `k` i.i.d. uses of `C`. -/
lemma chebyshev_Y {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (hA : 0 < A) (hB : 0 < B)
    {δ : ℝ} (hδ : 0 < δ) (hY : C.avgErrorY ≤ δ) {k : ℕ} (hk : 0 < k) :
    let t := Nat.floor (2 * δ * (k : ℝ))
    ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
      ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
        (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
          (if t < hammingDist m₁ (fun j => C.decY (y j)) then (1 : ℝ) else 0) ≤
      1 / (δ * (k : ℝ)) := by
  intro t
  let Ω := Fin A × Fin B × (Fin n → Fin W.b)
  let q : Ω → ℝ := fun ω => ((A * B : ℕ) : ℝ)⁻¹ * W.blockProbY (C.enc ω.1 ω.2.1) ω.2.2
  let I : Ω → ℝ := fun ω => if C.decY ω.2.2 = ω.1 then 0 else 1
  have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA hB)
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => mul_nonneg (by positivity) (W.blockProbY_nonneg _ _)
  have hq_sum : ∑ ω : Ω, q ω = 1 := by
    simp only [Ω, q, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp_rw [W.sum_blockProbY]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hAB_pos)]
  have hI : ∀ ω, I ω = 0 ∨ I ω = 1 := fun ω => by dsimp [I]; split_ifs <;> simp
  have hmean : ∑ ω : Ω, q ω * I ω ≤ δ := by
    have heq : ∑ ω : Ω, q ω * I ω = C.avgErrorY := by
      have h1 : (1 : ℝ) = ∑ ω : Ω, q ω := hq_sum.symm
      have hsucc : C.avgSuccessY = ∑ ω : Ω, q ω * (1 - I ω) := by
        simp only [K2.Code.avgSuccessY, K2.Code.successProbY, Ω, q, I, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : C.decY y = m₁ <;> simp [h]
      rw [K2.Code.avgErrorY, h1, hsucc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rwa [heq]
  have hcheb := iid_chebyshev q hq_nn hq_sum I hI hδ hmean hk
  let e : (Fin k → Ω) ≃ (Fin k → Fin A) × (Fin k → Fin B) × (Fin k → Fin n → Fin W.b) :=
    { toFun := fun ωs => (fun j => (ωs j).1, fun j => (ωs j).2.1, fun j => (ωs j).2.2)
      invFun := fun p j => (p.1 j, p.2.1 j, p.2.2 j)
      left_inv := fun ωs => by funext j; simp
      right_inv := fun ⟨m₁, m₂, y⟩ => by rfl }
  have hcard :
      ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) =
        (((A * B : ℕ) : ℝ)⁻¹) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow,
      mul_inv, inv_pow]
  have hLHS :
      ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
        ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
          (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
            (if t < hammingDist m₁ (fun j => C.decY (y j)) then (1 : ℝ) else 0) =
      ∑ ωs : Fin k → Ω,
        if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card
        then ∏ j : Fin k, q (ωs j) else 0 := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∏ j : Fin k, q (e.symm (m₁, m₂, y) j) =
        (((A * B : ℕ) : ℝ)⁻¹) ^ k * ∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j) := by
      simp [q, e, Finset.prod_mul_distrib]
    have hfilt : (Finset.univ.filter fun j : Fin k => I (e.symm (m₁, m₂, y) j) = 1) =
        (Finset.univ.filter fun j : Fin k => m₁ j ≠ C.decY (y j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, e]
      by_cases h : C.decY (y j) = m₁ j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hprod, hfilt]
    unfold hammingDist
    split_ifs <;> ring
  rw [hLHS]
  exact hcheb

/-- Helper: the `Z`-channel Chebyshev bound for `k` i.i.d. uses of `C`. -/
lemma chebyshev_Z {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (hA : 0 < A) (hB : 0 < B)
    {δ : ℝ} (hδ : 0 < δ) (hZ : C.avgErrorZ ≤ δ) {k : ℕ} (hk : 0 < k) :
    let t := Nat.floor (2 * δ * (k : ℝ))
    ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
      ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
        (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
          (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0) ≤
      1 / (δ * (k : ℝ)) := by
  intro t
  let Ω := Fin A × Fin B × (Fin n → Fin W.c)
  let q : Ω → ℝ := fun ω => ((A * B : ℕ) : ℝ)⁻¹ * W.blockProbZ (C.enc ω.1 ω.2.1) ω.2.2
  let I : Ω → ℝ := fun ω => if C.decZ ω.2.2 = ω.2.1 then 0 else 1
  have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA hB)
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => mul_nonneg (by positivity) (W.blockProbZ_nonneg _ _)
  have hq_sum : ∑ ω : Ω, q ω = 1 := by
    simp only [Ω, q, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp_rw [W.sum_blockProbZ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hAB_pos)]
  have hI : ∀ ω, I ω = 0 ∨ I ω = 1 := fun ω => by dsimp [I]; split_ifs <;> simp
  have hmean : ∑ ω : Ω, q ω * I ω ≤ δ := by
    have heq : ∑ ω : Ω, q ω * I ω = C.avgErrorZ := by
      have h1 : (1 : ℝ) = ∑ ω : Ω, q ω := hq_sum.symm
      have hsucc : C.avgSuccessZ = ∑ ω : Ω, q ω * (1 - I ω) := by
        simp only [K2.Code.avgSuccessZ, K2.Code.successProbZ, Ω, q, I, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : C.decZ z = m₂ <;> simp [h]
      rw [K2.Code.avgErrorZ, h1, hsucc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rwa [heq]
  have hcheb := iid_chebyshev q hq_nn hq_sum I hI hδ hmean hk
  let e : (Fin k → Ω) ≃ (Fin k → Fin A) × (Fin k → Fin B) × (Fin k → Fin n → Fin W.c) :=
    { toFun := fun ωs => (fun j => (ωs j).1, fun j => (ωs j).2.1, fun j => (ωs j).2.2)
      invFun := fun p j => (p.1 j, p.2.1 j, p.2.2 j)
      left_inv := fun ωs => by funext j; simp
      right_inv := fun ⟨m₁, m₂, z⟩ => by rfl }
  have hcard :
      ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) =
        (((A * B : ℕ) : ℝ)⁻¹) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow,
      mul_inv, inv_pow]
  have hLHS :
      ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
        ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
          (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
            (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0) =
      ∑ ωs : Fin k → Ω,
        if t < (Finset.univ.filter fun j : Fin k => I (ωs j) = 1).card
        then ∏ j : Fin k, q (ωs j) else 0 := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun z _ => ?_
    have hprod : ∏ j : Fin k, q (e.symm (m₁, m₂, z) j) =
        (((A * B : ℕ) : ℝ)⁻¹) ^ k * ∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j) := by
      simp [q, e, Finset.prod_mul_distrib]
    have hfilt : (Finset.univ.filter fun j : Fin k => I (e.symm (m₁, m₂, z) j) = 1) =
        (Finset.univ.filter fun j : Fin k => m₂ j ≠ C.decZ (z j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, e]
      by_cases h : C.decZ (z j) = m₂ j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hprod, hfilt]
    unfold hammingDist
    split_ifs <;> ring
  rw [hLHS]
  exact hcheb

/-- Existence of a deterministic outer `k`-block code achieving the explicit Chebyshev +
Hamming-ball joint error bound. -/
lemma exists_outerCode_error_bound {W : K2.RationalDMBC} {n A B : ℕ}
    (C : K2.Code W n A B) (hA : 0 < A) (hB : 0 < B)
    {δ : ℝ} (hδ : 0 < δ) (hY : C.avgErrorY ≤ δ) (hZ : C.avgErrorZ ≤ δ)
    {k A' B' : ℕ} (hk : 0 < k) (hA' : 0 < A') (hB' : 0 < B') :
    let t := Nat.floor (2 * δ * (k : ℝ))
    ∃ C' : K2.Code W (n * k) A' B',
      C'.avgJointError ≤
        1 / (δ * (k : ℝ)) + ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) +
        (1 / (δ * (k : ℝ)) + ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k)) := by
  intro t
  let F₁ := Fin A' → Fin k → Fin A
  let F₂ := Fin B' → Fin k → Fin B
  have hAk_pos : 0 < Fintype.card (Fin k → Fin A) := by simp [pow_pos hA]
  have hBk_pos : 0 < Fintype.card (Fin k → Fin B) := by simp [pow_pos hB]
  have hF₁_pos : 0 < Fintype.card F₁ := by rw [Fintype.card_fun]; exact pow_pos hAk_pos _
  have hF₂_pos : 0 < Fintype.card F₂ := by rw [Fintype.card_fun]; exact pow_pos hBk_pos _
  have hAB'_pos : (0 : ℝ) < ((A' * B' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA' hB')
  have hAk_cast : (Fintype.card (Fin k → Fin A) : ℝ) = (A : ℝ) ^ k := by simp
  have hBk_cast : (Fintype.card (Fin k → Fin B) : ℝ) = (B : ℝ) ^ k := by simp
  have hAk_ne : (A : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt hA))
  have hBk_ne : (B : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt hB))
  -- Fixed `(u₁, u₂)` average for `Y`:
  have hTermY : ∀ u₁ : Fin A', ∀ u₂ : Fin B',
      (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
        ∑ f₁ : F₁, ∑ f₂ : F₂,
          ∑ y : Fin k → Fin n → Fin W.b,
            (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
              ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
               ∑ u₁' ∈ Finset.univ.erase u₁,
                 if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) ≤
        1 / (δ * (k : ℝ)) + ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) := by
    intro u₁ u₂
    have hsplit :
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                 ∑ u₁' ∈ Finset.univ.erase u₁,
                   if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) =
        ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0)) +
        ∑ u₁' ∈ Finset.univ.erase u₁,
          ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ y : Fin k → Fin n → Fin W.b,
                (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                  (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      -- Swap `u₁'` outside `f₁, f₂, y`
      have h1 : ∀ f₁ : F₁, ∀ f₂ : F₂,
          (∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (∑ u₁' ∈ Finset.univ.erase u₁,
                  if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₁' ∈ Finset.univ.erase u₁, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) :=
        fun _ _ => by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ f₁ : F₁,
          (∑ f₂ : F₂, ∑ u₁' ∈ Finset.univ.erase u₁, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₁' ∈ Finset.univ.erase u₁, ∑ f₂ : F₂, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsplit]
    have hMiss :
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) ≤
          1 / (δ * (k : ℝ)) := by
      have hF₂ : ∀ f₁ : F₁,
          (Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) =
          (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
                (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) :=
        fun f₁ => avg_eval_one (M := B') hBk_pos u₂ fun m₂ =>
          ∑ y : Fin k → Fin n → Fin W.b,
            (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
              (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0)
      have hrew :
          (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ y : Fin k → Fin n → Fin W.b,
                (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                  (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) =
          ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                (if t < hammingDist m₁ (fun j => C.decY (y j)) then (1 : ℝ) else 0) := by
        calc _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                  ((Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
                    ∑ y : Fin k → Fin n → Fin W.b,
                      (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                        (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0)) := by
                  rw [mul_assoc, Finset.mul_sum]
          _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                  ∑ y : Fin k → Fin n → Fin W.b,
                    (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
                      (if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0)) := by
                  simp_rw [hF₂]
          _ = (Fintype.card (Fin k → Fin A) : ℝ)⁻¹ * ∑ m₁ : Fin k → Fin A,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                  ∑ y : Fin k → Fin n → Fin W.b,
                    (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                      (if t < hammingDist m₁ (fun j => C.decY (y j)) then (1 : ℝ) else 0)) :=
                  avg_eval_one (M := A') hAk_pos u₁ fun m₁ =>
                    (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                      ∑ y : Fin k → Fin n → Fin W.b,
                        (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                          (if t < hammingDist m₁ (fun j => C.decY (y j)) then (1 : ℝ) else 0)
          _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]
      rw [hrew]
      exact chebyshev_Y C hA hB hδ hY hk
    have hRival : ∀ u₁' ∈ Finset.univ.erase u₁,
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k := by
      intro u₁' hu₁'
      have hne : u₁ ≠ u₁' := Ne.symm (Finset.mem_erase.mp hu₁').1
      have hF₂ : ∀ f₁ : F₁,
          (Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) =
          (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
                (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) :=
        fun f₁ => avg_eval_one (M := B') hBk_pos u₂ fun m₂ =>
          ∑ y : Fin k → Fin n → Fin W.b,
            (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
              (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)
      have hrew :
          (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ y : Fin k → Fin n → Fin W.b,
                (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                  (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) =
          ((A : ℝ) ^ k)⁻¹ * ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                (∑ m₁' : Fin k → Fin A,
                  if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) := by
        calc _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                  ((Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
                    ∑ y : Fin k → Fin n → Fin W.b,
                      (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                        (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) := by
                  rw [mul_assoc, Finset.mul_sum]
          _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                  ∑ y : Fin k → Fin n → Fin W.b,
                    (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (m₂ j)) (y j)) *
                      (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) := by
                  simp_rw [hF₂]
          _ = (Fintype.card (Fin k → Fin A) : ℝ)⁻¹ * (Fintype.card (Fin k → Fin A) : ℝ)⁻¹ *
                ∑ m₁ : Fin k → Fin A, ∑ m₁' : Fin k → Fin A,
                  ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                    ∑ y : Fin k → Fin n → Fin W.b,
                      (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                        (if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) :=
                  avg_eval_two (M := A') hAk_pos hne fun m₁ m₁' =>
                    (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                      ∑ y : Fin k → Fin n → Fin W.b,
                        (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                          (if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)
          _ = ((A : ℝ) ^ k)⁻¹ * ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
                ∑ m₁ : Fin k → Fin A, ∑ m₁' : Fin k → Fin A, ∑ m₂ : Fin k → Fin B,
                  ∑ y : Fin k → Fin n → Fin W.b,
                    (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                      (if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) := by
                  simp_rw [← Finset.mul_sum, hAk_cast, hBk_cast, mul_assoc]
          _ = _ := by
                  congr 1
                  refine Finset.sum_congr rfl fun m₁ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [← Finset.mul_sum]
      rw [hrew]
      have hball : ∀ y : Fin k → Fin n → Fin W.b,
          (∑ m₁' : Fin k → Fin A,
              if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ k * (A : ℝ) ^ t := by
        intro y
        rw [Finset.sum_boole]
        exact_mod_cast hammingBall_card_le hA (fun j => C.decY (y j)) t
      calc ((A : ℝ) ^ k)⁻¹ * ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                (∑ m₁' : Fin k → Fin A,
                  if hammingDist m₁' (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)
          ≤ ((A : ℝ) ^ k)⁻¹ * ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) * ((2 : ℝ) ^ k * (A : ℝ) ^ t) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
              Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hball y)
                  (Finset.prod_nonneg fun j _ => W.blockProbY_nonneg _ _)) (by positivity)
        _ = (2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k := by
            have hsumP : ∀ (m₁ : Fin k → Fin A) (m₂ : Fin k → Fin B),
                (∑ y : Fin k → Fin n → Fin W.b,
                  (∏ j : Fin k, W.blockProbY (C.enc (m₁ j) (m₂ j)) (y j)) *
                    ((2 : ℝ) ^ k * (A : ℝ) ^ t)) = (2 : ℝ) ^ k * (A : ℝ) ^ t := by
              intro m₁ m₂
              rw [← Finset.sum_mul, ← Fintype.prod_sum]
              simp [W.sum_blockProbY]
            simp_rw [hsumP]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hAk_ne, hBk_ne]
    have hRivalSum :
        ∑ u₁' ∈ Finset.univ.erase u₁,
          ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ y : Fin k → Fin n → Fin W.b,
                (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                  (if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) ≤
        ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) := by
      calc _ ≤ ∑ _u₁' ∈ Finset.univ.erase u₁, ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) :=
              Finset.sum_le_sum hRival
        _ = ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) := by
              simp [Finset.card_erase_of_mem]
    exact add_le_add hMiss hRivalSum
  -- Fixed `(u₁, u₂)` average for `Z`:
  have hTermZ : ∀ u₁ : Fin A', ∀ u₂ : Fin B',
      (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
        ∑ f₁ : F₁, ∑ f₂ : F₂,
          ∑ z : Fin k → Fin n → Fin W.c,
            (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
              ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
               ∑ u₂' ∈ Finset.univ.erase u₂,
                 if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) ≤
        1 / (δ * (k : ℝ)) + ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) := by
    intro u₁ u₂
    have hsplit :
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                 ∑ u₂' ∈ Finset.univ.erase u₂,
                   if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) =
        ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0)) +
        ∑ u₂' ∈ Finset.univ.erase u₂,
          ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                  (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      have h1 : ∀ f₁ : F₁, ∀ f₂ : F₂,
          (∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (∑ u₂' ∈ Finset.univ.erase u₂,
                  if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₂' ∈ Finset.univ.erase u₂, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) :=
        fun _ _ => by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ f₁ : F₁,
          (∑ f₂ : F₂, ∑ u₂' ∈ Finset.univ.erase u₂, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₂' ∈ Finset.univ.erase u₂, ∑ f₂ : F₂, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsplit]
    have hMiss :
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) ≤
          1 / (δ * (k : ℝ)) := by
      have hF₂ : ∀ f₁ : F₁,
          (Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) =
          (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
                (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0) :=
        fun f₁ => avg_eval_one (M := B') hBk_pos u₂ fun m₂ =>
          ∑ z : Fin k → Fin n → Fin W.c,
            (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
              (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0)
      have hrew :
          (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                  (if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) =
          ((Fintype.card (Fin k → Fin A) : ℝ)⁻¹) * ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹) *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0) := by
        calc _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                  ((Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
                    ∑ z : Fin k → Fin n → Fin W.c,
                      (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                        (if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0)) := by
                  rw [mul_assoc, Finset.mul_sum]
          _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                  ∑ z : Fin k → Fin n → Fin W.c,
                    (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
                      (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0)) := by
                  simp_rw [hF₂]
          _ = (Fintype.card (Fin k → Fin A) : ℝ)⁻¹ * ∑ m₁ : Fin k → Fin A,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                  ∑ z : Fin k → Fin n → Fin W.c,
                    (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                      (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0)) :=
                  avg_eval_one (M := A') hAk_pos u₁ fun m₁ =>
                    (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * ∑ m₂ : Fin k → Fin B,
                      ∑ z : Fin k → Fin n → Fin W.c,
                        (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                          (if t < hammingDist m₂ (fun j => C.decZ (z j)) then (1 : ℝ) else 0)
          _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]
      rw [hrew]
      exact chebyshev_Z C hA hB hδ hZ hk
    have hRival : ∀ u₂' ∈ Finset.univ.erase u₂,
        (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k := by
      intro u₂' hu₂'
      have hne : u₂ ≠ u₂' := Ne.symm (Finset.mem_erase.mp hu₂').1
      have hF₂ : ∀ f₁ : F₁,
          (Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) =
          (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ *
            ∑ m₂ : Fin k → Fin B, ∑ m₂' : Fin k → Fin B,
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
                  (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) :=
        fun f₁ => avg_eval_two (M := B') hBk_pos hne fun m₂ m₂' =>
          ∑ z : Fin k → Fin n → Fin W.c,
            (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
              (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)
      have hrew :
          (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                  (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) =
          ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                (∑ m₂' : Fin k → Fin B,
                  if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) := by
        calc _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                  ((Fintype.card F₂ : ℝ)⁻¹ * ∑ f₂ : F₂,
                    ∑ z : Fin k → Fin n → Fin W.c,
                      (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                        (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) := by
                  rw [mul_assoc, Finset.mul_sum]
          _ = (Fintype.card F₁ : ℝ)⁻¹ * ∑ f₁ : F₁,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ *
                  ∑ m₂ : Fin k → Fin B, ∑ m₂' : Fin k → Fin B,
                    ∑ z : Fin k → Fin n → Fin W.c,
                      (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (m₂ j)) (z j)) *
                        (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) := by
                  simp_rw [hF₂]
          _ = (Fintype.card (Fin k → Fin A) : ℝ)⁻¹ * ∑ m₁ : Fin k → Fin A,
                ((Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ *
                  ∑ m₂ : Fin k → Fin B, ∑ m₂' : Fin k → Fin B,
                    ∑ z : Fin k → Fin n → Fin W.c,
                      (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                        (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) :=
                  avg_eval_one (M := A') hAk_pos u₁ fun m₁ =>
                    (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ * (Fintype.card (Fin k → Fin B) : ℝ)⁻¹ *
                      ∑ m₂ : Fin k → Fin B, ∑ m₂' : Fin k → Fin B,
                        ∑ z : Fin k → Fin n → Fin W.c,
                          (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                            (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)
          _ = ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
                ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ m₂' : Fin k → Fin B,
                  ∑ z : Fin k → Fin n → Fin W.c,
                    (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                      (if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) := by
                  simp_rw [← Finset.mul_sum, hAk_cast, hBk_cast, mul_assoc]
          _ = _ := by
                  congr 1
                  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  rw [← Finset.mul_sum]
      rw [hrew]
      have hball : ∀ z : Fin k → Fin n → Fin W.c,
          (∑ m₂' : Fin k → Fin B,
              if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ k * (B : ℝ) ^ t := by
        intro z
        rw [Finset.sum_boole]
        exact_mod_cast hammingBall_card_le hB (fun j => C.decZ (z j)) t
      calc ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                (∑ m₂' : Fin k → Fin B,
                  if hammingDist m₂' (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)
          ≤ ((A : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ * ((B : ℝ) ^ k)⁻¹ *
            ∑ m₁ : Fin k → Fin A, ∑ m₂ : Fin k → Fin B, ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) * ((2 : ℝ) ^ k * (B : ℝ) ^ t) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
              Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (hball z)
                  (Finset.prod_nonneg fun j _ => W.blockProbZ_nonneg _ _)) (by positivity)
        _ = (2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k := by
            have hsumP : ∀ (m₁ : Fin k → Fin A) (m₂ : Fin k → Fin B),
                (∑ z : Fin k → Fin n → Fin W.c,
                  (∏ j : Fin k, W.blockProbZ (C.enc (m₁ j) (m₂ j)) (z j)) *
                    ((2 : ℝ) ^ k * (B : ℝ) ^ t)) = (2 : ℝ) ^ k * (B : ℝ) ^ t := by
              intro m₁ m₂
              rw [← Finset.sum_mul, ← Fintype.prod_sum]
              simp [W.sum_blockProbZ]
            simp_rw [hsumP]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hAk_ne, hBk_ne]
    have hRivalSum :
        ∑ u₂' ∈ Finset.univ.erase u₂,
          ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
            ∑ f₁ : F₁, ∑ f₂ : F₂,
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                  (if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) ≤
        ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) := by
      calc _ ≤ ∑ _u₂' ∈ Finset.univ.erase u₂, ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) :=
              Finset.sum_le_sum hRival
        _ = ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) := by
              simp [Finset.card_erase_of_mem]
    exact add_le_add hMiss hRivalSum
  -- Combine Y and Z averages over all `(f₁, f₂)` and pick a minimizer.
  set BY : ℝ := 1 / (δ * (k : ℝ)) + ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k)
  set BZ : ℝ := 1 / (δ * (k : ℝ)) + ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k)
  have hAvgY :
      (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
        ∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorY ≤ BY := by
    have hswap :
        ∑ f₁ : F₁, ∑ f₂ : F₂,
          (((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                 ∑ u₁' ∈ Finset.univ.erase u₁,
                   if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) =
        ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                 ∑ u₁' ∈ Finset.univ.erase u₁,
                   if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have h1 : ∀ f₁ : F₁,
          (∑ f₂ : F₂, ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                 ∑ u₁' ∈ Finset.univ.erase u₁,
                   if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₁ : Fin A', ∑ u₂ : Fin B', ∑ f₂ : F₂,
            ∑ y : Fin k → Fin n → Fin W.b,
              (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                 ∑ u₁' ∈ Finset.univ.erase u₁,
                   if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0) := by
        intro f₁
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
    calc (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorY
        ≤ (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            (((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
              ∑ y : Fin k → Fin n → Fin W.b,
                (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                  ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                   ∑ u₁' ∈ Finset.univ.erase u₁,
                     if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f₁ _ =>
            Finset.sum_le_sum fun f₂ _ => outerCode_avgErrorY_le C k A' B' t hA' hB' f₁ f₂)
            (by positivity)
      _ = ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
              ∑ f₁ : F₁, ∑ f₂ : F₂,
                ∑ y : Fin k → Fin n → Fin W.b,
                  (∏ j : Fin k, W.blockProbY (C.enc (f₁ u₁ j) (f₂ u₂ j)) (y j)) *
                    ((if t < hammingDist (f₁ u₁) (fun j => C.decY (y j)) then (1 : ℝ) else 0) +
                     ∑ u₁' ∈ Finset.univ.erase u₁,
                       if hammingDist (f₁ u₁') (fun j => C.decY (y j)) ≤ t then (1 : ℝ) else 0)) := by
          rw [hswap]; simp_rw [Finset.mul_sum]; ring_nf
      _ ≤ ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ _u₁ : Fin A', ∑ _u₂ : Fin B', BY := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => hTermY u₁ u₂) (by positivity)
      _ = BY := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc]
          have hcancel : ((A' * B' : ℕ) : ℝ)⁻¹ * (A' : ℝ) * (B' : ℝ) = 1 := by
            rw [Nat.cast_mul]; field_simp [ne_of_gt (Nat.cast_pos.mpr hA'), ne_of_gt (Nat.cast_pos.mpr hB')]
          rw [hcancel, one_mul]
  have hAvgZ :
      (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
        ∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorZ ≤ BZ := by
    have hswap :
        ∑ f₁ : F₁, ∑ f₂ : F₂,
          (((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                 ∑ u₂' ∈ Finset.univ.erase u₂,
                   if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) =
        ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                 ∑ u₂' ∈ Finset.univ.erase u₂,
                   if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have h1 : ∀ f₁ : F₁,
          (∑ f₂ : F₂, ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                 ∑ u₂' ∈ Finset.univ.erase u₂,
                   if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) =
          ∑ u₁ : Fin A', ∑ u₂ : Fin B', ∑ f₂ : F₂,
            ∑ z : Fin k → Fin n → Fin W.c,
              (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                 ∑ u₂' ∈ Finset.univ.erase u₂,
                   if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0) := by
        intro f₁
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
    calc (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorZ
        ≤ (Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
          ∑ f₁ : F₁, ∑ f₂ : F₂,
            (((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
              ∑ z : Fin k → Fin n → Fin W.c,
                (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                  ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                   ∑ u₂' ∈ Finset.univ.erase u₂,
                     if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f₁ _ =>
            Finset.sum_le_sum fun f₂ _ => outerCode_avgErrorZ_le C k A' B' t hA' hB' f₁ f₂)
            (by positivity)
      _ = ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ u₁ : Fin A', ∑ u₂ : Fin B',
            ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹ *
              ∑ f₁ : F₁, ∑ f₂ : F₂,
                ∑ z : Fin k → Fin n → Fin W.c,
                  (∏ j : Fin k, W.blockProbZ (C.enc (f₁ u₁ j) (f₂ u₂ j)) (z j)) *
                    ((if t < hammingDist (f₂ u₂) (fun j => C.decZ (z j)) then (1 : ℝ) else 0) +
                     ∑ u₂' ∈ Finset.univ.erase u₂,
                       if hammingDist (f₂ u₂') (fun j => C.decZ (z j)) ≤ t then (1 : ℝ) else 0)) := by
          rw [hswap]; simp_rw [Finset.mul_sum]; ring_nf
      _ ≤ ((A' * B' : ℕ) : ℝ)⁻¹ * ∑ _u₁ : Fin A', ∑ _u₂ : Fin B', BZ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => hTermZ u₁ u₂) (by positivity)
      _ = BZ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc]
          have hcancel : ((A' * B' : ℕ) : ℝ)⁻¹ * (A' : ℝ) * (B' : ℝ) = 1 := by
            rw [Nat.cast_mul]; field_simp [ne_of_gt (Nat.cast_pos.mpr hA'), ne_of_gt (Nat.cast_pos.mpr hB')]
          rw [hcancel, one_mul]
  have hAvgJoint :
      ∑ p : F₁ × F₂, (outerCode C k A' B' t hA' hB' p.1 p.2).avgJointError ≤
        (Fintype.card (F₁ × F₂) : ℝ) * (BY + BZ) := by
    have hsum_le :
        ∑ p : F₁ × F₂, (outerCode C k A' B' t hA' hB' p.1 p.2).avgJointError ≤
          (∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorY) +
          (∑ f₁ : F₁, ∑ f₂ : F₂, (outerCode C k A' B' t hA' hB' f₁ f₂).avgErrorZ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun f₂ _ => (outerCode C k A' B' t hA' hB' f₁ f₂).avgJointError_le_add
    have hF12 : (Fintype.card (F₁ × F₂) : ℝ) = (Fintype.card F₁ : ℝ) * (Fintype.card F₂ : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    have hF12_pos : (0 : ℝ) < (Fintype.card F₁ : ℝ) * (Fintype.card F₂ : ℝ) := by
      exact mul_pos (Nat.cast_pos.mpr hF₁_pos) (Nat.cast_pos.mpr hF₂_pos)
    have hcomb := add_le_add hAvgY hAvgZ
    rw [← mul_add] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb hF12_pos.le
    have hcancel :
        (Fintype.card F₁ : ℝ) * (Fintype.card F₂ : ℝ) *
          ((Fintype.card F₁ : ℝ)⁻¹ * (Fintype.card F₂ : ℝ)⁻¹) = 1 := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr hF₁_pos), ne_of_gt (Nat.cast_pos.mpr hF₂_pos)]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    rw [hF12]
    exact hsum_le.trans hmul
  by_contra hnone
  push Not at hnone
  have hstrict :
      (Fintype.card (F₁ × F₂) : ℝ) * (BY + BZ) <
        ∑ p : F₁ × F₂, (outerCode C k A' B' t hA' hB' p.1 p.2).avgJointError := by
    have hne : (Finset.univ : Finset (F₁ × F₂)).Nonempty := by
      have : Nonempty (F₁ × F₂) := Fintype.card_pos_iff.mp (by rw [Fintype.card_prod]; exact Nat.mul_pos hF₁_pos hF₂_pos)
      exact Finset.univ_nonempty
    calc (Fintype.card (F₁ × F₂) : ℝ) * (BY + BZ)
        = ∑ _p : F₁ × F₂, (BY + BZ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ p : F₁ × F₂, (outerCode C k A' B' t hA' hB' p.1 p.2).avgJointError :=
          Finset.sum_lt_sum_of_nonempty hne fun p _ => hnone (outerCode C k A' B' t hA' hB' p.1 p.2)
  linarith

/-- Elementary outer-code achievability: any finite code `C : K2.Code W n A B` with marginal
errors `≤ δ < 1/2` certifies membership of `(R₁, R₂)` in `K2.CapacityRegion W` whenever
each positive rate satisfies `Rᵢ ≤ ((1 - 2δ) log₂ Aᵢ - 2) / n`. -/
theorem inCapacityRegion_of_code_error
    {W : K2.RationalDMBC} {n A B : ℕ} (C : K2.Code W n A B)
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : 2 * δ < 1)
    (hY : C.avgErrorY ≤ δ) (hZ : C.avgErrorZ ≤ δ)
    {R₁ R₂ : ℝ} (hR₁_nn : 0 ≤ R₁) (hR₂_nn : 0 ≤ R₂)
    (hR₁ : R₁ = 0 ∨ R₁ ≤ ((1 - 2 * δ) * Real.logb 2 (A : ℝ) - 2) / (n : ℝ))
    (hR₂ : R₂ = 0 ∨ R₂ ≤ ((1 - 2 * δ) * Real.logb 2 (B : ℝ) - 2) / (n : ℝ)) :
    K2.InCapacityRegion W (R₁, R₂) := by
  refine K2.inCapacityRegion_of_step hn hR₁_nn hR₂_nn fun ε hε => ?_
  -- Choose `K₀` large enough that for all `k ≥ K₀`:
  -- `1 / (δ * k) ≤ ε / 4`, `(1 / 2) ^ k ≤ ε / 4`, `1 / (n * k) ≤ ε`, and `2 ≤ 2 ^ (k * n * Rᵢ)` if `Rᵢ > 0`.
  set K_err : ℕ := Nat.ceil (4 / (δ * ε)) + 1
  set K_half : ℕ := Nat.ceil (4 / ε) + 1
  set K_rate : ℕ := Nat.ceil (1 / ε) + 1
  set K_R1 : ℕ := if R₁ = 0 then 1 else Nat.ceil (1 / ((n : ℝ) * R₁)) + 1
  set K_R2 : ℕ := if R₂ = 0 then 1 else Nat.ceil (1 / ((n : ℝ) * R₂)) + 1
  refine ⟨max (max K_err K_half) (max K_rate (max K_R1 K_R2)), fun k hk hk_pos => ?_⟩
  have hk_err : K_err ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_half : K_half ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_rate : K_rate ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk_R1 : K_R1 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hk_R2 : K_R2 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  let t : ℕ := Nat.floor (2 * δ * (k : ℝ))
  have ht_le : (t : ℝ) ≤ 2 * δ * (k : ℝ) := Nat.floor_le (by positivity)
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hhalf_le : (1 / 2 : ℝ) ^ k ≤ ε / 4 := by
    have hk_ge : 4 / ε ≤ (k : ℝ) := by
      have := Nat.le_ceil (4 / ε)
      have hcast : (K_half : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_half
      dsimp [K_half] at hcast; push_cast at hcast; linarith
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 4)]
    have h4 : 4 ≤ ε * (k : ℝ) := by
      rwa [div_le_iff₀ hε, mul_comm] at hk_ge
    nlinarith
  have hcheb_le : 1 / (δ * (k : ℝ)) ≤ ε / 4 := by
    have hk_ge : 4 / (δ * ε) ≤ (k : ℝ) := by
      have := Nat.le_ceil (4 / (δ * ε))
      have hcast : (K_err : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_err
      dsimp [K_err] at hcast; push_cast at hcast; linarith
    have h4 : 4 ≤ (k : ℝ) * (δ * ε) := by
      rwa [div_le_iff₀ (mul_pos hδ_pos hε)] at hk_ge
    rw [div_le_div_iff₀ (mul_pos hδ_pos (Nat.cast_pos.mpr hk_pos)) (by norm_num : (0 : ℝ) < 4)]
    linarith
  -- Construct `A'` with rate and rival error bounds:
  have hA'_spec : ∃ A' : ℕ, 0 < A' ∧
      R₁ - ε ≤ Real.logb 2 (A' : ℝ) / ((n * k : ℕ) : ℝ) ∧
      ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) ≤ ε / 4 := by
    rcases hR₁ with rfl | hR1_le
    · refine ⟨1, Nat.one_pos, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
    · by_cases h0 : R₁ = 0
      · subst h0
        refine ⟨1, Nat.one_pos, ?_, ?_⟩
        · simp; linarith
        · simp; linarith
      · have hR1_pos : 0 < R₁ := lt_of_le_of_ne hR₁_nn (Ne.symm h0)
        set X : ℝ := (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * R₁))
        have hknR1 : 1 ≤ (k : ℝ) * ((n : ℝ) * R₁) := by
          have hk_ge : 1 / ((n : ℝ) * R₁) ≤ (k : ℝ) := by
            have := Nat.le_ceil (1 / ((n : ℝ) * R₁))
            have hcast : (K_R1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_R1
            simp only [K_R1, h0, ↓reduceIte] at hcast
            push_cast at hcast; linarith
          rwa [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hR1_pos)] at hk_ge
        have hX_ge2 : (2 : ℝ) ≤ X := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hknR1
        set A' : ℕ := Nat.floor X
        have hA'_ge2 : 2 ≤ A' := Nat.le_floor hX_ge2
        have hA'_pos : 0 < A' := by omega
        have hA'_le : (A' : ℝ) ≤ X := Nat.floor_le (by linarith)
        have hA'_ge_half : X / 2 ≤ (A' : ℝ) := by
          have hlt : X - 1 < (A' : ℝ) := by linarith [Nat.lt_floor_add_one X]
          linarith
        have hrate : R₁ - ε ≤ Real.logb 2 (A' : ℝ) / ((n * k : ℕ) : ℝ) := by
          have hlog : (k : ℝ) * ((n : ℝ) * R₁) - 1 ≤ Real.logb 2 (A' : ℝ) := by
            have hX2_pos : 0 < X / 2 := by positivity
            calc (k : ℝ) * ((n : ℝ) * R₁) - 1
                = Real.logb 2 X - Real.logb 2 2 := by
                    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
              _ = Real.logb 2 (X / 2) := (Real.logb_div (by positivity) (by norm_num)).symm
              _ ≤ Real.logb 2 (A' : ℝ) := Real.logb_le_logb_of_le (by norm_num) hX2_pos hA'_ge_half
          have hnk_pos : (0 : ℝ) < ((n * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hk_pos)
          have h1_le_eps : 1 / ((n * k : ℕ) : ℝ) ≤ ε := by
            have hk_ge : 1 / ε ≤ (k : ℝ) := by
              have := Nat.le_ceil (1 / ε)
              have hcast : (K_rate : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_rate
              dsimp [K_rate] at hcast; push_cast at hcast; linarith
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hnk_ge : 1 / ε ≤ ((n * k : ℕ) : ℝ) := by
              push_cast; nlinarith
            rw [div_le_iff₀ hnk_pos]
            have := (div_le_iff₀ hε).mp hnk_ge
            linarith
          rw [le_div_iff₀ hnk_pos]
          have hmul : (R₁ - ε) * ((n * k : ℕ) : ℝ) = (k : ℝ) * ((n : ℝ) * R₁) - ε * ((n * k : ℕ) : ℝ) := by
            push_cast; ring
          have heps_nk : 1 ≤ ε * ((n * k : ℕ) : ℝ) := by
            rwa [div_le_iff₀ hnk_pos] at h1_le_eps
          linarith
        have hriv : ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k) ≤ ε / 4 := by
          have hA'_sub : ((A' - 1 : ℕ) : ℝ) ≤ X := by
            have h1 : ((A' - 1 : ℕ) : ℝ) ≤ (A' : ℝ) := by exact_mod_cast Nat.sub_le A' 1
            exact h1.trans hA'_le
          have hnR1 : (n : ℝ) * R₁ ≤ (1 - 2 * δ) * Real.logb 2 (A : ℝ) - 2 := by
            have := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hR1_le
            linarith
          have hX_le : X ≤ (A : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k := by
            have hA_pos_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
            have hexp : (k : ℝ) * ((n : ℝ) * R₁) ≤ (k : ℝ) * ((1 - 2 * δ) * Real.logb 2 (A : ℝ) - 2) :=
              mul_le_mul_of_nonneg_left hnR1 (Nat.cast_nonneg k)
            calc X ≤ (2 : ℝ) ^ ((k : ℝ) * ((1 - 2 * δ) * Real.logb 2 (A : ℝ) - 2)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = (2 : ℝ) ^ ((1 - 2 * δ) * (k : ℝ) * Real.logb 2 (A : ℝ) - 2 * (k : ℝ)) := by
                    congr 1; ring
              _ = (2 : ℝ) ^ (Real.logb 2 (A : ℝ) * ((1 - 2 * δ) * (k : ℝ))) /
                    (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
                    rw [Real.rpow_sub (by norm_num)]; congr 2; ring
              _ = (A : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k := by
                    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hA_pos_r]
                    congr 1
                    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
                    norm_num
          have hAt_le : (A : ℝ) ^ t ≤ (A : ℝ) ^ (2 * δ * (k : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hA_ge1 ht_le
          have hA_comb : (A : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) * (A : ℝ) ^ (2 * δ * (k : ℝ)) = (A : ℝ) ^ k := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hA)]
            have : (1 - 2 * δ) * (k : ℝ) + 2 * δ * (k : ℝ) = (k : ℝ) := by ring
            rw [this, Real.rpow_natCast]
          calc ((A' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (A : ℝ) ^ t / (A : ℝ) ^ k)
              ≤ ((A : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k) *
                  ((2 : ℝ) ^ k * (A : ℝ) ^ (2 * δ * (k : ℝ)) / (A : ℝ) ^ k) := by
                refine mul_le_mul (hA'_sub.trans hX_le) ?_ (by positivity) (by positivity)
                gcongr
            _ = ((A : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) * (A : ℝ) ^ (2 * δ * (k : ℝ)) / (A : ℝ) ^ k) *
                  ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := by ring
            _ = (1 / 2 : ℝ) ^ k := by
                have hAk_ne : (A : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt hA))
                rw [hA_comb, div_self hAk_ne, one_mul, ← div_pow]
                norm_num
            _ ≤ ε / 4 := hhalf_le
        exact ⟨A', hA'_pos, hrate, hriv⟩
  -- Symmetrically construct `B'`:
  have hB'_spec : ∃ B' : ℕ, 0 < B' ∧
      R₂ - ε ≤ Real.logb 2 (B' : ℝ) / ((n * k : ℕ) : ℝ) ∧
      ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) ≤ ε / 4 := by
    rcases hR₂ with rfl | hR2_le
    · refine ⟨1, Nat.one_pos, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
    · by_cases h0 : R₂ = 0
      · subst h0
        refine ⟨1, Nat.one_pos, ?_, ?_⟩
        · simp; linarith
        · simp; linarith
      · have hR2_pos : 0 < R₂ := lt_of_le_of_ne hR₂_nn (Ne.symm h0)
        set X : ℝ := (2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * R₂))
        have hknR2 : 1 ≤ (k : ℝ) * ((n : ℝ) * R₂) := by
          have hk_ge : 1 / ((n : ℝ) * R₂) ≤ (k : ℝ) := by
            have := Nat.le_ceil (1 / ((n : ℝ) * R₂))
            have hcast : (K_R2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_R2
            simp only [K_R2, h0, ↓reduceIte] at hcast
            push_cast at hcast; linarith
          rwa [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hR2_pos)] at hk_ge
        have hX_ge2 : (2 : ℝ) ≤ X := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hknR2
        set B' : ℕ := Nat.floor X
        have hB'_ge2 : 2 ≤ B' := Nat.le_floor hX_ge2
        have hB'_pos : 0 < B' := by omega
        have hB'_le : (B' : ℝ) ≤ X := Nat.floor_le (by linarith)
        have hB'_ge_half : X / 2 ≤ (B' : ℝ) := by
          have hlt : X - 1 < (B' : ℝ) := by linarith [Nat.lt_floor_add_one X]
          linarith
        have hrate : R₂ - ε ≤ Real.logb 2 (B' : ℝ) / ((n * k : ℕ) : ℝ) := by
          have hlog : (k : ℝ) * ((n : ℝ) * R₂) - 1 ≤ Real.logb 2 (B' : ℝ) := by
            have hX2_pos : 0 < X / 2 := by positivity
            calc (k : ℝ) * ((n : ℝ) * R₂) - 1
                = Real.logb 2 X - Real.logb 2 2 := by
                    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
              _ = Real.logb 2 (X / 2) := (Real.logb_div (by positivity) (by norm_num)).symm
              _ ≤ Real.logb 2 (B' : ℝ) := Real.logb_le_logb_of_le (by norm_num) hX2_pos hB'_ge_half
          have hnk_pos : (0 : ℝ) < ((n * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hk_pos)
          have h1_le_eps : 1 / ((n * k : ℕ) : ℝ) ≤ ε := by
            have hk_ge : 1 / ε ≤ (k : ℝ) := by
              have := Nat.le_ceil (1 / ε)
              have hcast : (K_rate : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_rate
              dsimp [K_rate] at hcast; push_cast at hcast; linarith
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hnk_ge : 1 / ε ≤ ((n * k : ℕ) : ℝ) := by push_cast; nlinarith
            rw [div_le_iff₀ hnk_pos]
            have := (div_le_iff₀ hε).mp hnk_ge
            linarith
          rw [le_div_iff₀ hnk_pos]
          have hmul : (R₂ - ε) * ((n * k : ℕ) : ℝ) = (k : ℝ) * ((n : ℝ) * R₂) - ε * ((n * k : ℕ) : ℝ) := by
            push_cast; ring
          have heps_nk : 1 ≤ ε * ((n * k : ℕ) : ℝ) := by
            rwa [div_le_iff₀ hnk_pos] at h1_le_eps
          linarith
        have hriv : ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k) ≤ ε / 4 := by
          have hB'_sub : ((B' - 1 : ℕ) : ℝ) ≤ X := by
            have h1 : ((B' - 1 : ℕ) : ℝ) ≤ (B' : ℝ) := by exact_mod_cast Nat.sub_le B' 1
            exact h1.trans hB'_le
          have hnR2 : (n : ℝ) * R₂ ≤ (1 - 2 * δ) * Real.logb 2 (B : ℝ) - 2 := by
            have := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hR2_le
            linarith
          have hX_le : X ≤ (B : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k := by
            have hB_pos_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
            have hexp : (k : ℝ) * ((n : ℝ) * R₂) ≤ (k : ℝ) * ((1 - 2 * δ) * Real.logb 2 (B : ℝ) - 2) :=
              mul_le_mul_of_nonneg_left hnR2 (Nat.cast_nonneg k)
            calc X ≤ (2 : ℝ) ^ ((k : ℝ) * ((1 - 2 * δ) * Real.logb 2 (B : ℝ) - 2)) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = (2 : ℝ) ^ ((1 - 2 * δ) * (k : ℝ) * Real.logb 2 (B : ℝ) - 2 * (k : ℝ)) := by
                    congr 1; ring
              _ = (2 : ℝ) ^ (Real.logb 2 (B : ℝ) * ((1 - 2 * δ) * (k : ℝ))) /
                    (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
                    rw [Real.rpow_sub (by norm_num)]; congr 2; ring
              _ = (B : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k := by
                    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hB_pos_r]
                    congr 1
                    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
                    norm_num
          have hBt_le : (B : ℝ) ^ t ≤ (B : ℝ) ^ (2 * δ * (k : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hB_ge1 ht_le
          have hB_comb : (B : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) * (B : ℝ) ^ (2 * δ * (k : ℝ)) = (B : ℝ) ^ k := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hB)]
            have : (1 - 2 * δ) * (k : ℝ) + 2 * δ * (k : ℝ) = (k : ℝ) := by ring
            rw [this, Real.rpow_natCast]
          calc ((B' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (B : ℝ) ^ t / (B : ℝ) ^ k)
              ≤ ((B : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) / (4 : ℝ) ^ k) *
                  ((2 : ℝ) ^ k * (B : ℝ) ^ (2 * δ * (k : ℝ)) / (B : ℝ) ^ k) := by
                refine mul_le_mul (hB'_sub.trans hX_le) ?_ (by positivity) (by positivity)
                gcongr
            _ = ((B : ℝ) ^ ((1 - 2 * δ) * (k : ℝ)) * (B : ℝ) ^ (2 * δ * (k : ℝ)) / (B : ℝ) ^ k) *
                  ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := by ring
            _ = (1 / 2 : ℝ) ^ k := by
                have hBk_ne : (B : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt hB))
                rw [hB_comb, div_self hBk_ne, one_mul, ← div_pow]
                norm_num
            _ ≤ ε / 4 := hhalf_le
        exact ⟨B', hB'_pos, hrate, hriv⟩
  rcases hA'_spec with ⟨A', hA'_pos, hrate1, hriv1⟩
  rcases hB'_spec with ⟨B', hB'_pos, hrate2, hriv2⟩
  rcases exists_outerCode_error_bound C hA hB hδ_pos hY hZ hk_pos hA'_pos hB'_pos with ⟨C', hC'⟩
  refine ⟨A', B', C', hA'_pos, hB'_pos, hrate1, hrate2, ?_⟩
  linarith

end OuterCode

/-! ## Primitive recursive lower-bound certificate enumerator -/

section CertEnumerator

/-- Raw outer-code certificate `(n, A, B, encL, decYL, decZL, dDen, p1, p2, q)`. -/
abbrev RawBroadcastCert :=
  ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ

/-- Multiply two raw nonnegative fractions `(num, den)`. -/
def mulFrac (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 * q.1, p.2 * q.2)

lemma primrec₂_mulFrac : Primrec₂ mulFrac :=
  (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma mulFrac_val (p q : ℕ × ℕ) :
    ((mulFrac p q).1 : ℝ) / ((mulFrac p q).2 : ℝ) =
      ((p.1 : ℝ) / (p.2 : ℝ)) * ((q.1 : ℝ) / (q.2 : ℝ)) := by
  simp only [mulFrac, Nat.cast_mul]; ring

lemma mulFrac_den_pos {p q : ℕ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    0 < (mulFrac p q).2 := Nat.mul_pos hp hq

lemma addFrac_val {p q : ℕ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    ((K2.addFrac p q).1 : ℝ) / ((K2.addFrac p q).2 : ℝ) =
      (p.1 : ℝ) / (p.2 : ℝ) + (q.1 : ℝ) / (q.2 : ℝ) := by
  have hp' : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hq' : (q.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  simp only [K2.addFrac, Nat.cast_add, Nat.cast_mul]
  field_simp [hp', hq']

lemma addFrac_den_pos {p q : ℕ × ℕ} (hp : 0 < p.2) (hq : 0 < q.2) :
    0 < (K2.addFrac p q).2 := Nat.mul_pos hp hq

/-- Safe `getD` for `List (ℕ × ℕ)` (primitive recursive via `List.get?`). -/
def getPairD (l : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  (l[i]?).getD (0, 1)

/-- Safe `getD` for `List ℕ` (primitive recursive via `List.get?`). -/
def getNatD (l : List ℕ) (i : ℕ) : ℕ :=
  (l[i]?).getD 0

lemma primrec₂_getPairD : Primrec₂ getPairD := by
  unfold getPairD
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (0, 1))

lemma primrec₂_getNatD : Primrec₂ getNatD := by
  unfold getNatD
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)

/-- Exact product fraction for `∏_{i < n} W(digit_a(xCode, i), digit_b(yCode, i))`. -/
def blockProbFrac (a b : ℕ) (l : List (ℕ × ℕ)) (n xCode yCode : ℕ) : ℕ × ℕ :=
  (List.range n).foldl
    (fun acc i => mulFrac acc (getPairD l (((xCode / a ^ i) % a) * b + ((yCode / b ^ i) % b))))
    (1, 1)

/-- Sum of `blockProbFrac` over all `yCode < b ^ n` decoded to `target`. -/
def successProbFrac (a b : ℕ) (l : List (ℕ × ℕ)) (n : ℕ)
    (decL : List ℕ) (xCode target : ℕ) : ℕ × ℕ :=
  (List.range (b ^ n)).foldl
    (fun acc yCode =>
      if getNatD decL yCode = target
      then K2.addFrac acc (blockProbFrac a b l n xCode yCode)
      else acc)
    (0, 1)

/-- Total unnormalized success sum `∑_{m₁ < A} ∑_{m₂ < B} successProb` for `Y` (`isZ = false`)
or `Z` (`isZ = true`). -/
def totalSuccessFrac (a b : ℕ) (l : List (ℕ × ℕ)) (n A B : ℕ)
    (encL decL : List ℕ) (isZ : Bool) : ℕ × ℕ :=
  (List.range (A * B)).foldl
    (fun acc idx =>
      let target := if isZ then idx % B else idx / B
      let xCode := getNatD encL idx
      K2.addFrac acc (successProbFrac a b l n decL xCode target))
    (0, 1)

/-- Check that every element of `l : List ℕ` is `< bound`. -/
def allLtBool (l : List ℕ) (bound : ℕ) : Bool :=
  l.foldl (fun acc x => acc && decide (x < bound)) true

lemma allLtBool_eq_true_iff (l : List ℕ) (bound : ℕ) :
    allLtBool l bound = true ↔ ∀ x ∈ l, x < bound := by
  unfold allLtBool
  have hgen : ∀ (init : Bool),
      l.foldl (fun acc x => acc && decide (x < bound)) init = true ↔
        init = true ∧ ∀ x ∈ l, x < bound := by
    induction l with
    | nil => intro init; simp
    | cons h tl ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_cons, forall_eq_or_imp]
      tauto
  simpa using hgen true

private lemma primrec₂_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun x => decide (p x)) := by
  have hfun : (fun x => decide (p x)) = (fun x => if p x then true else false) :=
    funext fun x => by by_cases h : p x <;> simp [h]
  rw [hfun]
  exact Primrec.ite hp (Primrec.const true) (Primrec.const false)

lemma primrec₂_allLtBool : Primrec₂ allLtBool := by
  unfold allLtBool
  have hstep : Primrec (fun p : (List ℕ × ℕ) × (Bool × ℕ) =>
      p.2.1 && decide (p.2.2 < p.1.2)) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (primrec_decide (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
  exact Primrec.list_foldl Primrec.fst (Primrec.const true) hstep.to₂

/-- Check a `RawBroadcastCert` against a `RawDMBC`, returning `RatRep` `(p1 + p2) / q`
when valid and `RatRep.zero` otherwise. -/
def checkBroadcastCert (raw : K2.RawDMBC) (rc : RawBroadcastCert) : K2.RatRep :=
  let (a, b, c, lY, lZ) := raw
  let (n, A, B, encL, decYL, decZL, dDen, p1, p2, q) := rc
  let sumY := totalSuccessFrac a b lY n A B encL decYL false
  let sumZ := totalSuccessFrac a c lZ n A B encL decZL true
  let ok :=
    decide (0 < n) && decide (0 < A) && decide (0 < B) &&
    decide (2 < dDen) && decide (0 < q) &&
    decide (encL.length = A * B) && allLtBool encL (a ^ n) &&
    decide (decYL.length = b ^ n) && allLtBool decYL A &&
    decide (decZL.length = c ^ n) && allLtBool decZL B &&
    decide ((dDen - 1) * sumY.2 * (A * B) ≤ dDen * sumY.1) &&
    decide ((dDen - 1) * sumZ.2 * (A * B) ≤ dDen * sumZ.1) &&
    (decide (p1 = 0) || decide (2 ^ (dDen * (n * p1 + 2 * q)) ≤ A ^ (q * (dDen - 2)))) &&
    (decide (p2 = 0) || decide (2 ^ (dDen * (n * p2 + 2 * q)) ≤ B ^ (q * (dDen - 2))))
  if ok then ⟨false, p1 + p2, q - 1⟩ else K2.RatRep.zero

/-- Primitive recursive lower-bound certificate enumerator for `K2.SumCapacity W`. -/
def certSumLower (W : K2.RationalDMBC) (idx : ℕ) : K2.RatRep :=
  Option.casesOn (Encodable.decode (α := RawBroadcastCert) idx) K2.RatRep.zero
    (fun rc => checkBroadcastCert W.toRaw rc)

/-! ### Exact fraction evaluation lemmas -/

lemma foldl_mulFrac_spec {α : Type*} (l : List α) (f : α → ℕ × ℕ)
    (hf : ∀ x ∈ l, 0 < (f x).2) (init : ℕ × ℕ) (hinit : 0 < init.2) :
    0 < (l.foldl (fun acc x => mulFrac acc (f x)) init).2 ∧
    ((l.foldl (fun acc x => mulFrac acc (f x)) init).1 : ℝ) /
      ((l.foldl (fun acc x => mulFrac acc (f x)) init).2 : ℝ) =
      ((init.1 : ℝ) / (init.2 : ℝ)) * (l.map fun x => ((f x).1 : ℝ) / ((f x).2 : ℝ)).prod := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons a tl ih =>
    have ha : 0 < (f a).2 := hf a (by simp)
    have htl : ∀ x ∈ tl, 0 < (f x).2 := fun x hx => hf x (by simp [hx])
    have ⟨hpos, hval⟩ := ih htl (mulFrac init (f a)) (mulFrac_den_pos hinit ha)
    refine ⟨hpos, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, hval, mulFrac_val, mul_assoc]

lemma foldl_addFrac_spec {α : Type*} (l : List α) (f : α → ℕ × ℕ)
    (hf : ∀ x ∈ l, 0 < (f x).2) (init : ℕ × ℕ) (hinit : 0 < init.2) :
    0 < (l.foldl (fun acc x => K2.addFrac acc (f x)) init).2 ∧
    ((l.foldl (fun acc x => K2.addFrac acc (f x)) init).1 : ℝ) /
      ((l.foldl (fun acc x => K2.addFrac acc (f x)) init).2 : ℝ) =
      ((init.1 : ℝ) / (init.2 : ℝ)) + (l.map fun x => ((f x).1 : ℝ) / ((f x).2 : ℝ)).sum := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons a tl ih =>
    have ha : 0 < (f a).2 := hf a (by simp)
    have htl : ∀ x ∈ tl, 0 < (f x).2 := fun x hx => hf x (by simp [hx])
    have ⟨hpos, hval⟩ := ih htl (K2.addFrac init (f a)) (addFrac_den_pos hinit ha)
    refine ⟨hpos, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hval, addFrac_val hinit ha, add_assoc]

lemma foldl_ite_addFrac_spec {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℕ × ℕ) (hf : ∀ x ∈ l, 0 < (f x).2) (init : ℕ × ℕ) (hinit : 0 < init.2) :
    0 < (l.foldl (fun acc x => if p x then K2.addFrac acc (f x) else acc) init).2 ∧
    ((l.foldl (fun acc x => if p x then K2.addFrac acc (f x) else acc) init).1 : ℝ) /
      ((l.foldl (fun acc x => if p x then K2.addFrac acc (f x) else acc) init).2 : ℝ) =
      ((init.1 : ℝ) / (init.2 : ℝ)) +
        (l.map fun x => if p x then ((f x).1 : ℝ) / ((f x).2 : ℝ) else 0).sum := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons a tl ih =>
    have ha : 0 < (f a).2 := hf a (by simp)
    have htl : ∀ x ∈ tl, 0 < (f x).2 := fun x hx => hf x (by simp [hx])
    by_cases hpa : p a
    · have ⟨hpos, hval⟩ := ih htl (K2.addFrac init (f a)) (addFrac_den_pos hinit ha)
      refine ⟨by simpa [hpa] using hpos, ?_⟩
      simp only [List.foldl_cons, hpa, ↓reduceIte, List.map_cons, List.sum_cons, hval,
        addFrac_val hinit ha, add_assoc]
    · have ⟨hpos, hval⟩ := ih htl init hinit
      refine ⟨by simpa [hpa] using hpos, ?_⟩
      simp only [List.foldl_cons, hpa, ↓reduceIte, List.map_cons, List.sum_cons, hval, zero_add]

lemma ratToPair_real {q : ℚ} (hq : 0 ≤ q) :
    ((K2.ratToPair q).1 : ℝ) / ((K2.ratToPair q).2 : ℝ) = (q : ℝ) := by
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  simp only [K2.ratToPair, hnum]
  exact_mod_cast Rat.num_div_den q

lemma getPairD_toRaw_Y (W : K2.RationalDMBC) (x : Fin W.a) (y : Fin W.b) :
    getPairD W.toRaw.2.2.2.1 (x.val * W.b + y.val) = K2.ratToPair (W.W_Y x y) := by
  have hlt : x.val * W.b + y.val < W.a * W.b := by
    have hx := x.isLt; have hy := y.isLt
    calc x.val * W.b + y.val < x.val * W.b + W.b := by omega
      _ = (x.val + 1) * W.b := by ring
      _ ≤ W.a * W.b := Nat.mul_le_mul_right W.b hx
  unfold getPairD K2.RationalDMBC.toRaw
  simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
  have hfwd : finProdFinEquiv (x, y) = ⟨x.val * W.b + y.val, hlt⟩ := Fin.ext (by simp [finProdFinEquiv]; ring)
  have hsymm : finProdFinEquiv.symm ⟨x.val * W.b + y.val, hlt⟩ = (x, y) := by
    rw [← hfwd, Equiv.symm_apply_apply]
  rw [hsymm]

lemma getPairD_toRaw_Z (W : K2.RationalDMBC) (x : Fin W.a) (z : Fin W.c) :
    getPairD W.toRaw.2.2.2.2 (x.val * W.c + z.val) = K2.ratToPair (W.W_Z x z) := by
  have hlt : x.val * W.c + z.val < W.a * W.c := by
    have hx := x.isLt; have hz := z.isLt
    calc x.val * W.c + z.val < x.val * W.c + W.c := by omega
      _ = (x.val + 1) * W.c := by ring
      _ ≤ W.a * W.c := Nat.mul_le_mul_right W.c hx
  unfold getPairD K2.RationalDMBC.toRaw
  simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
  have hfwd : finProdFinEquiv (x, z) = ⟨x.val * W.c + z.val, hlt⟩ := Fin.ext (by simp [finProdFinEquiv]; ring)
  have hsymm : finProdFinEquiv.symm ⟨x.val * W.c + z.val, hlt⟩ = (x, z) := by
    rw [← hfwd, Equiv.symm_apply_apply]
  rw [hsymm]

lemma list_range_map_prod_eq_fin_prod (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).prod = ∏ i : Fin n, g i.val := by
  rw [← List.prod_ofFn (f := fun i : Fin n => g i.val)]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

lemma list_range_map_sum_eq_fin_sum (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
  rw [← List.sum_ofFn (f := fun i : Fin n => g i.val)]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

lemma blockProbFrac_Y_spec (W : K2.RationalDMBC) (n : ℕ)
    (x : Fin (W.a ^ n)) (y : Fin (W.b ^ n)) :
    let res := blockProbFrac W.a W.b W.toRaw.2.2.2.1 n x.val y.val
    0 < res.2 ∧
    (res.1 : ℝ) / (res.2 : ℝ) =
      W.blockProbY (decodeDigits W.a W.a_pos n x) (decodeDigits W.b W.b_pos n y) := by
  unfold blockProbFrac
  have hpos : ∀ i ∈ List.range n,
      0 < (getPairD W.toRaw.2.2.2.1 (((x.val / W.a ^ i) % W.a) * W.b + ((y.val / W.b ^ i) % W.b))).2 := by
    intro i _
    have := getPairD_toRaw_Y W (digitOf W.a W.a_pos x.val i) (digitOf W.b W.b_pos y.val i)
    simp only [digitOf] at this
    rw [this]
    exact (W.W_Y _ _).pos
  have ⟨hd, hv⟩ := foldl_mulFrac_spec (List.range n) _ hpos (1, 1) Nat.one_pos
  refine ⟨hd, ?_⟩
  rw [hv, Nat.cast_one, div_one, one_mul, list_range_map_prod_eq_fin_prod]
  unfold K2.RationalDMBC.blockProbY K2.RationalDMBC.probY
  refine Finset.prod_congr rfl fun i _ => ?_
  have hget := getPairD_toRaw_Y W (decodeDigits W.a W.a_pos n x i) (decodeDigits W.b W.b_pos n y i)
  simp only [decodeDigits_apply_val] at hget
  rw [hget]
  exact ratToPair_real (W.W_Y_nonneg _ _)

lemma blockProbFrac_Z_spec (W : K2.RationalDMBC) (n : ℕ)
    (x : Fin (W.a ^ n)) (z : Fin (W.c ^ n)) :
    let res := blockProbFrac W.a W.c W.toRaw.2.2.2.2 n x.val z.val
    0 < res.2 ∧
    (res.1 : ℝ) / (res.2 : ℝ) =
      W.blockProbZ (decodeDigits W.a W.a_pos n x) (decodeDigits W.c W.c_pos n z) := by
  unfold blockProbFrac
  have hpos : ∀ i ∈ List.range n,
      0 < (getPairD W.toRaw.2.2.2.2 (((x.val / W.a ^ i) % W.a) * W.c + ((z.val / W.c ^ i) % W.c))).2 := by
    intro i _
    have := getPairD_toRaw_Z W (digitOf W.a W.a_pos x.val i) (digitOf W.c W.c_pos z.val i)
    simp only [digitOf] at this
    rw [this]
    exact (W.W_Z _ _).pos
  have ⟨hd, hv⟩ := foldl_mulFrac_spec (List.range n) _ hpos (1, 1) Nat.one_pos
  refine ⟨hd, ?_⟩
  rw [hv, Nat.cast_one, div_one, one_mul, list_range_map_prod_eq_fin_prod]
  unfold K2.RationalDMBC.blockProbZ K2.RationalDMBC.probZ
  refine Finset.prod_congr rfl fun i _ => ?_
  have hget := getPairD_toRaw_Z W (decodeDigits W.a W.a_pos n x i) (decodeDigits W.c W.c_pos n z i)
  simp only [decodeDigits_apply_val] at hget
  rw [hget]
  exact ratToPair_real (W.W_Z_nonneg _ _)

/-- Reconstruct a `K2.Code W n A B` from validated raw lists. -/
def codeOfRawLists (W : K2.RationalDMBC) (n A B : ℕ)
    (encL decYL decZL : List ℕ)
    (hencLen : encL.length = A * B) (hencLt : ∀ x ∈ encL, x < W.a ^ n)
    (hdecYLen : decYL.length = W.b ^ n) (hdecYLt : ∀ m ∈ decYL, m < A)
    (hdecZLen : decZL.length = W.c ^ n) (hdecZLt : ∀ m ∈ decZL, m < B) :
    K2.Code W n A B where
  enc m₁ m₂ :=
    let idx := m₁.val * B + m₂.val
    have hlt : idx < encL.length := by
      rw [hencLen]
      calc m₁.val * B + m₂.val < m₁.val * B + B := by omega
        _ = (m₁.val + 1) * B := by ring
        _ ≤ A * B := Nat.mul_le_mul_right B m₁.isLt
    decodeDigits W.a W.a_pos n ⟨encL[idx], hencLt _ (List.getElem_mem hlt)⟩
  decY y :=
    let yCode := (decodeDigits W.b W.b_pos n).symm y
    have hlt : yCode.val < decYL.length := by rw [hdecYLen]; exact yCode.isLt
    ⟨decYL[yCode.val], hdecYLt _ (List.getElem_mem hlt)⟩
  decZ z :=
    let zCode := (decodeDigits W.c W.c_pos n).symm z
    have hlt : zCode.val < decZL.length := by rw [hdecZLen]; exact zCode.isLt
    ⟨decZL[zCode.val], hdecZLt _ (List.getElem_mem hlt)⟩

lemma totalSuccessFrac_Y_spec (W : K2.RationalDMBC) (n A B : ℕ) (hB : 0 < B)
    (encL decYL decZL : List ℕ)
    (hencLen : encL.length = A * B) (hencLt : ∀ x ∈ encL, x < W.a ^ n)
    (hdecYLen : decYL.length = W.b ^ n) (hdecYLt : ∀ m ∈ decYL, m < A)
    (hdecZLen : decZL.length = W.c ^ n) (hdecZLt : ∀ m ∈ decZL, m < B) :
    let C := codeOfRawLists W n A B encL decYL decZL hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
    let res := totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false
    0 < res.2 ∧
    (res.1 : ℝ) / (res.2 : ℝ) = ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂ := by
  intro C res
  have hstep : ∀ idx ∈ List.range (A * B),
      let m₁ := idx / B
      let xCode := getNatD encL idx
      0 < (successProbFrac W.a W.b W.toRaw.2.2.2.1 n decYL xCode m₁).2 := by
    intro idx hidx
    have hidxLt : idx < A * B := List.mem_range.mp hidx
    have hxLt : getNatD encL idx < W.a ^ n := by
      unfold getNatD
      have hlen : idx < encL.length := by omega
      rw [List.getElem?_eq_getElem hlen, Option.getD_some]
      exact hencLt _ (List.getElem_mem hlen)
    unfold successProbFrac
    exact (foldl_ite_addFrac_spec (List.range (W.b ^ n)) _ _
      (fun yCode hy => (blockProbFrac_Y_spec W n ⟨_, hxLt⟩ ⟨yCode, List.mem_range.mp hy⟩).1)
      (0, 1) Nat.one_pos).1
  have ⟨hd, hv⟩ := foldl_addFrac_spec (List.range (A * B)) _ hstep (0, 1) Nat.one_pos
  refine ⟨hd, ?_⟩
  dsimp only [res, totalSuccessFrac]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hv, Nat.cast_zero, zero_div, zero_add, list_range_map_sum_eq_fin_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (finProdFinEquiv (m := A) (n := B))]
  refine Finset.sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
  have hidx_val : (finProdFinEquiv (m₁, m₂)).val = m₁.val * B + m₂.val := by
    simp [finProdFinEquiv]; ring
  have hdiv : (m₁.val * B + m₂.val) / B = m₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt m₂.isLt, add_zero]
  have hlen : m₁.val * B + m₂.val < encL.length := by
    rw [hencLen, ← hidx_val]; exact (finProdFinEquiv (m₁, m₂)).isLt
  have hxCode : getNatD encL (m₁.val * B + m₂.val) = encL[m₁.val * B + m₂.val] := by
    unfold getNatD; rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  have hxLt : encL[m₁.val * B + m₂.val] < W.a ^ n := hencLt _ (List.getElem_mem hlen)
  simp only [hidx_val, hdiv, hxCode]
  unfold successProbFrac
  have hinner := (foldl_ite_addFrac_spec (List.range (W.b ^ n))
    (fun yCode => getNatD decYL yCode = m₁.val)
    (fun yCode => blockProbFrac W.a W.b W.toRaw.2.2.2.1 n encL[m₁.val * B + m₂.val] yCode)
    (fun yCode hy => (blockProbFrac_Y_spec W n ⟨_, hxLt⟩ ⟨yCode, List.mem_range.mp hy⟩).1)
    (0, 1) Nat.one_pos).2
  rw [hinner, Nat.cast_zero, zero_div, zero_add, list_range_map_sum_eq_fin_sum]
  unfold K2.Code.successProbY
  rw [← Equiv.sum_comp (decodeDigits W.b W.b_pos n)]
  refine Finset.sum_congr rfl fun yCode _ => ?_
  have hylen : yCode.val < decYL.length := by rw [hdecYLen]; exact yCode.isLt
  have hdec : (getNatD decYL yCode.val = m₁.val) ↔
      (C.decY (decodeDigits W.b W.b_pos n yCode) = m₁) := by
    have hg : getNatD decYL yCode.val = decYL[yCode.val] := by
      unfold getNatD; rw [List.getElem?_eq_getElem hylen, Option.getD_some]
    simp only [C, codeOfRawLists, Equiv.symm_apply_apply, hg, Fin.ext_iff]
  have hbp := (blockProbFrac_Y_spec W n ⟨_, hxLt⟩ yCode).2
  by_cases h : getNatD decYL yCode.val = m₁.val
  · simp only [h, ↓reduceIte, hdec.mp h, hbp]; rfl
  · have h' : C.decY (decodeDigits W.b W.b_pos n yCode) ≠ m₁ := mt hdec.mpr h
    simp only [h, h', ↓reduceIte]

lemma totalSuccessFrac_Z_spec (W : K2.RationalDMBC) (n A B : ℕ) (_hB : 0 < B)
    (encL decYL decZL : List ℕ)
    (hencLen : encL.length = A * B) (hencLt : ∀ x ∈ encL, x < W.a ^ n)
    (hdecYLen : decYL.length = W.b ^ n) (hdecYLt : ∀ m ∈ decYL, m < A)
    (hdecZLen : decZL.length = W.c ^ n) (hdecZLt : ∀ m ∈ decZL, m < B) :
    let C := codeOfRawLists W n A B encL decYL decZL hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
    let res := totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true
    0 < res.2 ∧
    (res.1 : ℝ) / (res.2 : ℝ) = ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂ := by
  intro C res
  have hstep : ∀ idx ∈ List.range (A * B),
      let m₂ := idx % B
      let xCode := getNatD encL idx
      0 < (successProbFrac W.a W.c W.toRaw.2.2.2.2 n decZL xCode m₂).2 := by
    intro idx hidx
    have hidxLt : idx < A * B := List.mem_range.mp hidx
    have hxLt : getNatD encL idx < W.a ^ n := by
      unfold getNatD
      have hlen : idx < encL.length := by omega
      rw [List.getElem?_eq_getElem hlen, Option.getD_some]
      exact hencLt _ (List.getElem_mem hlen)
    unfold successProbFrac
    exact (foldl_ite_addFrac_spec (List.range (W.c ^ n)) _ _
      (fun zCode hz => (blockProbFrac_Z_spec W n ⟨_, hxLt⟩ ⟨zCode, List.mem_range.mp hz⟩).1)
      (0, 1) Nat.one_pos).1
  have ⟨hd, hv⟩ := foldl_addFrac_spec (List.range (A * B)) _ hstep (0, 1) Nat.one_pos
  refine ⟨hd, ?_⟩
  dsimp only [res, totalSuccessFrac]
  simp only [↓reduceIte]
  rw [hv, Nat.cast_zero, zero_div, zero_add, list_range_map_sum_eq_fin_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (finProdFinEquiv (m := A) (n := B))]
  refine Finset.sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
  have hidx_val : (finProdFinEquiv (m₁, m₂)).val = m₁.val * B + m₂.val := by
    simp [finProdFinEquiv]; ring
  have hmod : (m₁.val * B + m₂.val) % B = m₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m₂.isLt]
  have hlen : m₁.val * B + m₂.val < encL.length := by
    rw [hencLen, ← hidx_val]; exact (finProdFinEquiv (m₁, m₂)).isLt
  have hxCode : getNatD encL (m₁.val * B + m₂.val) = encL[m₁.val * B + m₂.val] := by
    unfold getNatD; rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  have hxLt : encL[m₁.val * B + m₂.val] < W.a ^ n := hencLt _ (List.getElem_mem hlen)
  simp only [hidx_val, hmod, hxCode]
  unfold successProbFrac
  have hinner := (foldl_ite_addFrac_spec (List.range (W.c ^ n))
    (fun zCode => getNatD decZL zCode = m₂.val)
    (fun zCode => blockProbFrac W.a W.c W.toRaw.2.2.2.2 n encL[m₁.val * B + m₂.val] zCode)
    (fun zCode hz => (blockProbFrac_Z_spec W n ⟨_, hxLt⟩ ⟨zCode, List.mem_range.mp hz⟩).1)
    (0, 1) Nat.one_pos).2
  rw [hinner, Nat.cast_zero, zero_div, zero_add, list_range_map_sum_eq_fin_sum]
  unfold K2.Code.successProbZ
  rw [← Equiv.sum_comp (decodeDigits W.c W.c_pos n)]
  refine Finset.sum_congr rfl fun zCode _ => ?_
  have hzlen : zCode.val < decZL.length := by rw [hdecZLen]; exact zCode.isLt
  have hdec : (getNatD decZL zCode.val = m₂.val) ↔
      (C.decZ (decodeDigits W.c W.c_pos n zCode) = m₂) := by
    have hg : getNatD decZL zCode.val = decZL[zCode.val] := by
      unfold getNatD; rw [List.getElem?_eq_getElem hzlen, Option.getD_some]
    simp only [C, codeOfRawLists, Equiv.symm_apply_apply, hg, Fin.ext_iff]
  have hbp := (blockProbFrac_Z_spec W n ⟨_, hxLt⟩ zCode).2
  by_cases h : getNatD decZL zCode.val = m₂.val
  · simp only [h, ↓reduceIte, hdec.mp h, hbp]; rfl
  · have h' : C.decZ (decodeDigits W.c W.c_pos n zCode) ≠ m₂ := mt hdec.mpr h
    simp only [h, h', ↓reduceIte]

/-! ### Primitivity, soundness, and completeness of `certSumLower` -/

lemma primrec_blockProbFrac :
    Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ =>
      blockProbFrac t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) := by
  unfold blockProbFrac
  have ha : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.1) := Primrec.fst
  have hb : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hx : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hy : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ => t.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hstep : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      mulFrac p.2.1 (getPairD p.1.2.2.1
        (((p.1.2.2.2.2.1 / p.1.1 ^ p.2.2) % p.1.1) * p.1.2.1 +
          ((p.1.2.2.2.2.2 / p.1.2.1 ^ p.2.2) % p.1.2.1)))) := by
    have h1 : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.1) :=
      Primrec.fst
    have hi : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hacc : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hxa : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
        (p.1.2.2.2.2.1 / p.1.1 ^ p.2.2) % p.1.1) :=
      Primrec.nat_mod.comp
        (Primrec.nat_div.comp (hx.comp h1) (primrec₂_pow.comp (ha.comp h1) hi)) (ha.comp h1)
    have hyb : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
        (p.1.2.2.2.2.2 / p.1.2.1 ^ p.2.2) % p.1.2.1) :=
      Primrec.nat_mod.comp
        (Primrec.nat_div.comp (hy.comp h1) (primrec₂_pow.comp (hb.comp h1) hi)) (hb.comp h1)
    have hidx := Primrec.nat_add.comp (Primrec.nat_mul.comp hxa (hb.comp h1)) hyb
    exact primrec₂_mulFrac.comp hacc (primrec₂_getPairD.comp (hl.comp h1) hidx)
  exact Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const (1, 1)) hstep.to₂

private lemma primrec₂_addFrac : Primrec₂ K2.addFrac := by
  unfold K2.addFrac
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_successProbFrac :
    Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ =>
      successProbFrac t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) := by
  unfold successProbFrac
  have ha : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.1) := Primrec.fst
  have hb : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdec : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hx : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have htgt : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ => t.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hstep : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      if getNatD p.1.2.2.2.2.1 p.2.2 = p.1.2.2.2.2.2.2
      then K2.addFrac p.2.1
        (blockProbFrac p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.2.1 p.2.2)
      else p.2.1) := by
    have h1 : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.1) :=
      Primrec.fst
    have hacc : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hy : Primrec (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hcond : PrimrecPred (fun p : (ℕ × ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
        getNatD p.1.2.2.2.2.1 p.2.2 = p.1.2.2.2.2.2.2) :=
      Primrec.eq.comp (primrec₂_getNatD.comp (hdec.comp h1) hy) (htgt.comp h1)
    have hbp := primrec_blockProbFrac.comp
      ((ha.comp h1).pair ((hb.comp h1).pair ((hl.comp h1).pair
        ((hn.comp h1).pair ((hx.comp h1).pair hy)))))
    exact Primrec.ite hcond (primrec₂_addFrac.comp hacc hbp) hacc
  exact Primrec.list_foldl (Primrec.list_range.comp (primrec₂_pow.comp hb hn))
    (Primrec.const (0, 1)) hstep.to₂

lemma primrec_totalSuccessFrac :
    Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × List ℕ × List ℕ × Bool =>
      totalSuccessFrac t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
        t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2) := by
  unfold totalSuccessFrac
  let T := ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × List ℕ × List ℕ × Bool
  have ha : Primrec (fun t : T => t.1) := Primrec.fst
  have hb : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun t : T => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun t : T => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA : Primrec (fun t : T => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hB : Primrec (fun t : T => t.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have henc : Primrec (fun t : T => t.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hdec : Primrec (fun t : T => t.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hisZ : Primrec (fun t : T => t.2.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hstep : Primrec (fun p : T × ((ℕ × ℕ) × ℕ) =>
      K2.addFrac p.2.1
        (successProbFrac p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.2.2.2.1
          (getNatD p.1.2.2.2.2.2.2.1 p.2.2)
          (if p.1.2.2.2.2.2.2.2.2 = true then p.2.2 % p.1.2.2.2.2.2.1 else p.2.2 / p.1.2.2.2.2.2.1))) := by
    have h1 : Primrec (fun p : T × ((ℕ × ℕ) × ℕ) => p.1) := Primrec.fst
    have hacc : Primrec (fun p : T × ((ℕ × ℕ) × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
    have hidx : Primrec (fun p : T × ((ℕ × ℕ) × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
    have htgt := Primrec.ite (Primrec.eq.comp (hisZ.comp h1) (Primrec.const true))
      (Primrec.nat_mod.comp hidx (hB.comp h1))
      (Primrec.nat_div.comp hidx (hB.comp h1))
    have hxCode := primrec₂_getNatD.comp (henc.comp h1) hidx
    have hsp := primrec_successProbFrac.comp
      ((ha.comp h1).pair ((hb.comp h1).pair ((hl.comp h1).pair
        ((hn.comp h1).pair ((hdec.comp h1).pair (hxCode.pair htgt))))))
    exact primrec₂_addFrac.comp hacc hsp
  exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.nat_mul.comp hA hB))
    (Primrec.const (0, 1)) hstep.to₂

lemma primrec₂_checkBroadcastCert : Primrec₂ checkBroadcastCert := by
  unfold checkBroadcastCert
  let P := K2.RawDMBC × RawBroadcastCert
  have ha : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hlY : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hlZ : Primrec (fun p : P => p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hn : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hA : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hB : Primrec (fun p : P => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hencL : Primrec (fun p : P => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hdecYL : Primrec (fun p : P => p.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hdecZL : Primrec (fun p : P => p.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hdDen : Primrec (fun p : P => p.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hp1 : Primrec (fun p : P => p.2.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  have hp2 : Primrec (fun p : P => p.2.2.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))
  have hq : Primrec (fun p : P => p.2.2.2.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))
  have hsumY := primrec_totalSuccessFrac.comp
    (ha.pair (hb.pair (hlY.pair (hn.pair (hA.pair (hB.pair (hencL.pair (hdecYL.pair (Primrec.const false)))))))))
  have hsumZ := primrec_totalSuccessFrac.comp
    (ha.pair (hc.pair (hlZ.pair (hn.pair (hA.pair (hB.pair (hencL.pair (hdecZL.pair (Primrec.const true)))))))))
  have hAB := Primrec.nat_mul.comp hA hB
  have hdm1 := Primrec.nat_sub.comp hdDen (Primrec.const 1)
  have hdm2 := Primrec.nat_sub.comp hdDen (Primrec.const 2)
  have hok : Primrec (fun p : P =>
      decide (0 < p.2.1) && decide (0 < p.2.2.1) && decide (0 < p.2.2.2.1) &&
      decide (2 < p.2.2.2.2.2.2.2.1) && decide (0 < p.2.2.2.2.2.2.2.2.2.2) &&
      decide (p.2.2.2.2.1.length = p.2.2.1 * p.2.2.2.1) && allLtBool p.2.2.2.2.1 (p.1.1 ^ p.2.1) &&
      decide (p.2.2.2.2.2.1.length = p.1.2.1 ^ p.2.1) && allLtBool p.2.2.2.2.2.1 p.2.2.1 &&
      decide (p.2.2.2.2.2.2.1.length = p.1.2.2.1 ^ p.2.1) && allLtBool p.2.2.2.2.2.2.1 p.2.2.2.1 &&
      decide ((p.2.2.2.2.2.2.2.1 - 1) *
        (totalSuccessFrac p.1.1 p.1.2.1 p.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 false).2 *
        (p.2.2.1 * p.2.2.2.1) ≤ p.2.2.2.2.2.2.2.1 *
        (totalSuccessFrac p.1.1 p.1.2.1 p.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 false).1) &&
      decide ((p.2.2.2.2.2.2.2.1 - 1) *
        (totalSuccessFrac p.1.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 true).2 *
        (p.2.2.1 * p.2.2.2.1) ≤ p.2.2.2.2.2.2.2.1 *
        (totalSuccessFrac p.1.1 p.1.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 true).1) &&
      (decide (p.2.2.2.2.2.2.2.2.1 = 0) ||
        decide (2 ^ (p.2.2.2.2.2.2.2.1 * (p.2.1 * p.2.2.2.2.2.2.2.2.1 + 2 * p.2.2.2.2.2.2.2.2.2.2)) ≤
          p.2.2.1 ^ (p.2.2.2.2.2.2.2.2.2.2 * (p.2.2.2.2.2.2.2.1 - 2)))) &&
      (decide (p.2.2.2.2.2.2.2.2.2.1 = 0) ||
        decide (2 ^ (p.2.2.2.2.2.2.2.1 * (p.2.1 * p.2.2.2.2.2.2.2.2.2.1 + 2 * p.2.2.2.2.2.2.2.2.2.2)) ≤
          p.2.2.2.1 ^ (p.2.2.2.2.2.2.2.2.2.2 * (p.2.2.2.2.2.2.2.1 - 2))))) := by
    have c1 := primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hn)
    have c2 := primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hA)
    have c3 := primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hB)
    have c4 := primrec_decide (Primrec.nat_lt.comp (Primrec.const 2) hdDen)
    have c5 := primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hq)
    have c6 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hencL) hAB)
    have c7 := primrec₂_allLtBool.comp hencL (primrec₂_pow.comp ha hn)
    have c8 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hdecYL) (primrec₂_pow.comp hb hn))
    have c9 := primrec₂_allLtBool.comp hdecYL hA
    have c10 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hdecZL) (primrec₂_pow.comp hc hn))
    have c11 := primrec₂_allLtBool.comp hdecZL hB
    have c12 := primrec_decide (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hdm1 (Primrec.snd.comp hsumY)) hAB)
      (Primrec.nat_mul.comp hdDen (Primrec.fst.comp hsumY)))
    have c13 := primrec_decide (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hdm1 (Primrec.snd.comp hsumZ)) hAB)
      (Primrec.nat_mul.comp hdDen (Primrec.fst.comp hsumZ)))
    have c14 := Primrec.or.comp
      (primrec_decide (Primrec.eq.comp hp1 (Primrec.const 0)))
      (primrec_decide (Primrec.nat_le.comp
        (primrec₂_pow.comp (Primrec.const 2)
          (Primrec.nat_mul.comp hdDen
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hn hp1)
              (Primrec.nat_mul.comp (Primrec.const 2) hq))))
        (primrec₂_pow.comp hA (Primrec.nat_mul.comp hq hdm2))))
    have c15 := Primrec.or.comp
      (primrec_decide (Primrec.eq.comp hp2 (Primrec.const 0)))
      (primrec_decide (Primrec.nat_le.comp
        (primrec₂_pow.comp (Primrec.const 2)
          (Primrec.nat_mul.comp hdDen
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hn hp2)
              (Primrec.nat_mul.comp (Primrec.const 2) hq))))
        (primrec₂_pow.comp hB (Primrec.nat_mul.comp hq hdm2))))
    have b1 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) c3) c4
    have b2 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp b1 c5) c6) c7
    have b3 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp b2 c8) c9) c10
    have b4 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp b3 c11) c12) c13
    exact Primrec.and.comp (Primrec.and.comp b4 c14) c15
  have hmk : Primrec (fun p : P => K2.RatRep.mk false (p.2.2.2.2.2.2.2.2.1 + p.2.2.2.2.2.2.2.2.2.1)
      (p.2.2.2.2.2.2.2.2.2.2 - 1)) := by
    have htriple : Primrec (fun p : P => (false, p.2.2.2.2.2.2.2.2.1 + p.2.2.2.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2.2.2.2 - 1)) :=
      (Primrec.const false).pair ((Primrec.nat_add.comp hp1 hp2).pair (Primrec.nat_sub.comp hq (Primrec.const 1)))
    have hinv : Primrec (K2.RatRep.equivTriple.symm) := Primrec.of_equiv_symm
    exact hinv.comp htriple
  exact Primrec.ite (Primrec.eq.comp hok (Primrec.const true)) hmk (Primrec.const K2.RatRep.zero)

theorem primrec₂_certSumLower : Primrec₂ certSumLower := by
  have hdec : Primrec (fun p : K2.RationalDMBC × ℕ => Encodable.decode (α := RawBroadcastCert) p.2) :=
    Primrec.decode.comp Primrec.snd
  have hraw : Primrec (fun p : K2.RationalDMBC × ℕ => p.1.toRaw) :=
    K2.RationalDMBC.primrec_toRaw.comp Primrec.fst
  exact Primrec.option_casesOn hdec (Primrec.const K2.RatRep.zero)
    (primrec₂_checkBroadcastCert.comp (hraw.comp Primrec.fst) Primrec.snd)

theorem computable₂_certSumLower : Computable₂ certSumLower :=
  primrec₂_certSumLower.to_comp

/-- Soundness: every value produced by `certSumLower W idx` is a certified lower bound
on `K2.SumCapacity W`. -/
theorem certSumLower_le_sumCapacity (W : K2.RationalDMBC) (idx : ℕ) :
    (certSumLower W idx).toReal ≤ K2.SumCapacity W := by
  unfold certSumLower
  cases hdec : Encodable.decode (α := RawBroadcastCert) idx with
  | none =>
    simpa [K2.RatRep.zero, K2.RatRep.ofNat, K2.RatRep.toReal, K2.RatRep.toRat] using
      K2.sumCapacity_nonneg W
  | some rc =>
    rcases rc with ⟨n, A, B, encL, decYL, decZL, dDen, p1, p2, q⟩
    unfold checkBroadcastCert
    dsimp only
    split_ifs with hok
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allLtBool_eq_true_iff] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hA⟩, hB⟩, hdDen⟩, hq⟩,
        hencLen⟩, hencLt⟩, hdecYLen⟩, hdecYLt⟩, hdecZLen⟩, hdecZLt⟩, herrY⟩, herrZ⟩, hp1⟩, hp2⟩
      have hraw_a : W.toRaw.1 = W.a := rfl
      have hraw_b : W.toRaw.2.1 = W.b := rfl
      have hraw_c : W.toRaw.2.2.1 = W.c := rfl
      rw [hraw_a] at hencLt
      rw [hraw_b] at hdecYLen
      rw [hraw_c] at hdecZLen
      let C := codeOfRawLists W n A B encL decYL decZL hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
      have ⟨hYd_pos, hYv⟩ := totalSuccessFrac_Y_spec W n A B hB encL decYL decZL
        hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
      have ⟨hZd_pos, hZv⟩ := totalSuccessFrac_Z_spec W n A B hB encL decYL decZL
        hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
      set δ : ℝ := 1 / (dDen : ℝ)
      have hdDen_pos : (0 : ℝ) < (dDen : ℝ) := by exact_mod_cast (by omega : 0 < dDen)
      have hδ_pos : 0 < δ := by positivity
      have hδ_half : 2 * δ < 1 := by
        dsimp [δ]
        have h2lt : (2 : ℝ) < (dDen : ℝ) := by exact_mod_cast hdDen
        rw [mul_one_div, div_lt_one hdDen_pos]; exact h2lt
      have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA hB)
      have hCY : C.avgErrorY ≤ δ := by
        have herrY' : ((dDen - 1 : ℕ) : ℝ) *
            ((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 : ℝ) *
            ((A * B : ℕ) : ℝ) ≤
            (dDen : ℝ) * ((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).1 : ℝ) := by
          exact_mod_cast herrY
        have hdm1 : ((dDen - 1 : ℕ) : ℝ) = (dDen : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hdm1] at herrY'
        have hsucc : 1 - δ ≤ C.avgSuccessY := by
          rw [K2.Code.avgSuccessY, ← hYv]
          have hYd_r : (0 : ℝ) < ((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 : ℝ) :=
            Nat.cast_pos.mpr hYd_pos
          dsimp [δ]
          rw [one_sub_div (ne_of_gt hdDen_pos), mul_comm ((A * B : ℕ) : ℝ)⁻¹, ← div_eq_mul_inv,
            div_div, div_le_div_iff₀ hdDen_pos (mul_pos hYd_r hAB_pos)]
          linarith
        unfold K2.Code.avgErrorY; linarith
      have hCZ : C.avgErrorZ ≤ δ := by
        have herrZ' : ((dDen - 1 : ℕ) : ℝ) *
            ((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 : ℝ) *
            ((A * B : ℕ) : ℝ) ≤
            (dDen : ℝ) * ((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).1 : ℝ) := by
          exact_mod_cast herrZ
        have hdm1 : ((dDen - 1 : ℕ) : ℝ) = (dDen : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hdm1] at herrZ'
        have hsucc : 1 - δ ≤ C.avgSuccessZ := by
          rw [K2.Code.avgSuccessZ, ← hZv]
          have hZd_r : (0 : ℝ) < ((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 : ℝ) :=
            Nat.cast_pos.mpr hZd_pos
          dsimp [δ]
          rw [one_sub_div (ne_of_gt hdDen_pos), mul_comm ((A * B : ℕ) : ℝ)⁻¹, ← div_eq_mul_inv,
            div_div, div_le_div_iff₀ hdDen_pos (mul_pos hZd_r hAB_pos)]
          linarith
        unfold K2.Code.avgErrorZ; linarith
      have hrate_helper : ∀ (p M : ℕ), 0 < M →
          (p = 0 ∨ 2 ^ (dDen * (n * p + 2 * q)) ≤ M ^ (q * (dDen - 2))) →
          ((p : ℝ) / (q : ℝ) = 0 ∨
            (p : ℝ) / (q : ℝ) ≤ ((1 - 2 * δ) * Real.logb 2 (M : ℝ) - 2) / (n : ℝ)) := by
        intro p M hM hpM
        rcases hpM with rfl | hpow
        · exact Or.inl (by simp)
        · right
          have hpow_r : ((2 : ℝ) ^ (dDen * (n * p + 2 * q))) ≤ ((M : ℝ) ^ (q * (dDen - 2))) := by
            exact_mod_cast hpow
          have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_r
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
          have hdm2 : ((dDen - 2 : ℕ) : ℝ) = (dDen : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; simp
          push_cast at hlog
          rw [hdm2] at hlog
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [div_le_div_iff₀ hq_pos hn_pos]
          have hmul : (p : ℝ) * (n : ℝ) * (dDen : ℝ) ≤
              ((1 - 2 * δ) * Real.logb 2 (M : ℝ) - 2) * (q : ℝ) * (dDen : ℝ) := by
            have h12 : (1 - 2 * δ) * (dDen : ℝ) = (dDen : ℝ) - 2 := by
              dsimp [δ]; field_simp [ne_of_gt hdDen_pos]
            calc (p : ℝ) * (n : ℝ) * (dDen : ℝ)
                = (dDen : ℝ) * ((n : ℝ) * (p : ℝ) + 2 * (q : ℝ)) - 2 * (q : ℝ) * (dDen : ℝ) := by ring
              _ ≤ (q : ℝ) * ((dDen : ℝ) - 2) * Real.logb 2 (M : ℝ) - 2 * (q : ℝ) * (dDen : ℝ) := by linarith
              _ = ((1 - 2 * δ) * Real.logb 2 (M : ℝ) - 2) * (q : ℝ) * (dDen : ℝ) := by
                    rw [← h12]; ring
          exact le_of_mul_le_mul_right hmul hdDen_pos
      have hin := inCapacityRegion_of_code_error C hn hA hB hδ_pos hδ_half hCY hCZ
        (by positivity : (0 : ℝ) ≤ (p1 : ℝ) / (q : ℝ))
        (by positivity : (0 : ℝ) ≤ (p2 : ℝ) / (q : ℝ))
        (hrate_helper p1 A hA hp1) (hrate_helper p2 B hB hp2)
      have hval : (K2.RatRep.mk false (p1 + p2) (q - 1)).toReal =
          (p1 : ℝ) / (q : ℝ) + (p2 : ℝ) / (q : ℝ) := by
        rw [K2.RatRep.toReal_of_false rfl]
        have hqsub : (q - 1 + 1 : ℕ) = q := by omega
        simp only [K2.RatRep.den, hqsub, Nat.cast_add, add_div]
      rw [hval]
      refine le_csSup ?_ ⟨((p1 : ℝ) / (q : ℝ), (p2 : ℝ) / (q : ℝ)), hin, rfl⟩
      refine ⟨Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ), ?_⟩
      rintro _ ⟨R, hR, rfl⟩
      exact add_le_add (K2.inCapacityRegion_le_logb_left hR) (K2.inCapacityRegion_le_logb_right hR)
    · simpa [K2.RatRep.zero, K2.RatRep.ofNat, K2.RatRep.toReal, K2.RatRep.toRat] using
        K2.sumCapacity_nonneg W

/-- Helper: pick a nonnegative rational strictly between `max 0 (r - η)` and `r` when `r > 0`,
or `0` when `r = 0`, using a common denominator `q`. -/
private lemma exists_common_den_approx (R₁ R₂ η : ℝ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hη : 0 < η) :
    ∃ p1 p2 q : ℕ, 0 < q ∧
      (R₁ = 0 → p1 = 0) ∧ (0 < R₁ → (p1 : ℝ) / (q : ℝ) < R₁) ∧ R₁ - η < (p1 : ℝ) / (q : ℝ) ∧
      (R₂ = 0 → p2 = 0) ∧ (0 < R₂ → (p2 : ℝ) / (q : ℝ) < R₂) ∧ R₂ - η < (p2 : ℝ) / (q : ℝ) := by
  let gap1 := if R₁ = 0 then η else min η R₁
  let gap2 := if R₂ = 0 then η else min η R₂
  have hg1 : 0 < gap1 := by
    dsimp [gap1]; split_ifs with h
    · exact hη
    · exact lt_min hη (lt_of_le_of_ne hR₁ (Ne.symm h))
  have hg2 : 0 < gap2 := by
    dsimp [gap2]; split_ifs with h
    · exact hη
    · exact lt_min hη (lt_of_le_of_ne hR₂ (Ne.symm h))
  set g := min gap1 gap2
  have hg : 0 < g := lt_min hg1 hg2
  set q : ℕ := Nat.ceil (2 / g) + 1
  have hq : 0 < q := Nat.succ_pos _
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hinv_lt : 2 / (q : ℝ) < g := by
    have h1 : 2 / g < (q : ℝ) := by
      have := Nat.le_ceil (2 / g)
      dsimp [q]; push_cast; linarith
    rw [div_lt_iff₀ hq_r]
    have := (div_lt_iff₀ hg).mp h1
    linarith
  have hone : ∀ (R : ℝ), 0 ≤ R → (0 < R → g ≤ min η R) →
      ∃ p : ℕ, (R = 0 → p = 0) ∧ (0 < R → (p : ℝ) / (q : ℝ) < R) ∧ R - η < (p : ℝ) / (q : ℝ) := by
    intro R hR hRg
    by_cases h0 : R = 0
    · refine ⟨0, fun _ => rfl, fun h => by linarith, ?_⟩
      simp [h0, hη]
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm h0)
      have hg_le : g ≤ min η R := hRg hR_pos
      have hg_η : g ≤ η := hg_le.trans (min_le_left _ _)
      have hg_R : g ≤ R := hg_le.trans (min_le_right _ _)
      have h1_lt : (1 : ℝ) < R * (q : ℝ) := by
        have h2 : 2 < g * (q : ℝ) := (div_lt_iff₀ hq_r).mp hinv_lt
        nlinarith
      set p : ℕ := Nat.floor (R * (q : ℝ)) - 1
      have hfl_ge1 : 1 ≤ Nat.floor (R * (q : ℝ)) := Nat.le_floor (by norm_num; linarith)
      have hp_cast : (p : ℝ) = (Nat.floor (R * (q : ℝ)) : ℝ) - 1 := by
        dsimp [p]; rw [Nat.cast_sub hfl_ge1]; simp
      refine ⟨p, fun h => absurd h h0, fun _ => ?_, ?_⟩
      · rw [div_lt_iff₀ hq_r, hp_cast]
        have hfl_le : (Nat.floor (R * (q : ℝ)) : ℝ) ≤ R * (q : ℝ) := Nat.floor_le (by positivity)
        linarith
      · rw [lt_div_iff₀ hq_r, hp_cast]
        have hfl_gt : R * (q : ℝ) - 1 < (Nat.floor (R * (q : ℝ)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (R * (q : ℝ))]
        have h2 : 2 < η * (q : ℝ) := by
          have : 2 < g * (q : ℝ) := (div_lt_iff₀ hq_r).mp hinv_lt
          nlinarith
        linarith
  have h1 := hone R₁ hR₁ (fun h => by
    have hne : R₁ ≠ 0 := ne_of_gt h
    exact (min_le_left _ _).trans (by simp [gap1, hne]))
  have h2 := hone R₂ hR₂ (fun h => by
    have hne : R₂ ≠ 0 := ne_of_gt h
    exact (min_le_right _ _).trans (by simp [gap2, hne]))
  rcases h1 with ⟨p1, hp1_0, hp1_lt, hp1_gt⟩
  rcases h2 with ⟨p2, hp2_0, hp2_lt, hp2_gt⟩
  exact ⟨p1, p2, q, hq, hp1_0, hp1_lt, hp1_gt, hp2_0, hp2_lt, hp2_gt⟩

/-- Completeness: for every `s < K2.SumCapacity W`, some certificate index `idx`
returns a rational strictly larger than `s`. -/
theorem exists_lt_certSumLower (W : K2.RationalDMBC) {s : ℝ} (hs : s < K2.SumCapacity W) :
    ∃ idx : ℕ, s < (certSumLower W idx).toReal := by
  have hne : { r : ℝ | ∃ R : ℝ × ℝ, K2.InCapacityRegion W R ∧ r = R.1 + R.2 }.Nonempty :=
    ⟨0, (0, 0), K2.zero_mem_capacityRegion W, by norm_num⟩
  obtain ⟨r, ⟨R, hR, rfl⟩, hsr⟩ := exists_lt_of_lt_csSup hne hs
  set η : ℝ := (R.1 + R.2 - s) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  rcases exists_common_den_approx R.1 R.2 η hR.1 hR.2.1 hη with
    ⟨p1, p2, q, hq, hp1_0, hp1_lt, hp1_gt, hp2_0, hp2_lt, hp2_gt⟩
  set γ₁ : ℝ := if R.1 = 0 then 1 else R.1 - (p1 : ℝ) / (q : ℝ)
  set γ₂ : ℝ := if R.2 = 0 then 1 else R.2 - (p2 : ℝ) / (q : ℝ)
  have hγ₁ : 0 < γ₁ := by
    dsimp [γ₁]; split_ifs with h
    · norm_num
    · linarith [hp1_lt (lt_of_le_of_ne hR.1 (Ne.symm h))]
  have hγ₂ : 0 < γ₂ := by
    dsimp [γ₂]; split_ifs with h
    · norm_num
    · linarith [hp2_lt (lt_of_le_of_ne hR.2.1 (Ne.symm h))]
  set γ : ℝ := min γ₁ γ₂
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  set M_R : ℝ := max R.1 R.2 + 1
  have hMR_pos : 0 < M_R := by dsimp [M_R]; linarith [le_max_left R.1 R.2, hR.1]
  set dDen : ℕ := max 3 (max (Nat.ceil (3 / γ) + 1) (Nat.ceil (6 * M_R / γ) + 1))
  have hdDen_gt2 : 2 < dDen := by
    have : 3 ≤ dDen := le_max_left _ _
    omega
  have hdDen_pos : (0 : ℝ) < (dDen : ℝ) := by exact_mod_cast (by omega : 0 < dDen)
  have hinv_d : 1 / (dDen : ℝ) ≤ γ / 3 := by
    have hge : 3 / γ ≤ (dDen : ℝ) := by
      have h1 : Nat.ceil (3 / γ) + 1 ≤ dDen := (le_max_left _ _).trans (le_max_right _ _)
      have h2 := Nat.le_ceil (3 / γ)
      have h3 : ((Nat.ceil (3 / γ) + 1 : ℕ) : ℝ) ≤ (dDen : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    rw [div_le_div_iff₀ hdDen_pos (by norm_num : (0 : ℝ) < 3)]
    have := (div_le_iff₀ hγ).mp hge
    linarith
  have h2MR_d : (2 / (dDen : ℝ)) * M_R ≤ γ / 3 := by
    have hge : 6 * M_R / γ ≤ (dDen : ℝ) := by
      have h1 : Nat.ceil (6 * M_R / γ) + 1 ≤ dDen := (le_max_right _ _).trans (le_max_right _ _)
      have h2 := Nat.le_ceil (6 * M_R / γ)
      have h3 : ((Nat.ceil (6 * M_R / γ) + 1 : ℕ) : ℝ) ≤ (dDen : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have := (div_le_iff₀ hγ).mp hge
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdDen_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  rcases hR.2.2 (1 / (dDen : ℝ)) (by positivity) with ⟨N₀, hN₀⟩
  set n : ℕ := max (max N₀ 1) (Nat.ceil (6 / γ) + 1)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have h2_n : 2 / (n : ℝ) ≤ γ / 3 := by
    have hge : 6 / γ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (6 / γ) + 1 ≤ n := le_max_right _ _
      have h2 := Nat.le_ceil (6 / γ)
      have h3 : ((Nat.ceil (6 / γ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have := (div_le_iff₀ hγ).mp hge
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 3)]
    linarith
  rcases hN₀ n hn_N₀ hn_pos with ⟨A, B, C, hA, hB, hrate1, hrate2, herr⟩
  -- Serialize `C` into raw lists:
  let encL : List ℕ := List.ofFn fun idx : Fin (A * B) =>
    let p := finProdFinEquiv.symm idx
    ((decodeDigits W.a W.a_pos n).symm (C.enc p.1 p.2)).val
  let decYL : List ℕ := List.ofFn fun yCode : Fin (W.b ^ n) =>
    (C.decY (decodeDigits W.b W.b_pos n yCode)).val
  let decZL : List ℕ := List.ofFn fun zCode : Fin (W.c ^ n) =>
    (C.decZ (decodeDigits W.c W.c_pos n zCode)).val
  have hencLen : encL.length = A * B := List.length_ofFn
  have hencLt : ∀ x ∈ encL, x < W.a ^ n := by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨idx, rfl⟩; exact ((decodeDigits W.a W.a_pos n).symm _).isLt
  have hdecYLen : decYL.length = W.b ^ n := List.length_ofFn
  have hdecYLt : ∀ m ∈ decYL, m < A := by
    intro m hm; rcases List.mem_ofFn.mp hm with ⟨yCode, rfl⟩; exact (C.decY _).isLt
  have hdecZLen : decZL.length = W.c ^ n := List.length_ofFn
  have hdecZLt : ∀ m ∈ decZL, m < B := by
    intro m hm; rcases List.mem_ofFn.mp hm with ⟨zCode, rfl⟩; exact (C.decZ _).isLt
  have hC_eq : codeOfRawLists W n A B encL decYL decZL hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt = C := by
    cases C with | mk enc decY decZ =>
    simp only [codeOfRawLists, encL, decYL, decZL]
    congr 1
    · funext m₁ m₂
      have hlt : m₁.val * B + m₂.val < A * B := by
        calc m₁.val * B + m₂.val < m₁.val * B + B := by omega
          _ = (m₁.val + 1) * B := by ring
          _ ≤ A * B := Nat.mul_le_mul_right B m₁.isLt
      have hfwd : finProdFinEquiv (m₁, m₂) = ⟨m₁.val * B + m₂.val, hlt⟩ :=
        Fin.ext (by simp [finProdFinEquiv]; ring)
      have hsymm : finProdFinEquiv.symm ⟨m₁.val * B + m₂.val, hlt⟩ = (m₁, m₂) := by
        rw [← hfwd, Equiv.symm_apply_apply]
      simp only [List.getElem_ofFn, hsymm, Fin.eta, Equiv.apply_symm_apply]
    · funext y; simp
    · funext z; simp
  let rc : RawBroadcastCert := (n, A, B, encL, decYL, decZL, dDen, p1, p2, q)
  refine ⟨Encodable.encode rc, ?_⟩
  unfold certSumLower
  rw [Encodable.encodek]
  unfold checkBroadcastCert
  dsimp only [rc]
  -- Verify `ok = true`:
  have ⟨hYd_pos, hYv⟩ := totalSuccessFrac_Y_spec W n A B hB encL decYL decZL
    hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
  have ⟨hZd_pos, hZv⟩ := totalSuccessFrac_Z_spec W n A B hB encL decYL decZL
    hencLen hencLt hdecYLen hdecYLt hdecZLen hdecZLt
  rw [hC_eq] at hYv hZv
  have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA hB)
  have herrY_nat : (dDen - 1) *
      (totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 * (A * B) ≤
      dDen * (totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).1 := by
    have hCY : C.avgErrorY ≤ 1 / (dDen : ℝ) := C.avgErrorY_le_avgJointError.trans herr
    have hsucc : ((dDen : ℝ) - 1) / (dDen : ℝ) ≤
        ((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).1 : ℝ) /
          (((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 : ℝ) * ((A * B : ℕ) : ℝ)) := by
      have h1 : 1 - 1 / (dDen : ℝ) ≤ C.avgSuccessY := by unfold K2.Code.avgErrorY at hCY; linarith
      rw [one_sub_div (ne_of_gt hdDen_pos), K2.Code.avgSuccessY, ← hYv,
        mul_comm ((A * B : ℕ) : ℝ)⁻¹, ← div_eq_mul_inv, div_div] at h1
      exact h1
    have hYd_r : (0 : ℝ) < ((totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 : ℝ) :=
      Nat.cast_pos.mpr hYd_pos
    rw [div_le_div_iff₀ hdDen_pos (mul_pos hYd_r hAB_pos)] at hsucc
    have hdm1 : ((dDen - 1 : ℕ) : ℝ) = (dDen : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hreal : (((dDen - 1) *
        (totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).2 * (A * B) : ℕ) : ℝ) ≤
        ((dDen * (totalSuccessFrac W.a W.b W.toRaw.2.2.2.1 n A B encL decYL false).1 : ℕ) : ℝ) := by
      push_cast at hsucc ⊢; rw [hdm1]; linarith
    exact_mod_cast hreal
  have herrZ_nat : (dDen - 1) *
      (totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 * (A * B) ≤
      dDen * (totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).1 := by
    have hCZ : C.avgErrorZ ≤ 1 / (dDen : ℝ) := C.avgErrorZ_le_avgJointError.trans herr
    have hsucc : ((dDen : ℝ) - 1) / (dDen : ℝ) ≤
        ((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).1 : ℝ) /
          (((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 : ℝ) * ((A * B : ℕ) : ℝ)) := by
      have h1 : 1 - 1 / (dDen : ℝ) ≤ C.avgSuccessZ := by unfold K2.Code.avgErrorZ at hCZ; linarith
      rw [one_sub_div (ne_of_gt hdDen_pos), K2.Code.avgSuccessZ, ← hZv,
        mul_comm ((A * B : ℕ) : ℝ)⁻¹, ← div_eq_mul_inv, div_div] at h1
      exact h1
    have hZd_r : (0 : ℝ) < ((totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 : ℝ) :=
      Nat.cast_pos.mpr hZd_pos
    rw [div_le_div_iff₀ hdDen_pos (mul_pos hZd_r hAB_pos)] at hsucc
    have hdm1 : ((dDen - 1 : ℕ) : ℝ) = (dDen : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hreal : (((dDen - 1) *
        (totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).2 * (A * B) : ℕ) : ℝ) ≤
        ((dDen * (totalSuccessFrac W.a W.c W.toRaw.2.2.2.2 n A B encL decZL true).1 : ℕ) : ℝ) := by
      push_cast at hsucc ⊢; rw [hdm1]; linarith
    exact_mod_cast hreal
  have hpow_helper : ∀ (p M : ℕ) (Ri : ℝ), 0 < M → 0 ≤ Ri → Ri ≤ M_R →
      (Ri = 0 → p = 0) → (Ri ≠ 0 → (p : ℝ) / (q : ℝ) ≤ Ri - γ) →
      Ri - 1 / (dDen : ℝ) ≤ Real.logb 2 (M : ℝ) / (n : ℝ) →
      (p = 0 ∨ 2 ^ (dDen * (n * p + 2 * q)) ≤ M ^ (q * (dDen - 2))) := by
    intro p M Ri hM hRi_nn hRi_MR hp0 hpgap hrate
    by_cases h0 : Ri = 0
    · exact Or.inl (hp0 h0)
    · right
      have hpg := hpgap h0
      have hlog_nn : 0 ≤ Real.logb 2 (M : ℝ) / (n : ℝ) :=
        div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)) (Nat.cast_nonneg n)
      have hstep1 : (p : ℝ) / (q : ℝ) ≤
          (1 - 2 / (dDen : ℝ)) * (Real.logb 2 (M : ℝ) / (n : ℝ)) - 2 / (n : ℝ) := by
        have h1m : 0 ≤ 1 - 2 / (dDen : ℝ) := by
          have : (2 : ℝ) ≤ (dDen : ℝ) := by exact_mod_cast (by omega : 2 ≤ dDen)
          rw [sub_nonneg, div_le_one hdDen_pos]; exact this
        have hmul := mul_le_mul_of_nonneg_left hrate h1m
        have h2Ri : (2 / (dDen : ℝ)) * Ri ≤ γ / 3 := by
          calc (2 / (dDen : ℝ)) * Ri ≤ (2 / (dDen : ℝ)) * M_R :=
                mul_le_mul_of_nonneg_left hRi_MR (by positivity)
            _ ≤ γ / 3 := h2MR_d
        have hterm : (2 / (dDen : ℝ)) * (1 / (dDen : ℝ)) ≥ 0 := by positivity
        nlinarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hstep2 : ((dDen * (n * p + 2 * q) : ℕ) : ℝ) ≤
          ((q * (dDen - 2) : ℕ) : ℝ) * Real.logb 2 (M : ℝ) := by
        have hdm2 : ((dDen - 2 : ℕ) : ℝ) = (dDen : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
        have h12 : (1 - 2 / (dDen : ℝ)) * (dDen : ℝ) = (dDen : ℝ) - 2 := by
          field_simp [ne_of_gt hdDen_pos]
        have hmul := mul_le_mul_of_nonneg_right hstep1 (mul_pos (mul_pos hq_pos hn_pos) hdDen_pos).le
        push_cast
        rw [hdm2]
        have hL : (p : ℝ) / (q : ℝ) * ((q : ℝ) * (n : ℝ) * (dDen : ℝ)) =
            (dDen : ℝ) * ((n : ℝ) * (p : ℝ)) := by field_simp [ne_of_gt hq_pos]
        have hR' : ((1 - 2 / (dDen : ℝ)) * (Real.logb 2 (M : ℝ) / (n : ℝ)) - 2 / (n : ℝ)) *
            ((q : ℝ) * (n : ℝ) * (dDen : ℝ)) =
            (q : ℝ) * ((dDen : ℝ) - 2) * Real.logb 2 (M : ℝ) - 2 * (q : ℝ) * (dDen : ℝ) := by
          have : (1 - 2 / (dDen : ℝ)) * (Real.logb 2 (M : ℝ) / (n : ℝ)) *
              ((q : ℝ) * (n : ℝ) * (dDen : ℝ)) =
              (q : ℝ) * ((1 - 2 / (dDen : ℝ)) * (dDen : ℝ)) * Real.logb 2 (M : ℝ) := by
            field_simp [ne_of_gt hn_pos]
          rw [sub_mul, this, h12]
          field_simp [ne_of_gt hn_pos]
        linarith
      have hpow_r : (2 : ℝ) ^ (dDen * (n * p + 2 * q)) ≤ (M : ℝ) ^ (q * (dDen - 2)) := by
        calc (2 : ℝ) ^ (dDen * (n * p + 2 * q))
            = (2 : ℝ) ^ ((dDen * (n * p + 2 * q) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ (((q * (dDen - 2) : ℕ) : ℝ) * Real.logb 2 (M : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep2
          _ = (2 : ℝ) ^ (Real.logb 2 (M : ℝ) * ((q * (dDen - 2) : ℕ) : ℝ)) := by congr 1; ring
          _ = (M : ℝ) ^ ((q * (dDen - 2) : ℕ) : ℝ) := by
              rw [Real.rpow_mul (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hM)]
          _ = (M : ℝ) ^ (q * (dDen - 2)) := Real.rpow_natCast _ _
      exact_mod_cast hpow_r
  have hp1_ok := hpow_helper p1 A R.1 hA hR.1 (by dsimp [M_R]; linarith [le_max_left R.1 R.2])
    hp1_0 (fun h0 => by have : γ ≤ R.1 - (p1 : ℝ) / (q : ℝ) := (min_le_left _ _).trans (by simp [γ₁, h0]); linarith) hrate1
  have hp2_ok := hpow_helper p2 B R.2 hB hR.2.1 (by dsimp [M_R]; linarith [le_max_right R.1 R.2])
    hp2_0 (fun h0 => by have : γ ≤ R.2 - (p2 : ℝ) / (q : ℝ) := (min_le_right _ _).trans (by simp [γ₂, h0]); linarith) hrate2
  have hok_true :
      (decide (0 < n) && decide (0 < A) && decide (0 < B) &&
       decide (2 < dDen) && decide (0 < q) &&
       decide (encL.length = A * B) && allLtBool encL (W.toRaw.1 ^ n) &&
       decide (decYL.length = W.toRaw.2.1 ^ n) && allLtBool decYL A &&
       decide (decZL.length = W.toRaw.2.2.1 ^ n) && allLtBool decZL B &&
       decide ((dDen - 1) *
         (totalSuccessFrac W.toRaw.1 W.toRaw.2.1 W.toRaw.2.2.2.1 n A B encL decYL false).2 * (A * B) ≤
         dDen * (totalSuccessFrac W.toRaw.1 W.toRaw.2.1 W.toRaw.2.2.2.1 n A B encL decYL false).1) &&
       decide ((dDen - 1) *
         (totalSuccessFrac W.toRaw.1 W.toRaw.2.2.1 W.toRaw.2.2.2.2 n A B encL decZL true).2 * (A * B) ≤
         dDen * (totalSuccessFrac W.toRaw.1 W.toRaw.2.2.1 W.toRaw.2.2.2.2 n A B encL decZL true).1) &&
       (decide (p1 = 0) || decide (2 ^ (dDen * (n * p1 + 2 * q)) ≤ A ^ (q * (dDen - 2)))) &&
       (decide (p2 = 0) || decide (2 ^ (dDen * (n * p2 + 2 * q)) ≤ B ^ (q * (dDen - 2))))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allLtBool_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hA⟩, hB⟩, hdDen_gt2⟩, hq⟩,
      hencLen⟩, hencLt⟩, hdecYLen⟩, hdecYLt⟩, hdecZLen⟩, hdecZLt⟩, herrY_nat⟩, herrZ_nat⟩, hp1_ok⟩, hp2_ok⟩
  rw [ite_eq_left hok_true, K2.RatRep.toReal_of_false rfl]
  have hqsub : (q - 1 + 1 : ℕ) = q := by omega
  simp only [K2.RatRep.den, hqsub, Nat.cast_add, add_div]
  dsimp [η] at hp1_gt hp2_gt
  linarith

end CertEnumerator

end NetworkCoding.BroadcastLowerCert

namespace NetworkCoding

/-- Primitive recursive certified lower-bound enumerator for `K2.SumCapacity W`. -/
abbrev certSumLower : K2.RationalDMBC → ℕ → K2.RatRep :=
  BroadcastLowerCert.certSumLower

theorem primrec₂_certSumLower : Primrec₂ certSumLower :=
  BroadcastLowerCert.primrec₂_certSumLower

theorem computable₂_certSumLower : Computable₂ certSumLower :=
  BroadcastLowerCert.computable₂_certSumLower

theorem certSumLower_nonneg (W : K2.RationalDMBC) (idx : ℕ) :
    0 ≤ (certSumLower W idx).toReal := by
  unfold certSumLower BroadcastLowerCert.certSumLower
  cases Encodable.decode (α := BroadcastLowerCert.RawBroadcastCert) idx with
  | none =>
    simp [K2.RatRep.zero, K2.RatRep.ofNat, K2.RatRep.toReal, K2.RatRep.toRat]
  | some rc =>
    rcases rc with ⟨n, A, B, encL, decYL, decZL, dDen, p1, p2, q⟩
    dsimp only [BroadcastLowerCert.checkBroadcastCert]
    split_ifs
    · rw [K2.RatRep.toReal_of_false rfl]
      positivity
    · simp [K2.RatRep.zero, K2.RatRep.ofNat, K2.RatRep.toReal, K2.RatRep.toRat]

theorem certSumLower_le_sumCapacity (W : K2.RationalDMBC) (idx : ℕ) :
    (certSumLower W idx).toReal ≤ K2.SumCapacity W :=
  BroadcastLowerCert.certSumLower_le_sumCapacity W idx

theorem exists_lt_certSumLower (W : K2.RationalDMBC) {s : ℝ} (hs : s < K2.SumCapacity W) :
    ∃ idx : ℕ, s < (certSumLower W idx).toReal :=
  BroadcastLowerCert.exists_lt_certSumLower W hs

end NetworkCoding

