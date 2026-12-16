module

public import Mathlib

@[expose] public section

/-! A finite, noncommutative trace moment bound for the private targets. -/

open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

namespace K2.Catalogue

variable {J T R : Type} [Fintype J] [Fintype T] [Ring R]

def letters {n : ℕ} (X : J → R) (w : Fin n → J) : R := (List.ofFn (X ∘ w)).prod

omit [Fintype J] in
theorem letters_cons {n : ℕ} (X : J → R) (w : Fin (n+1) → J) :
    letters X w = X (w 0) * letters X (fun i => w i.succ) := by
  simp [letters, List.ofFn_succ, Function.comp_def]

theorem sum_letters (X : J → R) (n : ℕ) :
    (∑ j, X j) ^ n = ∑ w : Fin n → J, letters X w := by
  induction n with
  | zero => simp [letters]
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp,
      Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    rw [letters_cons]
    simp

omit [Fintype J] in
theorem letters_ext {n : ℕ} {X Y : J → R} (w : Fin n → J)
    (h : ∀ i, X (w i) = Y (w i)) : letters X w = letters Y w := by
  rw [letters, letters, show X ∘ w = Y ∘ w from funext h]

omit [Fintype J] in
/-- Replacing the unique occurrence by its conditional mean kills the word.
The other factors are never reordered. -/
theorem singleton_kills (X : J → T → R) (hX : ∀ j, ∑ t, X j t = 0)
    (a : J → T) {n : ℕ} (w : Fin n → J) (i : Fin n)
    (hi : ∀ r, w r = w i → r = i) :
    ∑ t, letters (fun j => X j (Function.update a (w i) t j)) w = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      let u : Fin n → J := fun r => w r.succ
      have ht (t : T) :
          letters (fun j => X j (Function.update a (w 0) t j)) w =
            X (w 0) t * letters (fun j => X j (a j)) u := by
        rw [letters_cons, Function.update_self]
        congr 1
        apply letters_ext
        intro r
        have hn : w r.succ ≠ w 0 := fun e => Fin.succ_ne_zero _ (hi _ e)
        simp [hn]
      simp_rw [ht]
      rw [← sum_mul, hX, zero_mul]
    | succ i =>
      have hn : w 0 ≠ w i.succ := fun e => Fin.succ_ne_zero _ (hi _ e).symm
      simp_rw [letters_cons, Function.update_of_ne hn]
      rw [← mul_sum, ih (fun r => w r.succ) i
        (fun r e => Fin.succ_injective _ (hi _ e)), mul_zero]

theorem sum_update_zero (Z : (J → T) → ℝ) (j : J) [Nonempty T]
    (h : ∀ a, ∑ t, Z (Function.update a j t) = 0) :
    ∑ a, Z a = 0 := by
  let swap := fun p : (J → T) × T => (Function.update p.1 j p.2, p.1 j)
  have hinv : Function.Involutive swap := by
    rintro ⟨a,t⟩
    simp [swap, Function.update_idem]
  have he := Equiv.sum_comp (Function.Involutive.toPerm swap hinv) (fun p => Z p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ a, ∑ t, Z (Function.update a j t)) = ∑ a, ∑ _ : T, Z a at he
  simp only [h, sum_const_zero, sum_const, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

def repeated {n : ℕ} (w : Fin n → J) : Prop :=
  ∀ i, ∃ j, w j = w i ∧ j ≠ i

omit [Fintype J] in
theorem repeated_range {d : ℕ} (w : Fin (2*d) → J) (h : repeated w) :
    Fintype.card (Set.range w) ≤ d := by
  let S := univ.image w
  have hsum : (univ : Finset (Fin (2*d))).card =
      ∑ j ∈ S, (univ.filter fun i => w i = j).card :=
    card_eq_sum_card_fiberwise (fun i _ => mem_image_of_mem w (mem_univ i))
  have hle : ∑ _ ∈ S, 2 ≤ (univ : Finset (Fin (2*d))).card := by
    rw [hsum]
    apply sum_le_sum
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨r,hr,hn⟩ := h i
    exact one_lt_card.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,
      i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hn⟩
  have he : Fintype.card (Set.range w) = S.card := by
    rw [← Set.toFinset_card]
    congr 1
    ext
    simp [S]
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle
  omega

/-- Factor each surviving word through at most `d` names, without counting
partitions or paying a further factor for the number of distinct names. -/
theorem repeated_count (J : Type) [Fintype J] [Nonempty J] (d : ℕ) :
    (univ.filter fun w : Fin (2*d) → J => repeated w).card ≤
        d^(2*d) * Fintype.card J ^ d := by
  let f := fun p : (Fin (2*d) → Fin d) × (Fin d → J) => p.2 ∘ p.1
  have sub : (univ.filter fun w : Fin (2*d) → J => repeated w) ⊆ univ.image f := by
    intro w hw
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Set.range w) ≤ Fintype.card (Fin d) by
        simpa using repeated_range w (mem_filter.mp hw).2)
    let g := Function.extend e (fun x : Set.range w => x.val) (fun _ => Classical.arbitrary J)
    refine mem_image.mpr ⟨(fun i => e ⟨w i,i,rfl⟩,g), mem_univ _, ?_⟩
    funext i
    exact e.injective.extend_apply (fun x : Set.range w => x.val)
      (fun _ => Classical.arbitrary J) ⟨w i,i,rfl⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp

section Trace
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
theorem trace_upper (A : Matrix V V ℝ) : A.trace ≤ Fintype.card V * ‖A‖ := by
  calc
    _ ≤ ∑ _ : V, ‖A‖ := by
      apply sum_le_sum
      intro i _
      let x := EuclideanSpace.single i (1 : ℝ)
      have h := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
      have h₁ := (PiLp.norm_apply_le (p := 2) (toEuclideanCLM (𝕜 := ℝ) A x) i).trans h
      have ha : |A i i| ≤ ‖A‖ := by
        simpa [x, EuclideanSpace.single, l2_opNorm_toEuclideanCLM] using h₁
      exact (le_abs_self _).trans ha
    _ = _ := by simp

theorem norm_pow_le_trace (A : Matrix V V ℝ) (hA : A.IsHermitian) (d : ℕ) :
    ‖A‖^(2*d) ≤ (A^(2*d)).trace := by
  rw [hA.spectral_theorem, ← map_pow, diagonal_pow]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [trace_mul_cycle, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  let v : V → ℝ := RCLike.ofReal ∘ hA.eigenvalues
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun i => ‖v i‖) univ_nonempty
  have he : ‖v‖ = ‖v i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hm j (mem_univ _))
    (norm_le_pi_norm v i)
  change ‖v‖ ^ (2*d) ≤ ∑ j, (v j) ^ (2*d)
  rw [he, Real.norm_eq_abs, Even.pow_abs (even_two_mul _)]
  exact single_le_sum (f := fun j => v j ^ (2*d))
    (fun j _ => Even.pow_nonneg (even_two_mul _) _) hi

omit [Fintype J] in
theorem letters_norm {n : ℕ} (X : J → Matrix V V ℝ) (w : Fin n → J)
    {B : ℝ} (h : ∀ j, ‖X j‖ ≤ B) : ‖letters X w‖ ≤ B^n := by
  induction n with
  | zero => simp [letters]
  | succ n ih =>
    rw [letters_cons, pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h _) (ih _) (norm_nonneg _) ((norm_nonneg _).trans (h (w 0))))

variable [Nonempty J] [Nonempty T]

/-- Here the kernels themselves are symmetric, so dilation is unnecessary. -/
theorem trace_moment (X : J → T → Matrix V V ℝ)
    (hzero : ∀ j, ∑ t, X j t = 0) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j t, ‖X j t‖ ≤ B) (d : ℕ) :
    (∑ a : J → T, ((∑ j, X j (a j))^(2*d)).trace) ≤
      Fintype.card (J → T) * (Fintype.card V : ℝ) * d^(2*d) * Fintype.card J ^ d * B^(2*d) := by
  let value (w : Fin (2*d) → J) (a : J → T) := (letters (fun j => X j (a j)) w).trace
  let S := univ.filter fun w : Fin (2*d) → J => repeated w
  have hz (w : Fin (2*d) → J) (hw : ¬repeated w) : ∑ a : J → T, value w a = 0 := by
    unfold repeated at hw
    push Not at hw
    obtain ⟨i,hi⟩ := hw
    apply sum_update_zero _ (w i)
    intro a
    unfold value
    rw [← trace_sum, singleton_kills X hzero a w i hi, trace_zero]
  have bound (w : Fin (2*d) → J) :
      ∑ a : J → T, value w a ≤
        (Fintype.card (J → T) : ℝ) * (Fintype.card V * B^(2*d)) := by
    have ha (a : J → T) : value w a ≤ Fintype.card V * B^(2*d) :=
      (trace_upper _).trans (mul_le_mul_of_nonneg_left
        (letters_norm _ w fun j => hbound j (a j)) (Nat.cast_nonneg _))
    simpa using (sum_le_sum (fun a _ => ha a) (s := univ))
  simp_rw [sum_letters, trace_sum]
  rw [sum_comm]
  change (∑ w, ∑ a, value w a) ≤ _
  rw [← sum_subset (subset_univ S) (fun w _ hw => hz w fun hr => hw (mem_filter.mpr ⟨mem_univ _, hr⟩))]
  apply (sum_le_sum (fun w _ => bound w)).trans
  rw [sum_const, nsmul_eq_mul]
  have hs : (S.card : ℝ) ≤ (d:ℝ)^(2*d) * Fintype.card J ^ d := by
    exact_mod_cast repeated_count J d
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

omit [Fintype V] [DecidableEq V] [Nonempty V] [Nonempty J] in
theorem hermitian_sum (M : J → Matrix V V ℝ) (h : ∀ j, (M j).IsHermitian) :
    (∑ j, M j).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i k
  rw [Matrix.sum_apply, star_sum, Matrix.sum_apply]
  exact sum_congr rfl fun j _ => congrArg (fun A : Matrix V V ℝ => A i k) (h j).eq

/-- Choose a target string per label. No union over labels is necessary, since
the disjoint target strings for different labels can be chosen separately. -/
theorem exists_small_sum (X : J → T → Matrix V V ℝ)
    (hzero : ∀ j, ∑ t, X j t = 0) (hh : ∀ j t, (X j t).IsHermitian)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ j t, ‖X j t‖ ≤ B) {d : ℕ} (hd : 0 < d)
    (hV : Fintype.card V = 2^(4*d)) :
    ∃ a : J → T, ‖∑ j, X j (a j)‖ ≤ 4 * d * Real.sqrt (Fintype.card J) * B := by
  let r := 4 * (d:ℝ) * Real.sqrt (Fintype.card J) * B
  have hcard : (Fintype.card V : ℝ) = 4^(2*d) := by
    rw [hV, Nat.cast_pow, Nat.cast_ofNat, show 4*d = 2*(2*d) by ring, pow_mul]
    norm_num
  have hs : Real.sqrt (Fintype.card J) ^ (2*d) = (Fintype.card J : ℝ)^d := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  have hsum : (∑ a : J → T, ((∑ j, X j (a j))^(2*d)).trace) ≤
      ∑ _ : J → T, r^(2*d) := by
    apply (trace_moment X hzero hB hbound d).trans
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    unfold r
    rw [mul_pow, mul_pow, mul_pow, hs]
    exact le_of_eq (by ring)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hsum
  have hh' := hermitian_sum (fun j => X j (a j)) (fun j => hh _ _)
  exact ⟨a, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by positivity : 2*d ≠ 0)).mp
    ((norm_pow_le_trace _ hh' d).trans ha)⟩

end Trace

#print axioms trace_moment
#print axioms exists_small_sum

end K2.Catalogue
