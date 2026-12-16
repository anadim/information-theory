module

public import NetworkCoding.BroadcastLowerCert

@[expose] public section

/-!
# Balancing the two link budgets

Giving receiver `i` a private noiseless word of `dᵢ` bits per use translates
the corresponding upper boundary of the broadcast region by `dᵢ`. To undo
this operation, list all decisions consistent with the received noisy word
and restrict the message alphabet at random. The noiseless words may have
depended on *both* messages; fixing a single pair of words need not work.
-/

noncomputable section

namespace NetworkCoding.Diamond

open K2 Finset Real
open scoped Classical

variable {A B U L n d e : ℕ}

namespace Wire

private lemma restrict_scores (ha : 0 < A) (hb : 0 < B) (hu : 0 < U)
    (F : Fin A → ℝ) (G : Fin A → Fin A → ℝ) (H : (Fin U → Fin A) → Fin U → ℝ)
    {k ε : ℝ} (hsize : ((U - 1 : ℕ) : ℝ) * k ≤ ε * A)
    (hG : ∀ a, ∑ c, G a c ≤ B * k)
    (hs : ∀ f i, F (f i) ≤ H f i + ∑ j ∈ univ.erase i, G (f i) (f j)) :
    ∃ f, ((A * B : ℕ) : ℝ)⁻¹ * ∑ a, F a ≤
      ((U * B : ℕ) : ℝ)⁻¹ * ∑ i, H f i + ε := by
  let _ : NeZero A := ⟨ha.ne'⟩
  let m := (Fintype.card (Fin U → Fin A) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have ha' : 0 < Fintype.card (Fin A) := by simpa using ha
  have pair {i j : Fin U} (hij : i ≠ j) :
      m⁻¹ * ∑ f : Fin U → Fin A, G (f i) (f j) ≤ B * k / A := by
    unfold m
    rw [BroadcastLowerCert.avg_eval_two ha' hij G, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun a _ => hG a)
      (by positivity : 0 ≤ (A : ℝ)⁻¹ * (A : ℝ)⁻¹)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have step (i : Fin U) : (A : ℝ)⁻¹ * ∑ a, F a ≤ m⁻¹ * ∑ f, H f i + B * ε := by
    have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun f _ => hs f i)
      (inv_nonneg.mpr hm.le)
    have hone : m⁻¹ * ∑ f : Fin U → Fin A, F (f i) = (A : ℝ)⁻¹ * ∑ a, F a := by
      simpa only [Fintype.card_fin] using BroadcastLowerCert.avg_eval_one ha' i F
    rw [hone, sum_add_distrib, mul_add, sum_comm (t := univ.erase i),
      mul_sum (univ.erase i)] at h
    refine h.trans (add_le_add le_rfl ((sum_le_sum fun j hj =>
      pair (mem_erase.mp hj).1.symm).trans ?_))
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have h := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_const, sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty (show
      ∑ _ : Fin U → Fin A, m⁻¹ * ∑ f, ∑ i, H f i ≤ ∑ f, ∑ i, H f i by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hm.ne'])
  refine ⟨f, ?_⟩
  push_cast
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (U : ℝ) * B)).mp
  rw [mul_add, mul_inv_cancel_left₀ (by positivity : (U : ℝ) * B ≠ 0)]
  rw [show (U : ℝ) * B * (((A : ℝ) * B)⁻¹ * ∑ a, F a) = U * ((A : ℝ)⁻¹ * ∑ a, F a)
    by field_simp]
  linarith only [h, hf]

private def hit {V : Type} [Fintype V] (P : V → ℝ) (f : V → Fin A) (a : Fin A) :=
  ∑ v, if f v = a then P v else 0

private def mean (f : Fin A → Fin B → ℝ) :=
  ((A * B : ℕ) : ℝ)⁻¹ * ∑ a, ∑ b, f a b

private lemma mean_swap (f : Fin A → Fin B → ℝ) :
    mean f = mean (fun b a => f a b) := by rw [mean, mean, Nat.mul_comm A, sum_comm]

/-- Keep the success probability on the opposite arm as a weight. Thus
the two restrictions can be made in succession rather than jointly. -/
private lemma erase_word {V S : Type} [Fintype V] [Fintype S]
    (ha : 0 < A) (hb : 0 < B) (hu : 0 < U) {ε : ℝ}
    (hsize : ((U - 1 : ℕ) : ℝ) * Fintype.card S ≤ ε * A)
    (P : Fin A → Fin B → V → ℝ) (hp : ∀ a b v, 0 ≤ P a b v) (hs : ∀ a b, ∑ v, P a b v = 1)
    (w : Fin A → Fin B → ℝ) (hw : ∀ a b, 0 ≤ w a b) (hw' : ∀ a b, w a b ≤ 1)
    (d : V → S → Fin A) (s : Fin A → Fin B → S) :
    ∃ (f : Fin U → Fin A) (g : V → Fin U),
      mean (fun a b => hit (P a b) (fun v => d v (s a b)) a * w a b) ≤
        mean (fun i b => hit (P (f i) b) g i * w (f i) b) + ε := by
  let list (v : V) := univ.image (d v)
  let g (f : Fin U → Fin A) (v : V) :=
    if h : ∃ i, f i ∈ list v then h.choose else ⟨0,hu⟩
  let F a := ∑ b, hit (P a b) (fun v => d v (s a b)) a * w a b
  let G a c := ∑ b, ∑ v, if c ∈ list v then P a b v * w a b else 0
  let H f i := ∑ b, hit (P (f i) b) (g f) i * w (f i) b
  have hG (a) : ∑ c, G a c ≤ (B : ℝ) * Fintype.card S := by
    unfold G
    rw [sum_comm]
    have bound (b) : (∑ c, ∑ v, if c ∈ list v then P a b v * w a b else 0) ≤
        (Fintype.card S : ℝ) := by
      rw [sum_comm]
      calc
        _ ≤ ∑ v, Fintype.card S * (P a b v * w a b) := by
          refine sum_le_sum fun v _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans
            (card_univ : (univ : Finset S).card = _).le)) (mul_nonneg (hp _ _ _) (hw _ _))
        _ ≤ _ := by
          rw [← mul_sum, ← sum_mul, hs, one_mul]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hw' _ _)
    exact (sum_le_sum fun b _ => bound b).trans_eq (by simp)
  have point (f : Fin U → Fin A) (i : Fin U) :
      F (f i) ≤ H f i + ∑ j ∈ univ.erase i, G (f i) (f j) := by
    dsimp only [F, H, G, hit]
    rw [sum_comm (s := univ.erase i), ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [sum_mul, sum_mul, sum_comm (s := univ.erase i), ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have nn := mul_nonneg (hp (f i) b v) (hw (f i) b)
    have nh (j : Fin U) : 0 ≤ if f j ∈ list v then P (f i) b v * w (f i) b else 0 :=
      by split <;> first | exact nn | exact le_rfl
    have nc := sum_nonneg (s := univ.erase i) fun j _ => nh j
    by_cases h : d v (s (f i) b) = f i
    · rw [ite_eq_left h]
      by_cases he : g f v = i
      · rw [ite_eq_left he]; exact le_add_of_nonneg_right nc
      have hex : ∃ j, f j ∈ list v := ⟨i, mem_image.mpr ⟨_, mem_univ _, h⟩⟩
      have hi : f (g f v) ∈ list v := by simpa only [g, dite_eq_left hex] using hex.choose_spec
      rw [ite_eq_right he, zero_mul, zero_add]
      have hx := single_le_sum (fun j _ => nh j) (mem_erase.mpr ⟨he, mem_univ _⟩)
      rwa [ite_eq_left hi] at hx
    · rw [ite_eq_right h, zero_mul]
      refine add_nonneg ?_ nc
      split
      · exact nn
      · rw [zero_mul]
  obtain ⟨f, hf⟩ := restrict_scores ha hb hu F G H hsize hG point
  exact ⟨f, g f, hf⟩

def labelled {b s : ℕ} (p : Fin b → ℚ) (i : Fin s) (y : Fin (b * s)) : ℚ :=
  if (finProdFinEquiv.symm y).2 = i then p (finProdFinEquiv.symm y).1 else 0

lemma sum_labelled {b s : ℕ} (p : Fin b → ℚ) (i : Fin s) :
    ∑ y, labelled p i y = ∑ y, p y := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := b) (n := s)), Fintype.sum_prod_type]
  simp [labelled]

end Wire

/-- Append two independent noiseless input coordinates. Each receiver sees
only its own extra coordinate. -/
def privateWires (W : RationalDMBC) (d e : ℕ) : RationalDMBC where
  a := W.a * (2^d * 2^e)
  b := W.b * 2^d
  c := W.c * 2^e
  a_pos := Nat.mul_pos W.a_pos (by positivity)
  b_pos := Nat.mul_pos W.b_pos (by positivity)
  c_pos := Nat.mul_pos W.c_pos (by positivity)
  W_Y x := Wire.labelled (W.W_Y (finProdFinEquiv.symm x).1)
    (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1
  W_Z x := Wire.labelled (W.W_Z (finProdFinEquiv.symm x).1)
    (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2
  W_Y_nonneg _ _ := by unfold Wire.labelled; split; exact W.W_Y_nonneg _ _; exact le_rfl
  W_Z_nonneg _ _ := by unfold Wire.labelled; split; exact W.W_Z_nonneg _ _; exact le_rfl
  W_Y_sum_one _ := (Wire.sum_labelled _ _).trans (W.W_Y_sum_one _)
  W_Z_sum_one _ := (Wire.sum_labelled _ _).trans (W.W_Z_sum_one _)

namespace Wire

private abbrev Letters (n a : ℕ) := Fin n → Fin a

private def pair (n a b : ℕ) : Letters n a × Letters n b ≃ Letters n (a * b) :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin a) (fun _ => Fin b)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)

private def triple (n a s t : ℕ) :
    Letters n a × Letters n s × Letters n t ≃ Letters n (a * (s * t)) :=
  ((Equiv.refl _).prodCongr (pair n s t)).trans (pair n a (s*t))

private def message (n a s : ℕ) : Fin a × Letters n s ≃ Fin (a * s^n) :=
  Fintype.equivOfCardEq (by simp [Letters])

private lemma hit_labelled {b s : ℕ} (P : Fin n → Fin b → ℚ) (u : Letters n s)
    (f : Letters n (b * s) → Fin A) (a : Fin A) :
    hit (fun z => ∏ i, (labelled (P i) (u i) (z i) : ℝ)) f a =
      hit (fun y => ∏ i, (P i (y i) : ℝ)) (fun y => f (pair n b s (y,u))) a := by
  unfold hit
  rw [← Equiv.sum_comp (pair n b s), Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp [pair, labelled]
    rfl
  intro v _ hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  split
  · exact prod_eq_zero (mem_univ i) (by simp [pair, labelled, hi])
  · rfl

variable {W : RationalDMBC}

private lemma successY (C : Code (privateWires W d e) n A B) (a : Fin A) (b : Fin B) :
    let x := (triple n W.a (2^d) (2^e)).symm (C.enc a b)
    C.successProbY a b = hit (W.blockProbY x.1)
      (fun y => C.decY (pair n W.b (2^d) (y,x.2.1))) a := by
  intro x
  exact hit_labelled (fun i => W.W_Y (x.1 i)) x.2.1 C.decY a

private lemma successZ (C : Code (privateWires W d e) n A B) (a : Fin A) (b : Fin B) :
    let x := (triple n W.a (2^d) (2^e)).symm (C.enc a b)
    C.successProbZ a b = hit (W.blockProbZ x.1)
      (fun z => C.decZ (pair n W.c (2^e) (z,x.2.2))) b := by
  intro x
  exact hit_labelled (fun i => W.W_Z (x.1 i)) x.2.2 C.decZ b

private lemma lift_code (C : Code W n A B) (ha : 0 < A) (hb : 0 < B) (d e : ℕ) :
    ∃ K : Code (privateWires W d e) n (A * (2^d)^n) (B * (2^e)^n),
      K.avgJointError = C.avgJointError := by
  let I := message n A (2^d)
  let J := message n B (2^e)
  let K : Code (privateWires W d e) n (A * (2^d)^n) (B * (2^e)^n) := {
    enc := fun i j => triple n W.a (2^d) (2^e)
      (C.enc (I.symm i).1 (J.symm j).1, (I.symm i).2, (J.symm j).2)
    decY := fun v => let y := (pair n W.b (2^d)).symm v; I (C.decY y.1, y.2)
    decZ := fun v => let z := (pair n W.c (2^e)).symm v; J (C.decZ z.1, z.2) }
  have h (i j) : K.jointSuccessProb (I i) (J j) = C.jointSuccessProb i.1 j.1 := by
    rw [Code.jointSuccessProb_eq_mul, Code.jointSuccessProb_eq_mul, successY, successZ]
    rcases i with ⟨a,u⟩
    rcases j with ⟨b,v⟩
    simp [K, hit, Code.successProbY, Code.successProbZ]
  refine ⟨K, ?_⟩
  unfold Code.avgJointError Code.avgJointSuccess
  rw [← Equiv.sum_comp I]
  simp_rw [← Equiv.sum_comp J, h]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Letters,
    Fintype.card_fun, Fintype.card_fin, ← mul_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private lemma joint_mean (C : Code W n A B) :
    C.avgJointSuccess = mean (fun a b => C.successProbY a b * C.successProbZ a b) := by
  simp only [Code.avgJointSuccess, Code.jointSuccessProb_eq_mul, mean]

private lemma strip_code (C : Code (privateWires W d e) n A B)
    (ha : 0 < A) (hb : 0 < B) (hu : 0 < U) (hl : 0 < L) {ε : ℝ}
    (hy : ((U - 1 : ℕ) : ℝ) * Fintype.card (Letters n (2^d)) ≤ ε * A)
    (hz : ((L - 1 : ℕ) : ℝ) * Fintype.card (Letters n (2^e)) ≤ ε * B) :
    ∃ K : Code W n U L, K.avgJointError ≤ C.avgJointError + 2 * ε := by
  let x a b := (triple n W.a (2^d) (2^e)).symm (C.enc a b)
  obtain ⟨f, y, hY⟩ := erase_word ha hb hu hy
    (fun a b => W.blockProbY (x a b).1) (fun _ _ => W.blockProbY_nonneg _)
    (fun _ _ => W.sum_blockProbY _) C.successProbZ C.successProbZ_nonneg C.successProbZ_le_one
    (fun v s => C.decY (pair n W.b (2^d) (v,s))) (fun a b => (x a b).2.1)
  let w b i := hit (W.blockProbY (x (f i) b).1) y i
  have hw (b i) : 0 ≤ w b i :=
    sum_nonneg fun _ _ => by split; exact W.blockProbY_nonneg _ _; exact le_rfl
  have hw' (b i) : w b i ≤ 1 := by
    refine le_trans ?_ (W.sum_blockProbY (x (f i) b).1).le
    exact sum_le_sum fun _ _ => by split; exact le_rfl; exact W.blockProbY_nonneg _ _
  obtain ⟨g, z, hZ⟩ := erase_word hb hu hl hz
    (fun b i => W.blockProbZ (x (f i) b).1) (fun _ _ => W.blockProbZ_nonneg _)
    (fun _ _ => W.sum_blockProbZ _) w hw hw'
    (fun v s => C.decZ (pair n W.c (2^e) (v,s))) (fun b i => (x (f i) b).2.2)
  let K : Code W n U L := ⟨fun i j => (x (f i) (g j)).1, y, z⟩
  have h₁ : C.avgJointSuccess ≤ mean (fun i b => w b i * C.successProbZ (f i) b) + ε := by
    rw [joint_mean]
    simp_rw [successY]
    exact hY
  have h₂ : mean (fun i b => w b i * C.successProbZ (f i) b) ≤ K.avgJointSuccess + ε := by
    rw [joint_mean, mean_swap, mean_swap (fun i j => K.successProbY i j * K.successProbZ i j)]
    simp_rw [mul_comm (w _ _), mul_comm (K.successProbY _ _), successZ]
    exact hZ
  refine ⟨K, ?_⟩
  unfold Code.avgJointError
  linarith only [h₁, h₂]

private lemma lift_rate (hn : 0 < n) (ha : 0 < A) (d : ℕ) :
    logb 2 ((A * (2^d)^n : ℕ) : ℝ) / n = logb 2 (A : ℝ) / n + d := by
  push_cast
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
    logb_self_eq_one (by norm_num), mul_one, add_div, mul_div_cancel_left₀ _ (by positivity)]

private lemma strip_size {δ R : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    (hc : -logb 2 δ ≤ n * δ) (ha : 0 < A)
    (hr : R - δ ≤ logb 2 (A : ℝ) / n) (d : ℕ) :
    ∃ U : ℕ, 0 < U ∧ ((U - 1 : ℕ) : ℝ) * Fintype.card (Letters n (2^d)) ≤ δ * A ∧
      max 0 (R - d) - 3 * δ ≤ logb 2 (U : ℝ) / n := by
  let q := δ * A / ((2 : ℝ)^d)^n
  let U := ⌈q⌉₊
  have hp : 0 < q := by unfold q; positivity
  have hu : 0 < U := Nat.ceil_pos.mpr hp
  refine ⟨U, hu, ?_, ?_⟩
  · simp only [Letters, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← le_div_iff₀ (by positivity), Nat.cast_sub hu, Nat.cast_one, sub_le_iff_le_add]
    exact (Nat.ceil_lt_add_one hp.le).le
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp (Nat.le_ceil q)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change logb 2 (δ * A / ((2 : ℝ)^d)^n) ≤ logb 2 (U : ℝ) at hl
  rw [logb_div (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hl
  rw [le_div_iff₀ hn'] at hr
  rw [sub_le_iff_le_add, max_le_iff]
  refine ⟨add_nonneg (div_nonneg (logb_nonneg (by norm_num)
    (show 1 ≤ (U : ℝ) by exact_mod_cast hu)) hn'.le) (by positivity), ?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ hn']
  linarith only [hr, hl, hc, mul_pos hδ hn']

open BroadcastLowerCert Primrec in
/-- In row-major order the old letters are the quotients, and the new
labels are the residues. Only matching labels copy a table entry. -/
private lemma primrec_table {α : Type} [Primcodable α] {a b r s : α → ℕ}
    {table : α → List (ℕ × ℕ)} {u : α → ℕ → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) (hs : Primrec s)
    (ht : Primrec table) (hu : Primrec₂ u)
    (P : ∀ x, Fin (a x) → Fin (b x) → ℚ) (tag : ∀ x, Fin (r x) → Fin (s x))
    (hP : ∀ x i j, getPairD (table x) (i.val * b x + j.val) = ratToPair (P x i j))
    (htag : ∀ x i, u x i.val = (tag x i).val) :
    Primrec fun x => List.ofFn (fun k : Fin (a x * r x * (b x * s x)) =>
      let xy := finProdFinEquiv.symm k
      let it := finProdFinEquiv.symm xy.1
      ratToPair (labelled (P x it.1) (tag x it.2) xy.2)) := by
  have hw := nat_mul.comp hb hs
  have hx := nat_div.comp (snd (α := α) (β := ℕ)) (hw.comp fst)
  have hy := nat_mod.comp (snd (α := α) (β := ℕ)) (hw.comp fst)
  have hm := Primrec.eq.comp (nat_mod.comp hy (hs.comp fst))
    (hu.comp fst (nat_mod.comp hx (hr.comp fst)))
  have hi := nat_add.comp (nat_mul.comp (nat_div.comp hx (hr.comp fst)) (hb.comp fst))
    (nat_div.comp hy (hs.comp fst))
  have he := Primrec.ite hm (primrec₂_getPairD.comp (ht.comp fst) hi) (const (0,1))
  refine (list_map (list_range.comp (nat_mul.comp (nat_mul.comp ha hr) hw)) he.to₂).of_eq
    fun x => ?_
  apply List.ext_getElem (by simp)
  intro k _ hk
  rw [List.length_ofFn] at hk
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let xy := finProdFinEquiv.symm (⟨k,hk⟩ : Fin (a x * r x * (b x * s x)))
  let it := finProdFinEquiv.symm xy.1
  let jv := finProdFinEquiv.symm xy.2
  change (if jv.2.val = u x it.2.val then getPairD (table x) (it.1.val * b x + jv.1.val)
    else (0,1)) = ratToPair (if jv.2 = tag x it.2 then P x it.1 jv.1 else 0)
  simp only [htag, Fin.val_inj, hP]
  split <;> rfl

end Wire

open Primrec in
theorem computable_privateWires :
    Computable₂ fun W (p : ℕ × ℕ) => privateWires W p.1 p.2 := by
  refine ((RationalDMBC.computable_iff
    (fun t : RationalDMBC × ℕ × ℕ => privateWires t.1 t.2.1 t.2.2)).mpr ?_).to₂
  have hw : Primrec (fun t : RationalDMBC × ℕ × ℕ => t.1.toRaw) :=
    RationalDMBC.primrec_toRaw.comp fst
  have ha := fst.comp hw
  have hb := fst.comp (snd.comp hw)
  have hc := fst.comp (snd.comp (snd.comp hw))
  have ht := snd.comp (snd.comp (snd.comp hw))
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hd := hp.comp (const 2) (fst.comp (snd (α := RationalDMBC) (β := ℕ × ℕ)))
  have he := hp.comp (const 2) (snd.comp (snd (α := RationalDMBC) (β := ℕ × ℕ)))
  have hr := nat_mul.comp hd he
  have hY := Wire.primrec_table ha hb hr hd (fst.comp ht) (nat_div.comp snd (he.comp fst)).to₂
    (fun x => x.1.W_Y) (fun _ i => (finProdFinEquiv.symm i).1)
    (fun x => BroadcastLowerCert.getPairD_toRaw_Y x.1) (fun _ _ => rfl)
  have hZ := Wire.primrec_table ha hc hr he (snd.comp ht) (nat_mod.comp snd (he.comp fst)).to₂
    (fun x => x.1.W_Z) (fun _ i => (finProdFinEquiv.symm i).2)
    (fun x => BroadcastLowerCert.getPairD_toRaw_Z x.1) (fun _ _ => rfl)
  exact ((nat_mul.comp ha hr).pair ((nat_mul.comp hb hd).pair
    ((nat_mul.comp hc he).pair (hY.pair hZ)))).to_comp

open Wire in
/-- Exact private-wire translation, including the cases when either
requested rate fits entirely on its noiseless wire. -/
theorem privateWires_region (W : RationalDMBC) (d e : ℕ) (R : ℝ × ℝ) :
    InCapacityRegion (privateWires W d e) R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      InCapacityRegion W (max 0 (R.1 - d), max 0 (R.2 - e)) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, le_max_left _ _, le_max_left _ _, fun ε hε => ?_⟩
    let δ := ε / 3
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N, hN⟩ := h.2.2 δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (-logb 2 δ / δ)
    refine ⟨max N K, fun n hn hn' => ?_⟩
    obtain ⟨A, B, C, ha, hb, hA, hB, herr⟩ := hN n (le_of_max_le_left hn) hn'
    have hc := (div_le_iff₀ hδ).mp (hK.le.trans (Nat.cast_le.mpr (le_of_max_le_right hn)))
    obtain ⟨U, hu, hU, hY⟩ := strip_size hδ hn' hc ha hA d
    obtain ⟨L, hl, hL, hZ⟩ := strip_size hδ hn' hc hb hB e
    obtain ⟨D, hD⟩ := strip_code C ha hb hu hl hU hL
    rw [show 3 * δ = ε by unfold δ; ring] at hY hZ
    exact ⟨U, L, D, hu, hl, hY, hZ, by unfold δ at *; linarith only [herr, hD]⟩
  · rintro ⟨hy, hz, h⟩
    refine ⟨hy, hz, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h.2.2 ε hε
    refine ⟨N, fun n hn hn' => ?_⟩
    obtain ⟨A, B, C, ha, hb, hA, hB, herr⟩ := hN n hn hn'
    obtain ⟨K, hK⟩ := lift_code C ha hb d e
    refine ⟨_, _, K, by positivity, by positivity, ?_, ?_, hK.le.trans herr⟩
    · rw [lift_rate hn' ha]
      dsimp only at hA
      linarith [le_max_right (0 : ℝ) (R.1 - d)]
    · rw [lift_rate hn' hb]
      dsimp only at hB
      linarith [le_max_right (0 : ℝ) (R.2 - e)]

/-- The common target is strictly positive, even at either axis. The
same translation works after the quantitative converse loses `δ` bits. -/
theorem privateWires_diagonal (W : RationalDMBC) (p : ℕ × ℕ) (δ : ℝ) :
    let r := max 0 (((p.1 + p.2 + 1 : ℕ) : ℝ) - δ)
    InCapacityRegion (privateWires W (p.2+1) (p.1+1)) (r,r) ↔
      InCapacityRegion W (max 0 ((p.1 : ℝ) - δ), max 0 ((p.2 : ℝ) - δ)) := by
  intro r
  have hr : 0 ≤ r := le_max_left _ _
  rw [privateWires_region, and_iff_right hr, and_iff_right hr]
  have h (a b : ℕ) :
      max 0 (max 0 (((a+b+1 : ℕ) : ℝ) - δ) - ((b+1 : ℕ) : ℝ)) = max 0 ((a : ℝ) - δ) := by
    rw [← max_sub_sub_right, ← max_assoc, max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg _))]
    push_cast
    ring_nf
  dsimp only [r]
  rw [h, Nat.add_comm p.1, h]

end NetworkCoding.Diamond

#print axioms NetworkCoding.Diamond.privateWires_region
#print axioms NetworkCoding.Diamond.privateWires_diagonal
#print axioms NetworkCoding.Diamond.computable_privateWires

end
