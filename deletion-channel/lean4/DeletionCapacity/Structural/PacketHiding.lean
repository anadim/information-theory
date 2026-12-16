import DeletionCapacity.Structural.PacketAlgebra
import DeletionCapacity.Structural.PeriodicOrbits
import DeletionCapacity.Structural.FiniteRankBridge
import DeletionCapacity.Structural.InformationSpine
import DeletionCapacity.Structural.CutCost

/-! # Hiding signed packets in a periodic deletion background -/

namespace DeletionCapacity.Structural.Packet

open BDCFormal Finset Topology Information
open Filter hiding join

set_option autoImplicit false
noncomputable section

def bin (p : ℝ) (n j : ℕ) : ℝ :=
  p ^ j * (1-p) ^ (n-j) * n.choose j

/-- The zero boundary is not the zeroth mass of the unshifted law. -/
def lag (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

variable {p : ℝ}

theorem bin_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (n j : ℕ) : 0 ≤ bin p n j := by
  have := sub_nonneg.mpr hp'
  unfold bin
  positivity

theorem bin_total (p : ℝ) (n : ℕ) : ∑ j ∈ range (n+1), bin p n j = 1 := by
  rw [show (∑ j ∈ range (n+1), bin p n j) = (p+(1-p))^n from (add_pow ..).symm]
  simp

@[simp] theorem bin_last (p : ℝ) (n : ℕ) : bin p n (n+1) = 0 := by simp [bin]

theorem bin_success (p : ℝ) (n j : ℕ) :
    ((n:ℝ)+1)*p*lag (bin p n) j = j * bin p (n+1) j := by
  cases j with
  | zero => simp [lag]
  | succ j =>
    have e : ((n:ℝ)+1)*n.choose j = ((n+1).choose (j+1):ℝ) * (j+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    simp only [lag, bin, Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination p * p^j * (1-p)^(n-j) * e

theorem bin_failure (p : ℝ) (n j : ℕ) (hj : j ≤ n+1) :
    ((n:ℝ)+1)*(1-p)*bin p n j = (n+1-(j:ℝ)) * bin p (n+1) j := by
  rcases hj.eq_or_lt with rfl | h
  · simp
  have e : (n.choose j:ℝ) * (n+1) = ((n+1).choose j:ℝ) * (n+1-(j:ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n j)
  rw [bin, bin, show n+1-j = n-j+1 by omega, pow_succ]
  linear_combination p^j * (1-p)^(n-j) * (1-p) * e

theorem bin_centered (p : ℝ) (n j : ℕ) (hj : j ≤ n+1) :
    ((n:ℝ)+1)*p*(1-p)*(lag (bin p n) j - bin p n j) =
      (j-((n:ℝ)+1)*p)*bin p (n+1) j := by
  linear_combination (1-p) * bin_success p n j - p * bin_failure p n j hj

theorem bin_step (p : ℝ) (n j : ℕ) (hj : j ≤ n+1) :
    bin p (n+1) j = p * lag (bin p n) j + (1-p)*bin p n j := by
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  linear_combination -bin_success p n j - bin_failure p n j hj

private theorem shift_sum (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1+1), (lag (bin p n) j - bin p n j)*f j =
      ∑ j ∈ range (n+1), bin p n j * (f (j+1)-f j) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [sum_range_succ' (fun j => lag (bin p n) j * f j),
    sum_range_succ (fun j => bin p n j * f j)]
  simp [lag]

/-- Discrete integration by parts gives the variance from the same identity. -/
theorem bin_variance (p : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), bin p n j * ((j:ℝ)-n*p)^2 = n*p*(1-p) := by
  cases n with
  | zero => simp
  | succ n =>
    let f := fun j : ℕ => (j:ℝ)-((n:ℝ)+1)*p
    push_cast
    calc
      _ = ((n:ℝ)+1)*p*(1-p) *
            ∑ j ∈ range (n+1+1), (lag (bin p n) j - bin p n j)*f j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← mul_assoc, bin_centered _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]
        dsimp [f]
        ring
      _ = _ := by
        rw [shift_sum]
        have h (j : ℕ) : f (j+1) - f j = 1 := by dsimp [f]; push_cast; ring
        simp only [h, mul_one, bin_total]

def shiftNorm (p : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1+1), |lag (bin p n) j - bin p n j|

theorem shiftNorm_sq (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    ((n:ℝ)+1)*p*(1-p) * shiftNorm p n ^ 2 ≤ 1 := by
  let a := ((n:ℝ)+1)*p*(1-p)
  have ha : 0 < a := mul_pos (by positivity) (sub_pos.mpr hp')
  let f := fun j : ℕ => (j:ℝ)-((n:ℝ)+1)*p
  let b := bin p (n+1)
  have hb : ∀ j, 0 ≤ b j := bin_nonneg hp.le hp'.le _
  have hv : ∑ j ∈ range (n+1+1), b j * (f j)^2 = a := by
    simpa only [Nat.cast_add, Nat.cast_one] using bin_variance p (n+1)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1+1))
    (f := b) (g := fun j => b j * (f j)^2)
    (r := fun j => a * |lag (bin p n) j - bin p n j|)
    (fun j _ => hb j) (fun j _ => mul_nonneg (hb j) (sq_nonneg _)) (by
      intro j hj
      rw [← abs_of_pos ha, ← abs_mul, sq_abs]
      change (((n:ℝ)+1)*p*(1-p)*(lag (bin p n) j - bin p n j))^2 ≤ _
      rw [bin_centered _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]
      exact le_of_eq (by dsimp [b, f]; ring))
  rw [show (∑ j ∈ range (n+1+1), b j) = 1 from bin_total .., hv, one_mul, ← mul_sum,
    mul_pow] at h
  apply le_of_mul_le_mul_left _ ha
  change a * (a * shiftNorm p n ^ 2) ≤ _
  rw [← mul_assoc, ← sq, mul_one]
  exact h

theorem bin_peak (p : ℝ) (n j : ℕ) (hj : j ≤ n) :
    2 * bin p n j ≤ shiftNorm p n := by
  let f := fun i : ℕ => if i ≤ j then (-1 : ℝ) else 1
  have e : ∑ i ∈ range (n+1), bin p n i * (f (i+1)-f i) = 2 * bin p n j := by
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · norm_num [f, mul_comm]
    intro i _ hi
    have h : i+1 ≤ j ↔ i ≤ j := by omega
    simp [f, h]
  rw [← e, ← shift_sum]
  apply sum_le_sum
  intro i _
  dsimp [f]
  split
  · rw [mul_neg_one]; exact neg_le_abs _
  · rw [mul_one]; exact le_abs_self _

theorem shiftNorm_eq (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    ∃ j ≤ n, shiftNorm p n = 2 * bin p n j := by
  let j := ⌊((n:ℝ)+1)*p⌋₊
  have hb : (j:ℝ) ≤ ((n:ℝ)+1)*p := Nat.floor_le (by positivity)
  have hc : ((n:ℝ)+1)*p < j+1 := Nat.lt_floor_add_one _
  have hd : j ≤ n := Nat.le_of_lt_succ (by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    exact hb.trans_lt (mul_lt_of_lt_one_right (by positivity) hp'))
  let f := fun i : ℕ => if i ≤ j then (-1 : ℝ) else 1
  refine ⟨j, hd, ?_⟩
  have he : shiftNorm p n =
      ∑ i ∈ range (n+1+1), (lag (bin p n) i - bin p n i)*f i := by
    apply sum_congr rfl
    intro i hi
    have ha : 0 < ((n:ℝ)+1)*p*(1-p) := mul_pos (by positivity) (sub_pos.mpr hp')
    have e := bin_centered p n i (Nat.le_of_lt_succ (mem_range.mp hi))
    have h := bin_nonneg hp.le hp'.le (n+1) i
    dsimp only [f]
    split
    · rename_i hij
      have h' := sub_nonpos.mpr ((Nat.cast_le.mpr hij).trans hb)
      rw [abs_of_nonpos (nonpos_of_mul_nonpos_right
        (e.trans_le (mul_nonpos_of_nonpos_of_nonneg h' h)) ha), mul_neg_one]
    · rename_i hij
      have hi' : (j:ℝ)+1 ≤ i := by exact_mod_cast (Nat.lt_of_not_ge hij)
      rw [abs_of_nonneg (nonneg_of_mul_nonneg_right
        ((mul_nonneg (sub_nonneg.mpr (hc.le.trans hi')) h).trans_eq e.symm) ha), mul_one]
  rw [he, shift_sum, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · norm_num [f, mul_comm]
  intro i _ hi
  have h : i+1 ≤ j ↔ i ≤ j := by omega
  simp [f, h]

theorem variation_pow_le {A : Signed} (h : variation A ≤ 1) (n : ℕ) :
    variation (A ^ n) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (variation_mul ..).trans ((mul_le_of_le_one_right (variation_nonneg _) h).trans ih)

theorem bin_expand (A : Signed) (p : ℝ) (n : ℕ) :
    (p • A + (1-p) • (1:Signed)) ^ n =
      ∑ j ∈ range (n+1), bin p n j • A^j := by
  rw [((Commute.one_right (p • A)).smul_right (1-p)).add_pow]
  apply sum_congr rfl
  intro j _
  rw [smul_pow, smul_pow, one_pow, smul_mul_assoc, mul_smul_comm, mul_one,
    smul_smul, bin, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_comm (n.choose j : ℝ)]

theorem bin_smooth (A : Signed) (h : variation A ≤ 1) (hp : 0 < p) (hp' : p < 1)
    (n : ℕ) (B : Signed) (hb : B = p • A + (1-p) • (1:Signed)) :
    ((n:ℝ)+1)*p*(1-p) * variation (B^(n+1) - B^n) ^ 2 ≤ p^2 := by
  have e : B^(n+1) - B^n =
      ∑ j ∈ range (n+1+1), (p * (lag (bin p n) j - bin p n j)) • A^j := by
    subst B
    rw [bin_expand, bin_expand]
    have ep : ∑ j ∈ range (n+1), bin p n j • A^j =
        ∑ j ∈ range (n+1+1), bin p n j • A^j := by rw [sum_range_succ _ (n+1)]; simp
    rw [ep, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← sub_smul, bin_step _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]
    congr 1
    ring
  have hv : variation (B^(n+1) - B^n) ≤ p * shiftNorm p n := by
    rw [e, shiftNorm, mul_sum]
    refine (variation_sum ..).trans (sum_le_sum fun i _ => ?_)
    refine (variation_smul ..).trans ((mul_le_of_le_one_right (abs_nonneg _)
      (variation_pow_le h i)).trans ?_)
    rw [abs_mul, abs_of_pos hp]
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (variation_nonneg _) hv 2)
    (mul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*p) (sub_nonneg.mpr hp'.le))
  rw [mul_pow, mul_left_comm] at hn
  exact hn.trans (mul_le_of_le_one_right (sq_nonneg _) (shiftNorm_sq hp hp' n))

open MonoidAlgebra

def atom (P : Signed) (x : Word) := P.coeff (FreeMonoid.ofList x)

def mean (f : Word → ℝ) : Signed →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun w : FreeMonoid Bool => f w.toList)).comp
    (coeffLinearEquiv ℝ).toLinearMap

theorem mean_apply (f : Word → ℝ) (P : Signed) :
    mean f P = ∑ w ∈ P.coeff.support, P.coeff w * f w.toList := rfl

@[simp] theorem mean_single (f : Word → ℝ) (x : FreeMonoid Bool) (r : ℝ) :
    mean f (single x r) = r * f x.toList := by
  change (Finsupp.single x r).sum (fun w a => a * f w.toList) = _
  rw [Finsupp.sum_single_index (by simp)]

@[simp] theorem mean_one (f : Word → ℝ) : mean f 1 = f [] := by simp [one_def]

theorem mean_encode {α : Type} [Fintype α] (P : Law α) (g : α → Word) (f : Word → ℝ) :
    mean f (encode P g) = ∑ i, P.mass i * f (g i) := by simp [encode]

theorem mean_mul (P Q : Signed) (f : Word → ℝ) :
    mean f (P*Q) = mean (fun x => mean (fun y => f (x ++ y)) Q) P := by
  rw [MonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, mean_single, FreeMonoid.toList_mul]
  simp only [mean_apply, mul_sum, mul_assoc]

theorem atom_eq (P : Signed) (x : Word) :
    atom P x = mean (fun y => if y = x then 1 else 0) P := by
  classical
  have e (w : FreeMonoid Bool) : w.toList = x ↔ w = FreeMonoid.ofList x :=
    FreeMonoid.toList.eq_symm_apply.symm
  simp only [mean_apply, e, mul_ite, mul_one, mul_zero, sum_ite_eq', atom]
  split
  · rfl
  · rename_i h
    exact Finsupp.notMem_support_iff.mp h

theorem atom_nonneg {P : Signed} (h : IsLaw P) (x : Word) : 0 ≤ atom P x := h.nonneg _

theorem mean_abs (P : Signed) {f : Word → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |mean f P| ≤ variation P := by
  rw [mean_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

theorem variation_dual (P : Signed) (b : ℝ)
    (h : ∀ f : Word → ℝ, (∀ x, |f x| ≤ 1) → mean f P ≤ b) : variation P ≤ b := by
  let f := fun x => if 0 ≤ atom P x then (1:ℝ) else -1
  have hm : variation P = mean f P := by
    rw [mean_apply]
    apply sum_congr rfl
    intro w _
    change |P.coeff w| = P.coeff w * (if 0 ≤ P.coeff w then 1 else -1)
    split
    · rename_i hw; rw [abs_of_nonneg hw, mul_one]
    · rename_i hw; rw [abs_of_neg (not_le.mp hw), mul_neg_one]
  exact hm.trans_le (h f (fun x => by unfold f; split <;> norm_num))

theorem mean_const {P : Signed} (h : IsLaw P) (a : ℝ) : mean (fun _ => a) P = a := by
  rw [mean_apply, ← sum_mul, ← total_eq, h.1, one_mul]

theorem mean_mono {P : Signed} (h : IsLaw P) {f g : Word → ℝ} (he : ∀ x, f x ≤ g x) :
    mean f P ≤ mean g P :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (he w.toList) (h.nonneg w)

theorem mean_add (P : Signed) (f g : Word → ℝ) :
    mean (fun y => f y + g y) P = mean f P + mean g P := by
  simp only [mean_apply, mul_add, sum_add_distrib]

theorem mean_sub (P : Signed) (f g : Word → ℝ) :
    mean (fun y => f y - g y) P = mean f P - mean g P := by
  simp only [mean_apply, mul_sub, sum_sub_distrib]

theorem mean_scale (P : Signed) (c : ℝ) (f : Word → ℝ) :
    mean (fun y => c * f y) P = c * mean f P := by
  simp only [mean_apply, mul_sum, mul_left_comm c]

theorem isLaw_of_nonneg {P : Signed} (ht : total P = 1) (h : ∀ x, 0 ≤ atom P x) :
    IsLaw P := by
  refine ⟨ht, le_of_eq (Eq.trans ?_ ht)⟩
  rw [total_eq]
  exact sum_congr rfl fun w _ => abs_of_nonneg (h w.toList)

@[simp] theorem isLaw_one : IsLaw 1 := ⟨map_one _, variation_one.le⟩

theorem IsLaw.pow {P : Signed} (h : IsLaw P) (n : ℕ) : IsLaw (P ^ n) :=
  ⟨by rw [map_pow, h.1, one_pow], variation_pow_le h.2 n⟩

theorem isLaw_emit (q : DeletionRate) (x : Word) : IsLaw (emit q x) := isLaw_encode ..

theorem mean_cons (q : DeletionRate) (c : Bool) (x : Word) (f : Word → ℝ) :
    mean f (emit q (c :: x)) = q.d * mean f (emit q x) +
      q.s * mean (fun y => f (c :: y)) (emit q x) := by
  induction x using List.ofFnRec with
  | h n x =>
    rw [← List.ofFn_cons, emit_fn, emit_fn, row, deletionChannel_cons, mean_encode,
      row, mean_encode, mean_encode]
    simp only [Law.blend, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [Law.map_expectation _ _ (fun y : Output (n+1) => f y.val),
      Law.map_expectation _ _ (fun y : Output (n+1) => f y.val)]
    rfl

theorem empty_emit (q : DeletionRate) (u : Word) : atom (emit q u) [] = q.d^u.length := by
  induction u with
  | nil => simp [atom_eq, emit_nil]
  | cons a u ih =>
    rw [atom_eq, mean_cons, ← atom_eq, ih]
    simp only [List.cons_ne_nil, ite_false, mean_const (isLaw_emit ..), mul_zero, add_zero,
      List.length_cons, pow_succ']

theorem separate_empty {B : Signed} (hb : IsLaw B) {c : ℝ} (hc' : c < 1)
    (he : atom B [] = c) :
    ∃ A : Signed, IsLaw A ∧ atom A [] = 0 ∧ B = (1-c) • A + c • (1:Signed) := by
  let A := (1-c)⁻¹ • (B - c • (1:Signed))
  have ht : 0 < 1-c := sub_pos.mpr hc'
  have hm (x : Word) : atom A x = (1-c)⁻¹ * (atom B x - c * (if [] = x then 1 else 0)) := by
    unfold A
    rw [atom_eq, map_smul, map_sub, map_smul, mean_one, ← atom_eq, smul_eq_mul, smul_eq_mul]
  refine ⟨A, isLaw_of_nonneg ?_ ?_, by simp [hm, he], ?_⟩
  · simp only [A, map_smul, map_sub, hb.1, map_one, smul_eq_mul, mul_one, inv_mul_cancel₀ ht.ne']
  · intro x
    rw [hm]
    split
    · rename_i hx; subst x; simp [he]
    · rw [mul_zero, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (atom_nonneg hb _)
  · unfold A; rw [smul_inv_smul₀ ht.ne', sub_add_cancel]

theorem emit_copies (q : DeletionRate) (u : Word) (n : ℕ) :
    emit q (copies u n) = emit q u ^ n := by
  induction n with
  | zero => rw [copies, emit_nil, pow_zero]
  | succ n ih => rw [copies, emit_append, ih, pow_succ]

/-- The bound applies after erasing the count and all period delimiters. -/
theorem period_smooth (q : DeletionRate) {u : Word} (hu : u ≠ []) (n : ℕ) :
    ((n:ℝ)+1) * q.d ^ u.length *
      variation (emit q (copies u (n+1)) - emit q (copies u n)) ^ 2 ≤ 1 - q.d ^ u.length := by
  have h := pow_lt_one₀ q.pos.le q.lt_one (mt List.length_eq_zero_iff.mp hu)
  have h' := pow_pos q.pos u.length
  obtain ⟨A, ha, _, he⟩ := separate_empty (isLaw_emit q u) h (empty_emit ..)
  have hs := bin_smooth A ha.2 (sub_pos.mpr h) (sub_lt_self 1 h') n (emit q u)
    (by rwa [sub_sub_cancel])
  rw [sub_sub_cancel] at hs
  rw [emit_copies, emit_copies]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  convert hs using 1 <;> ring

theorem mean_mono_on {P : Signed} (h : IsLaw P) {f g : Word → ℝ}
    (he : ∀ x, 0 < atom P x → f x ≤ g x) : mean f P ≤ mean g P := by
  apply sum_le_sum
  intro w hw
  exact mul_le_mul_of_nonneg_left
    (he w.toList ((h.nonneg w).lt_of_ne (Finsupp.mem_support_iff.mp hw).symm)) (h.nonneg w)

theorem atom_emit_fn (q : DeletionRate) {n : ℕ} (x : BitWord n) (y : Output n) :
    atom (row q x) y.val = (deletionChannel n q.d q.pos.le q.lt_one.le x).mass y := by
  simp [atom_eq, row, mean_encode, ← Subtype.ext_iff, mul_ite]

theorem length_emit (q : DeletionRate) {x y : Word} (h : 0 < atom (emit q x) y) :
    y.length ≤ x.length := by
  by_contra hn
  have he (z : Output x.length) : z.val ≠ y := fun e => hn (e ▸ z.property)
  simp [atom_eq, emit, row, mean_encode, he] at h

theorem length_copies (x : Word) (j : ℕ) : (copies x j).length = x.length * j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [copies, List.length_append, ih, Nat.mul_succ]

theorem copies_add (x : Word) (i j : ℕ) : copies x (i+j) = copies x i ++ copies x j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [Nat.add_succ, copies, copies, ih, List.append_assoc]

theorem copies_mul (x : Word) (i j : ℕ) : copies x (i*j) = copies (copies x i) j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [Nat.mul_succ, copies_add, ih, copies]

def prefixHit (x y : Word) : ℝ := if x <+: y then 1 else 0

theorem prefix_eq (q : DeletionRate) (x w : Word) :
    mean (prefixHit x) (emit q w) = q.tracePrefix x w := by
  induction w generalizing x with
  | nil => cases x <;> simp [emit_nil, prefixHit]
  | cons b w ih =>
    cases x with
    | nil => unfold prefixHit; simp [mean_const (isLaw_emit ..)]
    | cons a x =>
      rw [mean_cons, q.tracePrefix_cons, ih]
      by_cases h : a = b
      · simp [h, prefixHit,
          show mean (fun y => if x <+: y then 1 else 0) (emit q w) = _ from ih x]
      · simp [prefixHit, h, List.cons_prefix_cons, mean_const (isLaw_emit ..)]

section Renewal

open scoped Fin.CommRing
open Periodic
variable {p : ℕ} [NeZero p] (u : Fin p → Bool) (q : DeletionRate)

def remaining (F : Word → ℝ) : Word → Word → ℝ
  | [], _ => 1
  | a :: x, [] => F (a :: x)
  | a :: x, b :: y => if a = b then remaining F x y else 0

private theorem remain_read (i : Fin p) (m : ℕ) (x : Word) :
    mean (remaining (phase u q (i + (m : Fin p))) x) (emit q (read u i m)) =
      phase u q i x := by
  induction m generalizing i x with
  | zero =>
    cases x <;> simp [Periodic.read, emit_nil, remaining]
  | succ m ih =>
    rw [read_cons, Nat.cast_succ, add_comm (m : Fin p) 1, ← add_assoc]
    cases x with
    | nil => simp [remaining, mean_const (isLaw_emit ..)]
    | cons a x =>
      rw [mean_cons, phase_cons u q i, ih]
      split
      · rename_i h
        simp only [remaining, h, ite_true]
        rw [ih]
      · rename_i h
        simp only [remaining, h, ite_false, mean_const (isLaw_emit ..), mul_zero]

def strictHit (x y : Word) : ℝ := if x <+: y ∧ y ≠ x then 1 else 0

private theorem strict_le (i : Fin p) (x y : Word) :
    strictHit x y ≤ remaining (phase u q i) x y := by
  induction x generalizing y with
  | nil => unfold strictHit; rw [remaining]; split <;> norm_num
  | cons a x ih =>
    cases y with
    | nil => simpa [strictHit, remaining] using phase_nonneg u q i (a :: x)
    | cons b y =>
      by_cases h : a = b
      · simpa [strictHit, remaining, h] using ih y
      · simp [strictHit, remaining, List.cons_prefix_cons, h]

private theorem strict_step (x y t : Word) (ht : t ≠ []) :
    strictHit x y + (if y = x then 1 else 0) ≤ strictHit x (y ++ t) := by
  by_cases he : y = x
  · subst y
    simp [strictHit, List.prefix_append, ht]
  rw [ite_eq_right he, add_zero, strictHit, strictHit]
  split
  · rename_i hy
    have hl := hy.1.length_le
    have ht' : 0 < t.length := List.length_pos_iff.mpr ht
    have hz : y ++ t ≠ x := fun e => by
      have := congrArg List.length e
      simp only [List.length_append] at this
      omega
    rw [ite_eq_left (And.intro (hy.1.trans (List.prefix_append ..)) hz)]
  · split <;> norm_num

/-- A concatenation of nonempty traces can hit a given text at most once.
The event after a hit is a *strict* prefix, also for the empty target. -/
private theorem renewal (A : Signed) (ha : IsLaw A) (h0 : atom A [] = 0)
    (he : emit q (List.ofFn u) = (1-q.d^p) • A + q.d^p • (1:Signed))
    (x : Word) (n : ℕ) :
    ∑ j ∈ range (n+1), atom (A^j) x ≤ phase u q 0 x := by
  let G := remaining (phase u q 0)
  have one (w) : mean (G w) A = phase u q 0 w := by
    have h := remain_read u q 0 p w
    rw [read_zero, Fin.natCast_self, add_zero, he, map_add, map_smul, map_smul,
      mean_one, smul_eq_mul, smul_eq_mul] at h
    have hr : remaining (phase u q 0) w [] = phase u q 0 w := by
      cases w <;> simp [remaining]
    rw [hr] at h
    apply mul_left_cancel₀ (sub_pos.mpr (pow_lt_one₀ q.pos.le q.lt_one (NeZero.ne p))).ne'
    dsimp [G]
    linarith
  have many (k : ℕ) (w) : mean (G w) (A^k) = phase u q 0 w := by
    induction k generalizing w with
    | zero => cases w <;> simp [G, remaining]
    | succ k ih =>
      rw [pow_succ', mean_mul, ← one w]
      congr 2
      funext y
      induction y generalizing w with
      | nil =>
        simp only [List.nil_append, ih]
        cases w <;> simp [G, remaining]
      | cons b y hy =>
        cases w with
        | nil => simp [G, remaining, mean_const (ha.pow k)]
        | cons a w =>
          by_cases hb : a = b
          · simpa [G, remaining, hb] using hy w
          · simp [G, remaining, hb, mean_const (ha.pow k)]
  let f (j : ℕ) := mean (strictHit x) (A^j)
  have step (j : ℕ) : atom (A^j) x ≤ f (j+1) - f j := by
    unfold f
    rw [le_sub_iff_add_le, add_comm, atom_eq, ← mean_add, pow_succ, mean_mul]
    apply mean_mono (ha.pow j)
    intro y
    rw [← mean_const ha (strictHit x y + _)]
    refine mean_mono_on ha fun t ht => strict_step x y t ?_
    rintro rfl
    exact ht.ne' h0
  refine (sum_le_sum (fun j _ => step j)).trans ?_
  rw [sum_range_sub, show f 0 = 0 by cases x <;> simp [f, strictHit], sub_zero]
  exact (mean_mono (ha.pow (n+1)) (strict_le u q 0 x)).trans_eq (many _ x)

def bg : StationaryLaw := q.survivor (orbit u)

def U (n : ℕ) := emit q (copies (List.ofFn u) n)

omit [NeZero p] in
theorem isLaw_U (n : ℕ) : IsLaw (U u q n) := isLaw_emit ..

omit [NeZero p] in
theorem U_add (m n : ℕ) : U u q (m+n) = U u q m * U u q n := by
  rw [U, copies_add, emit_append]; rfl

theorem U_peak (n : ℕ) (x : Word) :
    2 * q.d^p * atom (U u q n) x ≤ shiftNorm (1-q.d^p) n * bg u q x := by
  have hp := pow_lt_one₀ q.pos.le q.lt_one (NeZero.ne p)
  obtain ⟨A, ha, h0, he⟩ := separate_empty (isLaw_emit q (List.ofFn u)) hp
    (by rw [empty_emit, List.length_ofFn])
  have hr := renewal u q A ha h0 he x n
  have hs : 0 ≤ shiftNorm (1-q.d^p) n := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 2 * atom (U u q n) x ≤ shiftNorm (1-q.d^p) n * phase u q 0 x := by
    have he' : emit q (List.ofFn u) = (1-q.d^p) • A + (1-(1-q.d^p)) • (1:Signed) := by
      rwa [sub_sub_cancel]
    rw [U, emit_copies, he', bin_expand, atom_eq, map_sum, mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hs)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [map_smul, smul_eq_mul, ← atom_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bin_peak _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj)))
      (atom_nonneg (ha.pow _) _)
  rw [mul_comm 2, mul_assoc]
  have h := mul_le_mul_of_nonneg_left hb (pow_nonneg q.pos.le p)
  rw [mul_left_comm (q.d^p) (shiftNorm ..)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (phase_upper u q 0 x) hs)

theorem read_copies (n : ℕ) : Periodic.read u 0 (p*n) = copies (List.ofFn u) n := by
  have e (m k : ℕ) (i : Fin p) : Periodic.read u i (m+k) =
      Periodic.read u i m ++ Periodic.read u (i+(m:Fin p)) k := by
    induction k with
    | zero => simp [Periodic.read]
    | succ k ih =>
      rw [Nat.add_succ, read_snoc, ih, read_snoc u _ k, List.append_assoc, Nat.cast_add,
        add_assoc]
  induction n with
  | zero => simp [copies, Periodic.read]
  | succ n ih =>
    rw [Nat.mul_succ, e, ih, Nat.cast_mul, Fin.natCast_self, zero_mul, add_zero, read_zero, copies]

theorem prefix_U (n : ℕ) (x : Word) :
    q.d^p * mean (prefixHit x) (U u q n) ≤ bg u q x := by
  rw [U, prefix_eq, ← read_copies]
  exact finite_prefix u q 0 _ x

theorem prob_le_one (μ : StationaryLaw) (x : Word) : μ x ≤ 1 := by
  simpa [μ.empty] using μ.append_le_left [] x

private theorem phase_tail (i : Fin p) (m : ℕ) (x : Word) :
    q.d^p * (phase u q i x - q.tracePrefix x (Periodic.read u i m)) ≤
      2^x.length * (q.d + q.s/2)^m := by
  have hd := q.pos
  have hs := q.s_pos
  induction m generalizing x i with
  | zero =>
    rw [pow_zero, mul_one, mul_sub]
    exact ((sub_le_self _ (mul_nonneg (pow_nonneg hd.le _) (Switch.trace_nonneg ..))).trans
      ((phase_upper u q i x).trans (prob_le_one ..))).trans (one_le_pow₀ (by norm_num))
  | succ m ih =>
    cases x with
    | nil => simp only [phase_nil, DeletionRate.tracePrefix_nil, sub_self, mul_zero]; positivity
    | cons a x =>
      rw [read_cons, phase_cons u q i, q.tracePrefix_cons, pow_succ _ m]
      have h := mul_le_mul_of_nonneg_left (ih (i+1) (a :: x)) hd.le
      simp only [List.length_cons, pow_succ] at h ⊢
      split
      · linarith only [h, mul_le_mul_of_nonneg_left (ih (i+1) x) hs.le]
      · linarith only [h, show 0 ≤ 2^x.length * (q.d + q.s/2)^m * q.s by positivity]

private theorem finish (w x : Word) :
    q.d^w.length * q.tracePrefix x w ≤ atom (emit q w) x := by
  induction w generalizing x with
  | nil => cases x <;> simp [atom_eq, emit_nil]
  | cons b w ih =>
    cases x with
    | nil => rw [q.tracePrefix_nil, mul_one, empty_emit]
    | cons a x =>
      rw [List.length_cons, pow_succ', q.tracePrefix_cons, atom_eq, mean_cons, ← atom_eq]
      have h (v) : q.d^(w.length+1) * q.tracePrefix v w ≤ atom (emit q w) v :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q.pos.le q.lt_one.le
          (Nat.le_succ _)) (Switch.trace_nonneg ..)).trans (ih v)
      have h₁ := mul_le_mul_of_nonneg_left (h (a :: x)) q.pos.le
      by_cases he : a = b
      · subst b
        have h₂ := mul_le_mul_of_nonneg_left (h x) q.s_pos.le
        simp only [ite_true, List.cons.injEq, true_and, ← atom_eq]
        rw [pow_succ'] at h₁ h₂
        linarith
      · simp only [he, Ne.symm he, ite_false, List.cons.injEq, false_and,
          mean_const (isLaw_emit ..), mul_zero, add_zero]
        rw [pow_succ'] at h₁
        linarith

private theorem crossing (x y w : Word) :
    q.d^w.length * (mean (fun t => prefixHit x (y ++ t)) (emit q w) - prefixHit x y) ≤
      mean (fun t => if y ++ t = x then 1 else 0) (emit q w) := by
  induction y generalizing x with
  | nil =>
    simp only [List.nil_append, prefix_eq, ← atom_eq, mul_sub]
    exact (sub_le_self _ (mul_nonneg (pow_nonneg q.pos.le _) (by
      unfold prefixHit; split <;> norm_num))).trans (finish q w x)
  | cons b y ih =>
    cases x with
    | nil => simp [prefixHit, mean_const (isLaw_emit ..)]
    | cons a x =>
      by_cases h : a = b
      · simpa [prefixHit, h] using ih x
      · simp [prefixHit, List.cons_prefix_cons, h, Ne.symm h, mean_const (isLaw_emit ..)]

omit [NeZero p] in
theorem period_cover (x : Word) (J : ℕ) :
    q.d^p * mean (prefixHit x) (U u q J) ≤ ∑ j ∈ range (J+1), atom (U u q j) x := by
  induction J with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add]
    simp only [U, copies, prefix_eq]
    cases x
    · rw [empty_emit, q.tracePrefix_nil, mul_one, List.length_nil, pow_zero]
      exact pow_le_one₀ q.pos.le q.lt_one.le
    · simp [atom_eq, emit_nil]
  | succ J ih =>
    have h := mean_mono (isLaw_U u q J) (fun y => crossing q x y (List.ofFn u))
    rw [List.length_ofFn, mean_scale, mean_sub, ← mean_mul,
      ← mean_mul _ _ (fun y => if y = x then 1 else 0), ← atom_eq] at h
    have e : U u q J * emit q (List.ofFn u) = U u q (J+1) := by
      rw [U, U, copies, emit_append]
    rw [e] at h
    rw [sum_range_succ]
    linarith

/-- An output prefix of length `k` is an exact trace at a period boundary
in the first `O(k+1)` periods with uniformly comparable mass. -/
theorem renewal_lower (hu : Function.Surjective u) :
    ∃ L : ℕ, 0 < L ∧ ∀ (x : Word) (J : ℕ), L*(x.length+1) ≤ J →
      (q.d^p)^2 / 2 * bg u q x ≤ ∑ j ∈ range (J+1), atom (U u q j) x := by
  let r := q.d + q.s/2
  have hd := q.pos
  have hs := q.s_pos
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by unfold r DeletionRate.s; linarith [q.lt_one]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  obtain ⟨L, hL, h₁, h₂⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (gt_mem_nhds (by positivity : 0 < q.d^p*q.s/2))).and
      (ht.eventually (gt_mem_nhds (by positivity : 0 < (q.d^p)^2/2))))).exists
  refine ⟨L, hL, fun x J hj => ?_⟩
  have he : 2^x.length * r^(p*J) ≤ (q.d^p)^2/2 * bg u q x := by
    have hle : L*(x.length+1) ≤ p*J :=
      hj.trans (Nat.le_mul_of_pos_left J (NeZero.pos p))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hle)
      (by positivity : (0:ℝ) ≤ 2^x.length)).trans ?_
    rw [Nat.mul_add, Nat.mul_one, pow_add, pow_mul, ← mul_assoc, ← mul_pow, mul_comm]
    exact mul_le_mul h₂.le ((pow_le_pow_left₀ (by positivity)
      (show 2*r^L ≤ q.d^p*q.s by linarith) _).trans (survivor_floor u q hu x))
      (by positivity) (by positivity)
  have h := (phase_tail u q 0 (p*J) x).trans he
  rw [read_copies, ← prefix_eq] at h
  have hh : q.d^p * bg u q x ≤ phase u q 0 x := phase_lower ..
  apply le_trans _ (period_cover u q x J)
  unfold U
  linarith only [h, mul_le_mul_of_nonneg_left hh (pow_nonneg hd.le p)]

end Renewal

def rangeOf (P : Signed) := P.coeff.support.image FreeMonoid.toList

theorem atom_range {P : Signed} {x : Word} : x ∈ rangeOf P ↔ atom P x ≠ 0 := by
  simp only [rangeOf, mem_image, FreeMonoid.toList.eq_symm_apply.symm, exists_eq_right,
    Finsupp.mem_support_iff, atom]
  rfl

theorem mean_range (P : Signed) (f : Word → ℝ) :
    mean f P = ∑ x ∈ rangeOf P, atom P x * f x := by
  rw [rangeOf, sum_image (FreeMonoid.toList.injective.injOn)]
  rfl

theorem partial_mean {P : Signed} (hp : IsLaw P) (s : Finset Word)
    {f : Word → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s, atom P x * f x ≤ mean f P := by
  rw [mean_range]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := s))
    (fun i _ _ => mul_nonneg (atom_nonneg hp _) (hf i)))
  exact (sum_subset inter_subset_left (fun i hi hn => by
    rw [not_ne_iff.mp (mt atom_range.mpr (fun h => hn (mem_inter.mpr ⟨hi,h⟩))), zero_mul])).ge

theorem mean_le {P : Signed} (hp : IsLaw P) {f : Word → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) : mean f P ≤ c :=
  (mean_mono hp h).trans_eq (mean_const hp c)

theorem mean_nn {P : Signed} (hp : IsLaw P) {f : Word → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f P :=
  (mean_const hp 0).symm.trans_le (mean_mono hp h)

theorem mean_bound {P : Signed} (hp : IsLaw P) {f : Word → ℝ} (h : ∀ x, |f x| ≤ 1) :
    |mean f P| ≤ 1 := (mean_abs _ h).trans hp.2

def Covered (P : Signed) (Q : StationaryLaw) (T e : ℝ) : Prop :=
  ∀ f : Word → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    mean f P ≤ e + T * ∑ x ∈ rangeOf P, Q x * f x

def Hidden (P B : Signed) (T e : ℝ) : Prop :=
  ∀ f : Word → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → mean f P ≤ e + T * mean f B

section Hide

variable {p : ℕ} [NeZero p] (u : Fin p → Bool) (q : DeletionRate)

theorem smooth_test (H J : ℕ) (hJ : J ≤ H) (a : ℝ) (ha : 0 ≤ a)
    (hs : 1 ≤ (H-J+1:ℝ) * q.d^p * a^2) {f : Word → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (j : ℕ) (hj : j ≤ J) :
    mean f (U u q H) ≤ mean f (U u q (H-j)) + J*a := by
  have step (n : ℕ) (hn : H-J ≤ n) :
      mean f (U u q (n+1)) - mean f (U u q n) ≤ a := by
    have h := period_smooth q (u := List.ofFn u) (by
      intro e; have := congrArg List.length e; simp [NeZero.ne p] at this) n
    rw [List.length_ofFn] at h
    rw [← map_sub]
    refine (le_abs_self _).trans ((mean_abs _ hf).trans ?_)
    have h₁ : 0 < ((n:ℝ)+1)*q.d^p := mul_pos (by positivity) (pow_pos q.pos _)
    apply le_of_sq_le_sq _ ha
    apply le_of_mul_le_mul_left _ h₁
    have hd := pow_nonneg q.pos.le p
    refine h.trans ((sub_le_self _ hd).trans (hs.trans ?_))
    have hl : (H:ℝ)-J ≤ n := sub_le_iff_le_add.mpr (by exact_mod_cast Nat.sub_le_iff_le_add.mp hn)
    gcongr
  have aux (i : ℕ) (hi : i ≤ J) :
      mean f (U u q H) ≤ mean f (U u q (H-i)) + i*a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := step (H-(i+1)) (by omega)
      rw [show H-(i+1)+1 = H-i by omega] at e
      push_cast
      linarith only [e, ih (by omega)]
  exact (aux j hj).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ha))

theorem hide_block {H J : ℕ} (hJ : J ≤ H) {a T e c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hs : 1 ≤ (H-J+1:ℝ) * q.d^p * a^2) (ht : 0 ≤ T)
    {P : Signed} (hp : IsLaw P) (hg : Covered P (bg u q) T e)
    (hl : ∀ x ∈ rangeOf P, c * bg u q x ≤ ∑ j ∈ range (J+1), atom (U u q j) x) :
    Hidden (P * U u q H) (U u q H) (T * ((J:ℝ)+1) / c) (e + J*a) := by
  intro f h0 h1
  let F (x : Word) (i : ℕ) := mean (fun y => f (x ++ y)) (U u q i)
  let g (x : Word) := max 0 (F x H - J*a)
  have g0 (x) : 0 ≤ g x := le_max_left ..
  have g1 (x) : g x ≤ 1 := max_le zero_le_one
    ((sub_le_self _ (by positivity)).trans (mean_le (isLaw_U ..) fun _ => h1 _))
  have hb (j : ℕ) (hj : j ∈ range (J+1)) :
      ∑ x ∈ rangeOf P, atom (U u q j) x * g x ≤ mean f (U u q H) := by
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (partial_mean (isLaw_U ..) _ g0).trans ?_
    conv_rhs => rw [← Nat.add_sub_of_le (h.trans hJ), U_add, mean_mul]
    apply mean_mono (isLaw_U ..)
    intro x
    refine max_le (mean_nn (isLaw_U ..) fun _ => h0 _) (sub_le_iff_le_add.mpr ?_)
    exact smooth_test u q H J hJ a ha hs
      (fun y => (abs_of_nonneg (h0 (x ++ y))).trans_le (h1 _)) _ h
  have he : c * ∑ x ∈ rangeOf P, bg u q x * g x ≤ (J+1:ℝ) * mean f (U u q H) := by
    rw [mul_sum]
    have hh := sum_le_sum hb
    rw [sum_comm, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hh
    refine le_trans (sum_le_sum fun x hx => ?_) hh
    rw [← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hl x hx) (g0 x)
  rw [mean_mul]
  have hP : mean (fun x => F x H) P ≤ mean g P + J*a := by
    rw [← mean_const hp ((J:ℝ)*a), ← mean_add]
    exact mean_mono hp fun x => sub_le_iff_le_add.mp (le_max_right ..)
  refine hP.trans ((add_le_add (hg g g0 g1) le_rfl).trans ?_)
  have hh := mul_le_mul_of_nonneg_left he ht
  field_simp
  linarith

end Hide

section Positions

variable {B P : Signed} {a e T : ℝ}

private theorem centered_le (hb : IsLaw B) (hp : IsLaw P) (h : Hidden P B T e)
    (ha : 0 < a) (ht : 0 ≤ T) (g : Word → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    mean g P - mean g B ≤ 2*e + a +
      T/a * (mean (fun y => g y ^ 2) B - (mean g B)^2) := by
  let b := mean g B
  let r (x : Word) := max 0 ((g x - b - a)/2)
  have hr (x) : 0 ≤ r x := le_max_left ..
  have hu (x) : r x ≤ 1 :=
    max_le zero_le_one (by linarith only [ha, (abs_le.mp (hg x)).2,
      (abs_le.mp (show |b| ≤ 1 from mean_bound hb hg)).1])
  have hi : 2*a * mean r B ≤ mean (fun y => g y ^ 2) B - b^2 := by
    have ht' (x) : 2*a * r x ≤ g x ^ 2 - (2*b)*g x + b^2 := by
      dsimp [r]
      rcases le_total 0 ((g x - b - a)/2) with h₁|h₁
      · rw [max_eq_right h₁]
        nlinarith only [sq_nonneg (g x-b-a), sq_nonneg (g x-b), sq_nonneg a]
      · rw [max_eq_left h₁]
        nlinarith only [sq_nonneg (g x-b)]
    have he := mean_mono hb ht'
    rw [mean_scale, mean_add, mean_sub, mean_scale, mean_const hb] at he
    dsimp [b] at he ⊢
    linarith
  have hl := mean_mono hp (fun x => show g x - b - a ≤ 2*r x by
    linarith only [show (g x-b-a)/2 ≤ r x from le_max_right ..])
  rw [mean_sub, mean_sub, mean_const hp, mean_const hp, mean_scale] at hl
  have he : 2*(T*mean r B) ≤ T/a * (mean (fun y => g y ^ 2) B - b^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hi ht]
  change mean g P - b ≤ _ + T/a * (_ - b^2)
  linarith only [hl, he, h r hr hu]

def hole (B P : Signed) (N i : ℕ) : Signed := B^i * P * B^(N-(i+1))

def exposure (B : Signed) (N : ℕ) (f : Word → ℝ) (i : ℕ) :=
  mean (fun x => (mean (fun y => f (x ++ y)) (B^(N-i)))^2) (B^i)

private theorem step_eq (B P : Signed) (N i : ℕ) (f : Word → ℝ) :
    mean f (hole B P N i) =
      mean (fun x => mean (fun y => mean (fun t => f (x ++ y ++ t)) (B^(N-(i+1)))) P)
        (B^i) := by rw [hole, mean_mul, mean_mul]

private theorem expose (hb : IsLaw B) {N i : ℕ} (hi : i < N) (f : Word → ℝ) :
    exposure B N f i ≤ exposure B N f (i+1) := by
  let g (x y : Word) := mean (fun t => f (x ++ y ++ t)) (B^(N-(i+1)))
  rw [exposure, exposure, pow_succ, mean_mul]
  apply mean_mono (hb.pow i)
  intro x
  rw [show N-i = N-(i+1)+1 by omega, pow_succ' B, mean_mul]
  simp only [← List.append_assoc]
  let b := mean (g x) B
  have h := mean_nn hb (f := fun y => (g x y)^2 - (2*b)*g x y + b^2)
    (fun y => by nlinarith only [sq_nonneg (g x y - b)])
  rw [mean_add, mean_sub, mean_scale, mean_const hb] at h
  change (mean (g x) B)^2 ≤ mean (fun y => g x y ^ 2) B
  dsimp [b] at h
  linarith

private theorem hole_bound (hb : IsLaw B) (hp : IsLaw P) (h : Hidden P B T e)
    (ha : 0 < a) (ht : 0 ≤ T) {N i : ℕ} (hi : i < N)
    (f : Word → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    mean f (hole B P N i) - mean f (B^N) ≤ 2*e + a +
      T/a * (exposure B N f (i+1) - exposure B N f i) := by
  let g (x y : Word) := mean (fun t => f (x ++ y ++ t)) (B^(N-(i+1)))
  have hi' (x : Word) := centered_le hb hp h ha ht (g x)
    (fun y => mean_bound (hb.pow _) (fun t => hf _))
  have he := mean_mono (hb.pow i) hi'
  rw [mean_sub, mean_add, mean_const (hb.pow i), mean_scale, mean_sub] at he
  have eB : B^N = hole B B N i := by
    rw [hole, ← pow_succ, ← pow_add, Nat.add_sub_of_le hi]
  rw [step_eq, eB, step_eq, exposure, exposure, pow_succ, mean_mul,
    show N-i = N-(i+1)+1 by omega, pow_succ' B]
  simp only [mean_mul, ← List.append_assoc]
  exact he

def placements (B P : Signed) (N : ℕ) (S : Finset ℕ) :=
  (S.card:ℝ)⁻¹ • ∑ i ∈ S, hole B P N i

/-- Expose the independent blocks in order. A bounded output test has
at most one unit of total squared martingale increments even when only
an arbitrary subset of positions is used. -/
theorem hide_positions (hb : IsLaw B) (hp : IsLaw P) (h : Hidden P B T e)
    (ha : 0 < a) (ht : 0 ≤ T) {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N)
    (hs : S.Nonempty) :
    variation (placements B P N S - B^N) ≤ 2*e + a + T/a/S.card := by
  apply variation_dual
  intro f hf
  let E := exposure B N f
  have he : ∑ i ∈ S, (E (i+1) - E i) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hS
      (fun i hi _ => sub_nonneg.mpr (expose hb (mem_range.mp hi) f))).trans ?_
    rw [sum_range_sub]
    have hl : 0 ≤ E 0 := mean_nn (hb.pow 0) (fun _ => sq_nonneg _)
    refine (sub_le_self _ hl).trans (mean_le (hb.pow N) fun x => ?_)
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (mean_bound (hb.pow (N-N)) (fun y => hf (x ++ y))) 2
  have hm := sum_le_sum fun i hi => hole_bound hb hp h ha ht (mem_range.mp (hS hi)) f hf
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_add_distrib,
    sum_const, nsmul_eq_mul, ← mul_sum] at hm
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [map_sub, placements, map_smul, smul_eq_mul, map_sum]
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sub, mul_inv_cancel_left₀ hc.ne', mul_add, mul_div_cancel₀ _ hc.ne']
  refine hm.trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right (div_nonneg ht ha.le) he

end Positions

open Trace Real

theorem mean_emit (q : DeletionRate) (x : Word) (f : Word → ℝ) :
    mean f (emit q x) = E q x f := mean_encode ..

theorem atom_W (q : DeletionRate) (x : Word) (y : Output x.length) :
    atom (emit q x) y.val = (W q x).mass y := atom_emit_fn q x.get y

theorem mean_W (q : DeletionRate) (x : Word) :
    H q x = mean (fun y => -log (atom (emit q x) y)) (emit q x) := by
  rw [H, entropy_eq_neg, mean_emit, E]
  simp only [atom_W]

def clock (x : Word) := log (x.length+1:ℝ)/2

def width (x : Word) := √(x.length+1:ℝ)

theorem width_ge (x : Word) : 1 ≤ width x := Real.one_le_sqrt.mpr (by simp)

theorem width_pos (x : Word) : 0 < width x := zero_lt_one.trans_le (width_ge x)

theorem clock_eq (x : Word) : clock x = log (width x) := (log_sqrt (by positivity)).symm

theorem clock_nn (x : Word) : 0 ≤ clock x := (clock_eq _).symm ▸ log_nonneg (width_ge x)

theorem clock_append (x y : Word) :
    clock (x ++ y) ≤ max (clock x) (clock y) + log 2 := by
  have h := log_le_log (by positivity : 0 < ((x ++ y).length:ℝ)+1)
    (show ((x ++ y).length:ℝ)+1 ≤ 2 * (max (x.length+1:ℝ) (y.length+1:ℝ)) by
      rw [List.length_append, Nat.cast_add]
      linarith [le_max_left (x.length+1:ℝ) (y.length+1:ℝ),
        le_max_right (x.length+1:ℝ) (y.length+1:ℝ)])
  rcases le_total (x.length+1:ℝ) (y.length+1:ℝ) with h' | h'
  · rw [max_eq_right h', log_mul (by norm_num) (by positivity)] at h
    exact le_trans (b := clock y + log 2) (by unfold clock; linarith [log_two])
      (add_le_add (le_max_right ..) le_rfl)
  · rw [max_eq_left h', log_mul (by norm_num) (by positivity)] at h
    exact le_trans (b := clock x + log 2) (by unfold clock; linarith [log_two])
      (add_le_add (le_max_left ..) le_rfl)

theorem length_mgf (q : DeletionRate) (x : Word) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1) :
    E q x (fun y => exp (t*|(y.length:ℝ)-q.s*x.length|)) ≤
      2 * exp (x.length * t^2) := by
  let f (y : Word) := (y.length:ℝ) - q.s*x.length
  have hl : Alignment.Lip 1 f := by
    intro l r b
    simp only [f, sub_sub_sub_cancel_right, List.length_append, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, add_sub_cancel_left, abs_one, le_refl]
  have he : E q x f = 0 := by
    simp only [f, sub_eq_add_neg, E_add, E_const, E_length, add_neg_cancel]
  have h₁ := Alignment.mgf q hl ht (by simpa using h) x
  have h₂ := Alignment.mgf q hl.neg ht (by simpa using h) x
  rw [E_neg] at h₂
  have h₃ := add_le_add h₁ h₂
  rw [he, neg_zero, mul_zero, add_zero, mul_one, ← E_add, ← two_mul] at h₃
  refine le_trans (E_mono q x fun y => ?_) h₃
  change exp (t*|f y|) ≤ _
  rcases le_total 0 (f y) with hy | hy
  · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hy]; exact le_add_of_nonneg_left (exp_pos _).le

private def clockCost (q : DeletionRate) (x : Word) (k : ℕ) :=
  (width x)⁻¹ * Alignment.distN k ⌊q.s*x.length⌋₊

private theorem clock_mgf (q : DeletionRate) (x : Word) :
    E q x (fun y => clockCost q x y.length) ≤ 2*exp 1 := by
  have hw := width_ge x
  have hw' := width_pos x
  let t := (width x)⁻¹
  have ht : 0 < t := inv_pos.mpr hw'
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ hw
  refine le_trans ?_ ((length_mgf q x t ht.le ht').trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (by norm_num)))
  · apply E_mono
    intro y
    let m := q.s*x.length
    have hm : 0 ≤ m := mul_nonneg q.s_pos.le (Nat.cast_nonneg _)
    have hl : (Alignment.distN y.length ⌊m⌋₊ : ℝ) ≤ |(y.length:ℝ)-m| + 1 := by
      unfold Alignment.distN
      rcases le_total y.length ⌊m⌋₊ with h|h
      · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
        linarith only [Nat.floor_le hm, neg_le_abs ((y.length:ℝ)-m)]
      · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
        linarith only [Nat.lt_floor_add_one m, le_abs_self ((y.length:ℝ)-m)]
    change t * _ ≤ exp (t*|(y.length:ℝ)-m|)
    linarith only [mul_le_mul_of_nonneg_left hl ht.le, ht',
      add_one_le_exp (t*|(y.length:ℝ)-m|)]
  · dsimp only [t, width]
    rw [inv_pow, sq_sqrt (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
    simp

private theorem clock_sum (q : DeletionRate) (x : Word) :
    ∑ k ∈ range (x.length+1), exp (-clockCost q x k) ≤ exp (log (4 * width x)) := by
  let j := ⌊q.s*x.length⌋₊
  let t := width x
  have ht := width_pos x
  have ht' := width_ge x
  let f (k : ℕ) := (decide (k ≤ j), Alignment.distN k j)
  let g (z : Bool × ℕ) := exp (-(t⁻¹ * z.2))
  have hi : Set.InjOn f (range (x.length+1) : Finset ℕ) := by
    intro k _ l _ h
    simp only [f, Prod.mk.injEq, decide_eq_decide, Alignment.distN] at h
    omega
  have hsub : (range (x.length+1)).image f ⊆ univ ×ˢ range (x.length+j+1) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    simp only [f, mem_product, mem_univ, true_and, mem_range, Alignment.distN] at *
    omega
  change ∑ k ∈ range (x.length+1), g (f k) ≤ _
  rw [← sum_image hi]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [exp_log (by positivity)]
  simp only [sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, ← neg_mul]
  have hb : (1 - exp (-t⁻¹))⁻¹ ≤ t+1 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr
      (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr ht)))), exp_neg]
    have he : (t+1)*(exp t⁻¹)⁻¹ ≤ t := by
      rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp t⁻¹) ht.le
      rw [mul_add, mul_inv_cancel₀ ht.ne'] at h
      linarith
    linarith
  have h := Alignment.Budget.series (inv_pos.mpr ht) (x.length+j+1)
  dsimp only [t] at *
  linarith

def toll := log 4 + 2*exp 1

theorem toll_pos : 0 < toll := add_pos (log_pos (by norm_num)) (by positivity)

def countLaw (q : DeletionRate) (x : Word) :=
  (W q x).map (fun y => (⟨y.val.length, Nat.lt_succ_of_le y.property⟩ : Fin (x.length+1)))

theorem count_upper (q : DeletionRate) (x : Word) :
    (countLaw q x).entropy ≤ clock x + toll := by
  have h := kraft (countLaw q x) (fun j => clockCost q x j.val)
    (by rw [Fin.sum_univ_eq_sum_range (fun j => exp (-clockCost q x j))]; exact clock_sum q x)
  rw [countLaw, Law.map_expectation, log_mul (by norm_num) (width_pos x).ne',
    ← clock_eq] at h
  unfold countLaw toll
  have hh := clock_mgf q x
  unfold E at hh
  linarith

def loss (q : DeletionRate) (x y : Word) := H q x + H q y - H q (x ++ y)

theorem split_eq (q : DeletionRate) (x y : Word) :
    loss q x y = (pair (W q x) (W q y)).entropy -
      ((pair (W q x) (W q y)).map join).entropy := by
  rw [loss, Alignment.pair_entropy,
    show x ++ y = List.ofFn (Fin.append x.get y.get) by
      rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get], H_fn, Trace.row, channel_append]
  rfl

theorem loss_nn (q : DeletionRate) (x y : Word) : 0 ≤ loss q x y := by
  rw [split_eq]
  exact sub_nonneg.mpr (Law.entropy_map_le ..)

theorem loss_clock (q : DeletionRate) (x y : Word) :
    loss q x y ≤ min (clock x) (clock y) + toll := by
  let P := pair (W q x) (W q y)
  have cut {α : Type} [Fintype α] [DecidableEq α] (f : Output x.length × Output y.length → α)
      (h : Function.Injective fun i => (join i, f i)) :
      loss q x y ≤ (P.map f).entropy := by
    have hb := entropy_split (P.map (fun i => (join i, f i)))
    rw [Law.entropy_map_injective _ _ h, Law.map_comp, Law.map_comp] at hb
    rw [split_eq, sub_le_iff_le_add, add_comm]
    exact hb
  rw [← min_add_add_right]
  apply le_min
  · have h := cut count join_count_injective
    have he : P.map count = countLaw q x := by
      ext j
      simp only [P, countLaw, Law.map, pair, Law.joint, Fintype.sum_prod_type, count]
      apply sum_congr rfl
      intro i _
      split
      · simp [← mul_sum, Law.total]
      · simp
    exact (h.trans_eq (congrArg Law.entropy he)).trans (count_upper ..)
  · let f (z : Output x.length × Output y.length) :=
      (⟨z.2.val.length, Nat.lt_succ_of_le z.2.property⟩ : Fin (y.length+1))
    have h := cut f (fun _ _ e => Alignment.side_inj false _ _ (Prod.mk.inj e).1
      (congrArg Fin.val (Prod.mk.inj e).2))
    have he : P.map f = countLaw q y := by
      change (P.map ((fun y : Output y.length => (⟨y.val.length, Nat.lt_succ_of_le y.property⟩ :
        Fin (_+1))) ∘ Prod.snd)) = _
      rw [← Law.map_comp, show P.map Prod.snd = W q y by
        unfold P; rw [pair, Law.map_joint_snd, Law.mix_const]]
      rfl
    exact (h.trans_eq (congrArg Law.entropy he)).trans (count_upper ..)

def cost (Q : StationaryLaw) (y : Word) := -log (Q y)

def gain (q : DeletionRate) (Q : StationaryLaw) (x : Word) :=
  H q x - E q x (cost Q)

theorem gain_upper (q : DeletionRate) {Q : StationaryLaw} (hq : ∀ x, 0 < Q x) (x : Word) :
    gain q Q x ≤ clock x + toll := by
  have h := kraft (W q x) (fun y => cost Q y.val + clockCost q x y.val.length)
    (show _ ≤ exp (log (4*width x)) by
      rw [sum_output _ (fun y => exp (-(cost Q y + clockCost q x y.length)))]
      refine le_trans (sum_le_sum fun k _ => ?_) (clock_sum q x)
      simp only [cost, neg_add, neg_neg, exp_add, exp_log (hq _)]
      exact le_of_eq ((sum_congr rfl (fun y hy => by rw [mem_words.mp hy])).trans
        (by rw [← sum_mul, Q.total, one_mul])))
  rw [log_mul (by norm_num) (width_pos x).ne', ← clock_eq] at h
  simp only [mul_add, sum_add_distrib] at h
  have he := clock_mgf q x
  unfold gain H E toll
  unfold E at he
  linarith

section Reference

open Periodic
variable {p : ℕ} [NeZero p] (u : Fin p → Bool) (q : DeletionRate)

theorem positive (hu : Function.Surjective u) (x : Word) : 0 < bg u q x :=
  (pow_pos (mul_pos (pow_pos q.pos _) q.s_pos) _).trans_le (survivor_floor u q hu x)

def phaseFee := -log (q.d^p)

theorem cost_add (hu : Function.Surjective u) (x y : Word) :
    |cost (bg u q) (x ++ y) - (cost (bg u q) x + cost (bg u q) y)| ≤ phaseFee (p := p) q := by
  have hd := pow_pos q.pos p
  have h := positive u q hu
  have h₁ := log_le_log (mul_pos hd (mul_pos (h x) (h y))) (quasi_bernoulli u q x y).1
  have h₂ := log_le_log (mul_pos hd (h (x++y))) (quasi_bernoulli u q x y).2
  change log (_ * (_ * _)) ≤ log (bg u q (x++y)) at h₁
  change log (_ * _) ≤ log (bg u q x * bg u q y) at h₂
  rw [log_mul hd.ne' (mul_pos (h x) (h y)).ne', log_mul (h _).ne' (h _).ne'] at h₁
  rw [log_mul hd.ne' (h _).ne', log_mul (h _).ne' (h _).ne'] at h₂
  unfold cost phaseFee
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cost_lip (hu : Function.Surjective u) :
    Alignment.Lip (4 * phaseFee (p := p) q - log (q.d^p * q.s)) (cost (bg u q)) := by
  intro l r c
  have h : cost (bg u q) [c] ≤ -log (q.d^p * q.s) := by
    have e : q.d^p*q.s ≤ bg u q [c] := by
      simpa [bg] using survivor_floor u q hu [c]
    exact neg_le_neg (log_le_log (mul_pos (pow_pos q.pos _) q.s_pos) e)
  have h' : 0 ≤ cost (bg u q) [c] := neg_nonneg.mpr
    (log_nonpos (positive u q hu _).le (prob_le_one ..))
  have hm := (abs_nonneg _).trans (cost_add u q hu l r)
  have h₁ := abs_le.mp (cost_add u q hu l r)
  have h₂ := abs_le.mp (cost_add u q hu l (c::r))
  have h₃ := abs_le.mp (cost_add u q hu [c] r)
  rw [List.singleton_append] at h₃
  rw [abs_le]
  constructor <;> linarith

theorem gain_loss (hu : Function.Surjective u) (x y : Word) :
    |gain q (bg u q) (x ++ y) + loss q x y - (gain q (bg u q) x + gain q (bg u q) y)| ≤
      phaseFee (p := p) q := by
  let f := cost (bg u q)
  have h (w) (g : Word → ℝ) {b : ℝ} (hg : ∀ t, |g t| ≤ b) : |E q w g| ≤ b :=
    (E_abs ..).trans ((E_mono q w hg).trans_eq (E_const ..))
  have h₁ (t : Word) := h y (fun v => f (t ++ v) + -(f t + f v)) (cost_add u q hu t)
  simp only [E_add, E_neg, E_const] at h₁
  have h₂ := h x _ h₁
  rw [E_add, E_neg, E_add, E_const, ← E_append] at h₂
  unfold gain loss
  dsimp only [f] at h₂
  refine (abs_neg _).symm.trans_le ?_
  convert h₂ using 2
  ring

def defect (x : Word) := clock x - gain q (bg u q) x

theorem defect_append (hu : Function.Surjective u) (x y : Word) :
    defect u q (x ++ y) ≤ defect u q x + defect u q y + (log 2 + toll + phaseFee (p := p) q) := by
  unfold defect
  linarith only [clock_append x y, loss_clock q x y, (abs_le.mp (gain_loss u q hu x y)).1,
    min_add_max (clock x) (clock y)]

theorem pure_defect (hu : Function.Surjective u) :
    ∃ K : ℝ, ∀ n, defect u q (copies (List.ofFn u) n) ≤ K := by
  let a := q.d^p
  let C := √((p+1 : ℝ) / ((1-a)*a)) / (2*a)
  have ha : 0 < a := pow_pos q.pos _
  have ha' : 0 < 1-a := sub_pos.mpr (pow_lt_one₀ q.pos.le q.lt_one (NeZero.ne p))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨log C, fun n => ?_⟩
  let w := copies (List.ofFn u) n
  have he : shiftNorm (1-a) n * width w ≤ √((p+1 : ℝ) / ((1-a)*a)) := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (mul_pos ha' ha), mul_pow, width, sq_sqrt (by positivity),
      length_copies, List.length_ofFn, Nat.cast_mul]
    have h := shiftNorm_sq ha' (sub_lt_self 1 ha) n
    rw [sub_sub_cancel] at h
    have hh : ((p:ℝ)*n+1) ≤ (p+1:ℝ)*(n+1:ℝ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p+1:ℝ)),
      mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg (shiftNorm (1-a) n))
        (mul_pos ha' ha).le)]
  have hU (y : Word) : atom (emit q w) y * width w ≤ C * bg u q y := by
    have h := mul_le_mul_of_nonneg_right (U_peak u q n y) (width_pos w).le
    change 2*a * atom (emit q w) y * _ ≤ shiftNorm (1-a) n * bg u q y * _ at h
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [h, mul_le_mul_of_nonneg_right he (positive u q hu y).le]
  have hb (y : Word) (hy : 0 < atom (emit q w) y) :
      clock w + cost (bg u q) y - log C ≤ -log (atom (emit q w) y) := by
    have hl := log_le_log (mul_pos hy (width_pos _)) (hU y)
    rw [log_mul hy.ne' (width_pos _).ne', log_mul hc.ne' (positive u q hu _).ne'] at hl
    rw [clock_eq, cost]
    linarith
  have h := mean_mono_on (isLaw_emit q w) hb
  rw [mean_sub, mean_add, mean_const (isLaw_emit ..), mean_const (isLaw_emit ..),
    ← mean_W, mean_emit] at h
  change clock w - (H q w - E q w (cost (bg u q))) ≤ _
  linarith

end Reference

section Visible

variable {p : ℕ} [NeZero p] (u : Fin p → Bool) (q : DeletionRate)

open scoped Classical

def occurs (Z : Finset Word) (x : Word) : Prop :=
  ∃ l : Word, ∃ z ∈ Z, l ++ z <+: x

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nn (P) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem flag_le (P) : flag P ≤ 1 := by unfold flag; split <;> norm_num

theorem mean_sum {ι : Type} (P : Signed) (s : Finset ι) (f : ι → Word → ℝ) :
    mean (fun y => ∑ i ∈ s, f i y) P = ∑ i ∈ s, mean (f i) P := by
  simp only [mean_apply, mul_sum]
  rw [sum_comm]

/-- A false positive anywhere in a pure tail is charged by the stationary
prefix mass. No assumption about a trace conditioned on its length. -/
theorem scan_bound (r : ℕ) (Z : Finset Word) :
    q.d^p * E q (copies (List.ofFn u) r) (fun y => flag (occurs Z y)) ≤
      ((p:ℝ)*r+1) * ∑ z ∈ Z, bg u q z := by
  let G := gaps (p*r+1)
  have h (y : Word) (hy : 0 < atom (U u q r) y) :
      flag (occurs Z y) ≤ ∑ z ∈ Z, ∑ x ∈ G, prefixHit (x ++ z) y := by
    have ht (z x : Word) : 0 ≤ prefixHit (x ++ z) y := by unfold prefixHit; split <;> norm_num
    have h' (z) := sum_nonneg (s := G) (fun x _ => ht z x)
    rw [flag]
    split
    · rename_i he
      obtain ⟨l,z,hz,hl⟩ := he
      have hlen := length_emit q hy
      rw [length_copies, List.length_ofFn] at hlen
      have hle := hl.length_le
      rw [List.length_append] at hle
      have hg : l ∈ G := mem_gaps.mpr (by omega)
      exact le_trans (b := prefixHit (l++z) y) (by simp [prefixHit,hl])
        ((single_le_sum (f := fun x => prefixHit (x++z) y) (fun x _ => ht z x) hg).trans
          (single_le_sum (fun i _ => h' i) hz))
    · exact sum_nonneg (fun i _ => h' i)
  rw [← mean_emit]
  refine (mul_le_mul_of_nonneg_left (mean_mono_on (isLaw_U ..) h) (pow_nonneg q.pos.le _)).trans ?_
  rw [mean_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro z _
  rw [mean_sum, mul_sum]
  refine (sum_le_sum (fun x _ => prefix_U u q r (x++z))).trans ?_
  simp only [G, sum_gaps, StationaryLaw.sum_prefix, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, le_refl]

def located (j : ℝ) (Z : Finset Word) (l r : Word) : Prop :=
  j ≤ l.length ∧ (∃ z ∈ Z, z <+: r) ∧
    ∀ t : Word, j ≤ t.length → ∀ z ∈ Z, ¬ t ++ z <+: l

theorem located_span {j : ℝ} {Z : Finset Word} {k : ℕ} (hk : ∀ z ∈ Z, z.length ≤ k)
    {l r x y : Word} (he : l ++ r = x ++ y)
    (h : located j Z l r) (h' : located j Z x y) : x.length ≤ l.length + k := by
  obtain ⟨z,hz,hzr⟩ := h.2.1
  by_contra! hh
  apply h'.2.2 l h.1 z hz
  have hs : l ++ z <+: x ++ y := he ▸ (List.prefix_append_right_inj l).mpr hzr
  rw [List.prefix_iff_eq_take, List.take_append_of_le_length
    (by rw [List.length_append]; have := hk z hz; omega)] at hs
  exact List.prefix_iff_eq_take.mpr hs

private theorem locate_kraft {m n : ℕ} {Z : Finset Word} {k : ℕ} (hk : ∀ z ∈ Z, z.length ≤ k)
    (j : ℝ) (s : Finset (Output m × Output n))
    (hs : ∀ x ∈ s, ∀ y ∈ s, join x = join y) :
    ∑ x ∈ s, exp (-(log ((m:ℝ)+1) *
      flag (¬ located j Z x.1.val x.2.val))) ≤ exp (log (k+2:ℝ)) := by
  let good (x : Output m × Output n) := located j Z x.1.val x.2.val
  let t := s.filter good
  let f (x : Output m × Output n) := x.1.val.length
  have hi : Set.InjOn f (s : Set (Output m × Output n)) :=
    fun x hx y hy h => Alignment.side_inj true x y (hs _ hx _ hy) h
  have hcard : t.card ≤ k+1 := by
    rcases t.eq_empty_or_nonempty with ht|ht
    · simp [ht]
    obtain ⟨x,hx,hmin⟩ := t.exists_min_image f ht
    have h₁ := mem_filter.mp hx
    have hsub : t.image f ⊆ Icc (f x) (f x+k) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have h₂ := mem_filter.mp hy
      exact mem_Icc.mpr ⟨hmin _ hy, located_span hk (congrArg Subtype.val (hs _ h₁.1 _ h₂.1))
        h₁.2 h₂.2⟩
    have he := card_le_card hsub
    rw [card_image_of_injOn (hi.mono (filter_subset good s)), Nat.card_Icc] at he
    unfold t
    omega
  have hcard' : s.card ≤ m+1 := by
    have hsub : s.image f ⊆ range (m+1) := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le x.1.property)
    simpa only [card_image_of_injOn hi, card_range] using card_le_card hsub
  rw [exp_log (by positivity)]
  let a := (m:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  refine le_trans (b := ∑ x ∈ s, ((if good x then (1:ℝ) else 0) + a⁻¹))
    (sum_le_sum (fun x _ => ?_)) ?_
  · change exp (-(log a * flag (¬good x))) ≤ _
    by_cases hx : good x
    · simp [hx, flag, ha.le]
    · simp [hx, flag, exp_neg, exp_log ha]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hc : (s.card:ℝ)*a⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one ha]
    unfold a; exact_mod_cast hcard'
  have ht : (t.card:ℝ) ≤ k+1 := by exact_mod_cast hcard
  change (t.card:ℝ) + _ ≤ _
  linarith

def missed (j : ℝ) (Z : Finset Word) (x y : Word) :=
  E q x (fun l => E q y (fun r => flag (¬located j Z l r)))

theorem locate_loss {Z : Finset Word} {k : ℕ} (hk : ∀ z ∈ Z, z.length ≤ k)
    (j : ℝ) (x y : Word) : loss q x y ≤ log (k+2:ℝ) + log (x.length+1:ℝ) * missed q j Z x y := by
  let P := pair (W q x) (W q y)
  let G (z : Output x.length × Output y.length) := flag (¬located j Z z.1.val z.2.val)
  let b := log (x.length+1:ℝ)
  obtain ⟨K,hK,he,hp⟩ := disintegrate P join
  let F := P.map join
  have step (w) : F.mass w * (K w).entropy ≤ F.mass w *
      (log (k+2:ℝ) + b * ∑ z, (K w).mass z * G z) := by
    by_cases hw : F.mass w = 0
    · simp [hw]
    let s := univ.filter (fun z : Output x.length × Output y.length => join z = w)
    have hs (z) : z ∈ s ↔ join z = w := by simp [s]
    have h := kraft_on (K w) s (fun z hz => (hs z).mpr (by
      by_contra hn; exact mul_ne_zero hw hz ((hp w z).trans (ite_eq_right hn))))
      (fun z => b*G z) (locate_kraft hk j s fun i hi l hl =>
        ((hs i).mp hi).trans ((hs l).mp hl).symm)
    apply mul_le_mul_of_nonneg_left _ (F.nonneg w)
    simpa only [add_comm (log _), mul_sum, mul_left_comm b] using h
  have h := sum_le_sum (s := univ) (fun w _ => step w)
  rw [avg_affine] at h
  have hm := Law.mix_expectation (P.map join) K G
  rw [hK] at hm
  have hG : ∑ z, P.mass z * G z = missed q j Z x y := by
    simp only [P, G, pair, Law.joint, Fintype.sum_prod_type, missed, E, mul_sum, mul_assoc]
  rw [hG] at hm
  rw [split_eq, he, add_sub_cancel_left, hm]
  exact h

theorem deviation (w : Word) :
    E q w (fun y => |(y.length:ℝ)-q.s*w.length|) ≤ width w * (2*exp 1) := by
  have hw := width_pos w
  have h := length_mgf q w (width w)⁻¹ (inv_nonneg.mpr hw.le)
    (inv_le_one_of_one_le₀ (width_ge w))
  have ha : (w.length:ℝ) * ((width w)⁻¹)^2 ≤ 1 := by
    rw [inv_pow, width, sq_sqrt (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
    simp
  rw [← inv_mul_le_iff₀ hw, ← E_mul]
  refine (E_mono q w (fun t => (le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _))).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) (by norm_num)

def missCost (Z : Finset Word) (v : Word) := E q v (fun y => flag (y ∉ Z))

/-- Scan only to the right of a threshold strictly inside the last pure
stretch. A competing earlier hit must be entirely in that stretch. -/
theorem scan_missed (x t v y : Word) (ht : 0 < t.length) (Z : Finset Word) :
    let j := q.s*x.length + q.s*t.length/2
    missed q j Z (x++t) (v++y) ≤
      ((width (x++t)+width x) * (2*exp 1))/(q.s*t.length/2) +
        E q t (fun l => flag (occurs Z l)) + missCost q Z v := by
  intro j
  let b := q.s*t.length/2
  have hb : 0 < b := by have := q.s_pos; unfold b; positivity
  let dev (w r : Word) := b⁻¹ * |(r.length:ℝ)-q.s*w.length|
  have hd (w r) : 0 ≤ dev w r := mul_nonneg (inv_nonneg.mpr hb.le) (abs_nonneg _)
  have h1 (l z w r : Word) :
      flag (¬located j Z (l++z) (w++r)) ≤
        dev (x++t) (l++z) + dev x l + flag (occurs Z z) + flag (w ∉ Z) := by
    have a := hd (x++t) (l++z)
    have a' := hd x l
    have c := flag_nn (occurs Z z)
    have c' := flag_nn (w ∉ Z)
    by_cases e : j ≤ (l++z).length
    · by_cases e' : (l.length:ℝ) ≤ j
      · by_cases oc : occurs Z z
        · rw [show flag (occurs Z z) = 1 by simp [flag, oc]]
          linarith [flag_le (¬located j Z (l++z) (w++r))]
        by_cases hw : w ∈ Z
        · have h : located j Z (l++z) (w++r) := by
            refine ⟨e, ⟨w,hw,List.prefix_append ..⟩, fun d hd' s hs he => oc ?_⟩
            have hl : l.length ≤ d.length := Nat.cast_le.mp (e'.trans hd')
            obtain ⟨u,hu⟩ := he
            refine ⟨d.drop l.length,s,hs,u,?_⟩
            have he' := congrArg (List.drop l.length) hu
            rwa [List.drop_left, List.drop_append_of_le_length
              (by rw [List.length_append]; omega), List.drop_append_of_le_length hl] at he'
          rw [show flag (¬located j Z (l++z) (w++r)) = 0 by simp [flag, h]]
          linarith
        · rw [show flag (w ∉ Z) = 1 by simp [flag, hw]]
          linarith [flag_le (¬located j Z (l++z) (w++r))]
      · have hh : 1 ≤ dev x l := by
          unfold dev
          rw [le_inv_mul_iff₀ hb, mul_one]
          apply le_trans _ (le_abs_self _)
          unfold j at e'
          unfold b
          linarith
        linarith [flag_le (¬located j Z (l++z) (w++r))]
    · have hh : 1 ≤ dev (x++t) (l++z) := by
        unfold dev
        rw [le_inv_mul_iff₀ hb, mul_one]
        apply le_trans _ (neg_le_abs _)
        rw [List.length_append (as := x), Nat.cast_add, mul_add]
        unfold j at e
        unfold b
        linarith
      linarith [flag_le (¬located j Z (l++z) (w++r))]
  have h2 := E_mono q x (fun l => E_mono q t (fun z =>
    E_mono q v (fun w => E_mono q y (h1 l z w))))
  simp only [E_const, E_add] at h2
  have he (w) : E q w (dev w) ≤ b⁻¹ * (width w*(2*exp 1)) := by
    unfold dev
    rw [E_mul]
    exact mul_le_mul_of_nonneg_left (deviation q w) (inv_nonneg.mpr hb.le)
  rw [← E_append q x t (dev (x++t))] at h2
  unfold missed missCost
  simp only [E_append]
  refine h2.trans ?_
  rw [div_eq_inv_mul]
  change _ ≤ b⁻¹ * _ + _ + _
  linarith only [he (x++t), he x]

end Visible

section Separation

open Periodic
open scoped Fin.CommRing

def llr (R Q : StationaryLaw) (x : Word) := cost Q x - cost R x

def kl (R Q : StationaryLaw) (k : ℕ) := R.mean k (llr R Q)

variable {R Q : StationaryLaw}

/-- If the best uniform lower ratio is `c`, conditioning a Q-future
on an R-past improves the ratio to at least `c + (1-c)*a`. -/
private theorem tilt_gap (hQ : ∀ x, 0 < Q x) (hneq : R ≠ Q) {a : ℝ} (ha : 0 < a)
    (hm : ∀ x y, a * (Q x * Q y) ≤ Q (x ++ y)) :
    ∃ (w : Word) (b : ℝ), R w < b ∧
      ∀ n, b ≤ ∑ x ∈ words n, R x / Q x * Q (x ++ w) := by
  let S := Set.range (fun x => R x / Q x)
  let c := sInf S
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact div_nonneg (R.nonneg _) (hQ _).le
  have hc (x) : c * Q x ≤ R x := (le_div_iff₀ (hQ x)).mp (csInf_le hb ⟨x,rfl⟩)
  have hc' : c < 1 := by
    by_contra! h
    apply hneq
    ext x
    have e := sum_eq_sum_iff_of_le (s := words x.length) (f := Q.mass) (g := R.mass)
      (fun y _ => (le_mul_of_one_le_left (hQ y).le h).trans (hc y))
    exact (e.mp ((Q.total _).trans (R.total _).symm) x (mem_words.mpr rfl)).symm
  have h : ∃ w, R w < (c+(1-c)*a) * Q w := by
    by_contra! he
    have h' : c+(1-c)*a ≤ c := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x,rfl⟩
      exact (le_div_iff₀ (hQ x)).mpr (he x)
    linarith [mul_pos (sub_pos.mpr hc') ha]
  obtain ⟨w,hw⟩ := h
  refine ⟨w, _, hw, fun n => ?_⟩
  calc
    _ = ∑ x ∈ words n, (c * Q (x ++ w) + (R x - c * Q x) * (a * Q w)) := by
      rw [sum_add_distrib, ← mul_sum, Q.sum_prefix, ← sum_mul, sum_sub_distrib,
        ← mul_sum, R.total, Q.total]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have hx := hQ x
      have h₁ := mul_le_mul_of_nonneg_left (hm x w) (sub_nonneg.mpr (hc x))
      field_simp
      linarith only [h₁]

/-- A one-event Gibbs tilt gives a fixed positive increment of KL
at every depth. No convergence rate for a hidden phase is needed. -/
theorem kl_step (hR : ∀ x, 0 < R x) (hQ : ∀ x, 0 < Q x) (hneq : R ≠ Q)
    {a : ℝ} (ha : 0 < a) (hm : ∀ x y, a * (Q x * Q y) ≤ Q (x ++ y)) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n, kl R Q n + δ ≤ kl R Q (n+k) := by
  obtain ⟨w,b,hw,hb⟩ := tilt_gap hQ hneq ha hm
  let t := (b-R w)/(2*R w)
  have ht : 0 < t := div_pos (sub_pos.mpr hw) (mul_pos zero_lt_two (hR _))
  have h₀ : (1+t)*R w < b := by
    have e : t * (2*R w) = b-R w := div_mul_cancel₀ _ (mul_pos zero_lt_two (hR w)).ne'
    linarith
  have hb' : 0 < b := (hR _).trans hw
  have hd : t * R w < (1-exp (-t))*b := by
    have h₁ : exp (-t) ≤ (1+t)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp t])
    have h₂ := mul_lt_mul_of_pos_left h₀ ht
    have h₃ : t * R w < (1-(1+t)⁻¹)*b := by field_simp; linarith only [h₂]
    exact h₃.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ _) hb'.le)
  refine ⟨w.length, (1-exp (-t))*b-t*R w, sub_pos.mpr hd, fun n => ?_⟩
  let V (x y : Word) := R x / Q x * Q (x ++ y)
  have ht' (x y) : 0 < V x y := mul_pos (div_pos (hR _) (hQ _)) (hQ _)
  have h (x y : Word) :
      R (x++y)*llr R Q x + (R (x++y) - V x y) +
        (if y = w then (1-exp (-t))*V x y - t*R (x++y) else 0) ≤
          R (x++y)*llr R Q (x++y) := by
    have he : log (V x y) = log (R x) - log (Q x) + log (Q (x ++ y)) := by
      unfold V
      rw [log_mul (div_pos (hR _) (hQ _)).ne' (hQ _).ne', log_div (hR _).ne' (hQ _).ne']
    unfold llr cost
    split
    · have hg := Law.gibbs_term _ _ (hR (x++y)).le (mul_pos (exp_pos (-t)) (ht' x y))
      rw [log_mul (exp_pos _).ne' (ht' x y).ne', log_exp, he] at hg
      linarith
    · have hg := Law.gibbs_term _ _ (hR (x++y)).le (ht' x y)
      rw [he] at hg
      linarith
  have hv (x) : ∑ y ∈ words w.length, V x y = R x := by
    simp only [V, ← mul_sum, Q.sum_suffix, div_mul_cancel₀ _ (hQ x).ne']
  have e := sum_le_sum (s := words n) (fun x _ =>
    sum_le_sum (s := words w.length) (fun y _ => h x y))
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, R.sum_suffix, hv,
    sub_self, add_zero, sum_ite_eq', mem_words, ite_true, ← mul_sum, R.sum_prefix] at e
  unfold kl
  rw [StationaryLaw.mean_apply, StationaryLaw.mean_apply, sum_words_add]
  have ht₁ : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₁ : (1-exp (-t))*b ≤ (1-exp (-t))*∑ x ∈ words n, V x w :=
    mul_le_mul_of_nonneg_left (hb n) ht₁
  linarith only [e, h₁]

private theorem homogenize {f : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K) (h0 : f 0 = 0)
    (h : ∀ i j, |f (i+j) - (f i + f j)| ≤ K) :
    ∃ d : ℝ, ∀ j : ℕ, |f j - d*j| ≤ K := by
  have rep (i j : ℕ) : |f (i*j) - j * f i| ≤ j*K := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Nat.mul_succ, Nat.cast_succ, abs_le]
      constructor <;> linarith only [abs_le.mp (h (i*j) i), abs_le.mp ih]
  let S := (fun i : ℕ => (f i - K) / i) '' Set.Ioi 0
  have hi (j : ℕ) (hj : 0 < j) : (f j + K) / j ∈ upperBounds S := by
    rintro _ ⟨i,hi,rfl⟩
    change 0 < i at hi
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj)]
    have e := rep j i
    rw [Nat.mul_comm] at e
    linarith only [abs_le.mp e, abs_le.mp (rep i j)]
  refine ⟨sSup S, fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simpa [h0] using hk
  have hs : S.Nonempty := ⟨_,j,hj,rfl⟩
  have e := (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp
    (csSup_le hs (hi j hj))
  have e' := (div_le_iff₀ (Nat.cast_pos.mpr hj)).mp
    (le_csSup (s := S) ⟨_,hi j hj⟩ ⟨j,hj,rfl⟩)
  rw [abs_le]; constructor <;> linarith

variable {p : ℕ} [NeZero p] (u v : Fin p → Bool) (q : DeletionRate)

def drift := llr (bg v q) (bg u q)

theorem drift_lip (hu : Function.Surjective u) (hv : Function.Surjective v) :
    ∃ L : ℝ, 0 < L ∧ Alignment.Lip L (drift u v q) := by
  let B := 4*phaseFee (p := p) q - log (q.d^p * q.s)
  have hb : 0 ≤ B := (abs_nonneg _).trans (cost_lip u q hu [] [] true)
  refine ⟨2*B+1, by positivity, fun l r b => ?_⟩
  have h₁ := abs_le.mp (cost_lip u q hu l r b)
  have h₂ := abs_le.mp (cost_lip v q hv l r b)
  unfold drift llr B
  rw [abs_le]; constructor <;> linarith only [h₁,h₂]

theorem kl_rate (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hne : ¬ ∃ i : Fin p, ∀ j, v j = u (i+j)) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, |kl (bg v q) (bg u q) k - D*k| ≤ 2*phaseFee (p := p) q := by
  let K := 2*phaseFee (p := p) q
  have hk : 0 ≤ K := mul_nonneg zero_le_two ((abs_nonneg _).trans (cost_add u q hu [] []))
  let R := bg v q
  let Q := bg u q
  have h (m n) : |kl R Q (m+n) - (kl R Q m + kl R Q n)| ≤ K := by
    have h₁ (x y) : |llr R Q (x++y) - (llr R Q x + llr R Q y)| ≤ K := by
      unfold llr K R Q
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (cost_add u q hu x y), abs_le.mp (cost_add v q hv x y)]
    have e : (∑ x ∈ words m, ∑ y ∈ words n, R (x++y) *
        (llr R Q (x++y) - (llr R Q x + llr R Q y))) =
        kl R Q (m+n) - (kl R Q m + kl R Q n) := by
      simp only [kl, StationaryLaw.mean_apply, sum_words_add, mul_sub, mul_add, sum_sub_distrib,
        sum_add_distrib, ← sum_mul, R.sum_suffix]
      rw [sum_comm (s := words m) (t := words n) (f := fun x y => R (x++y)*llr R Q y)]
      simp only [← sum_mul, R.sum_prefix]
    rw [← e]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_))
        (show (∑ x ∈ words m, ∑ y ∈ words n, R (x++y)*K) ≤ K by
          simp only [← sum_mul, R.sum_suffix, R.total, one_mul, le_refl]))
    rw [abs_mul, abs_of_nonneg (R.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h₁ x y) (R.nonneg _)
  obtain ⟨D,hD⟩ := homogenize hk (by simp [kl, llr, cost, R.empty, Q.empty]) h
  refine ⟨D, ?_, hD⟩
  have hn : bg v q ≠ bg u q := mt (survivor_eq_iff v q u).mp hne
  obtain ⟨k,d,hd,hs⟩ := kl_step (positive v q hv) (positive u q hu) hn
    (pow_pos q.pos p) (fun x y => (quasi_bernoulli u q x y).1)
  have he (n : ℕ) : n*d ≤ kl R Q (k*n) := by
    induction n with
    | zero => simp [kl, llr, cost, R.empty, Q.empty]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (hs _)
  obtain ⟨j,hj⟩ := exists_nat_gt (K/d)
  rw [div_lt_iff₀ hd] at hj
  by_contra! h'
  linarith only [he j, hj, (abs_le.mp (hD (k*j))).2,
    mul_nonpos_of_nonpos_of_nonneg h' (Nat.cast_nonneg (k*j))]

private theorem phase_total (i : Fin p) (k : ℕ) : ∑ x ∈ words k, phase u q i x = 1 := by
  induction k generalizing i with
  | zero => simp [words]
  | succ k ih =>
    let a (j : Fin p) := ∑ x ∈ words (k+1), phase u q j x
    have step (j : Fin p) : a j - 1 = q.d * (a (j+1) - 1) := by
      have e (x) : phase u q j (false::x) + phase u q j (true::x) =
          q.d*(phase u q (j+1) (false::x) + phase u q (j+1) (true::x)) +
          q.s*phase u q (j+1) x := by
        rw [phase_cons u q j, phase_cons u q j]
        cases u j <;> simp <;> ring
      simp only [a, sum_words_succ, e]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih, DeletionRate.s]
      ring
    obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun j => |a j - 1|) univ_nonempty
    have h : |a j - 1| ≤ q.d * |a j - 1| := by
      conv_lhs => rw [step, abs_mul, abs_of_pos q.pos]
      exact mul_le_mul_of_nonneg_left (hj _ (mem_univ _)) q.pos.le
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm ((hj i (mem_univ _)).trans (nonpos_of_mul_nonneg_right
      (by linarith only [h] : 0 ≤ (q.d-1)*|a j - 1|) (sub_neg.mpr q.lt_one))) (abs_nonneg _)

private theorem complete_price (i : Fin p) {L : ℝ} {f : Word → ℝ} (hf : Alignment.Lip L f)
    (k : ℕ) (y : Word) :
    |(∑ x ∈ words k, remaining (phase u q i) x y * f x) - f y| ≤
      L * |(y.length:ℝ)-k| := by
  induction k generalizing y f with
  | zero =>
    simp only [words, sum_singleton, remaining, one_mul, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    simpa only [List.append_nil, abs_sub_comm (f [])] using hf.start y []
  | succ k ih =>
    cases y with
    | nil =>
      have e (x) : remaining (phase u q i) x [] = phase u q i x := by
        cases x <;> simp [remaining]
      simp only [e, List.length_nil, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have he : ∑ x ∈ words (k+1), phase u q i x * f [] = f [] := by rw [← sum_mul, phase_total, one_mul]
      conv_lhs => rhs; rw [← he]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun x hx => ?_)
        (show ∑ x ∈ words (k+1), phase u q i x * (L * ((k+1:ℕ):ℝ)) ≤ _ by
          rw [← sum_mul, phase_total, one_mul]))
      rw [← mul_sub, abs_mul, abs_of_nonneg (phase_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (by simpa [mem_words.mp hx] using hf.start x [])
        (phase_nonneg ..)
    | cons b y =>
      rw [sum_words_succ, List.length_cons, Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub]
      cases b <;> simp [remaining] <;> exact ih (hf.pre _) y

private theorem price_phase (i : Fin p) {L : ℝ} (hl : 0 ≤ L)
    {f : Word → ℝ} (hf : Alignment.Lip L f) (k h : ℕ) :
    let w := copies (List.ofFn u) h
    |(∑ x ∈ words k, phase u q i x * f x) - E q w f| ≤
      L * (width w * (2*exp 1) + |q.s*w.length - k| + 2*p) := by
  intro w
  let r := (-i).val
  let a := Periodic.read u i r
  let j := i + ((r+p*h:ℕ) : Fin p)
  let g (y : Word) := ∑ x ∈ words k, remaining (phase u q j) x y * f x
  have hread : Periodic.read u i (r+p*h) = a ++ w := by
    have he (m : ℕ) : Periodic.read u i (r+m) = a ++ Periodic.read u 0 m := by
      induction m with
      | zero => simp [Periodic.read, a]
      | succ m ih =>
        rw [Nat.add_succ, read_snoc, ih, read_snoc u 0, List.append_assoc,
          Nat.cast_add, ← add_assoc, show i+(r:Fin p) = 0 by
            unfold r; rw [Fin.cast_val_eq_self, add_neg_cancel]]
    rw [he, read_copies]
  have e : E q (a++w) g = ∑ x ∈ words k, phase u q i x * f x := by
    rw [← mean_emit, ← hread]
    simp only [g, mul_comm _ (f _), mean_sum, mean_scale, j, remain_read]
  have hm (x y : Word) (hx : x.length ≤ p) : |g (x++y) - f y| ≤
      L * (|(y.length:ℝ) - q.s*w.length| + |q.s*w.length-k| + 2*p) := by
    refine (abs_sub_le _ (f (x++y)) _).trans
      ((add_le_add (complete_price u q j hf k (x++y)) (hf.start x y)).trans ?_)
    rw [← mul_add, List.length_append, Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hl
    have h₁ : (x.length:ℝ) ≤ p := Nat.cast_le.mpr hx
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [h₁, Nat.cast_nonneg (α := ℝ) x.length,
      le_abs_self ((y.length:ℝ)-q.s*w.length), neg_le_abs ((y.length:ℝ)-q.s*w.length),
      le_abs_self (q.s*w.length-k), neg_le_abs (q.s*w.length-k)]
  rw [← e, E_append]
  have he (x : Word) (hx : x.length ≤ p) : |E q w (fun y => g (x++y)) - E q w f| ≤
      L * (width w * (2*exp 1) + |q.s*w.length-k| + 2*p) := by
    rw [← mean_emit, ← mean_emit, ← mean_sub]
    have ha := (E_abs q w _).trans (E_mono q w fun y => hm x y hx)
    rw [E_mul, E_add, E_add, E_const, E_const] at ha
    rw [mean_emit]
    exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (deviation ..)
      le_rfl) le_rfl) hl)
  rw [← mean_emit q a, ← mean_const (isLaw_emit q a) (E q w f), ← mean_sub, mean_emit]
  apply (E_abs ..).trans
  rw [← mean_emit]
  exact (mean_mono_on (isLaw_emit q a) (fun x hx =>
    he x ((length_emit q hx).trans (by rw [show a.length = r from length_read ..]
                                       exact (Fin.isLt (-i)).le)))).trans_eq
    (mean_const (isLaw_emit ..) _)

theorem mean_coupling {L : ℝ} (hl : 0 ≤ L) {f : Word → ℝ} (hf : Alignment.Lip L f)
    (k h : ℕ) :
    let w := copies (List.ofFn u) h
    |(bg u q).mean k f - E q w f| ≤
      L * (width w * (2*exp 1) + |q.s*w.length - k| + 2*p) := by
  intro w
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, StationaryLaw.mean_apply, mul_sum]
  simp only [← mul_assoc (p:ℝ), bg, ← sum_phase, sum_mul]
  rw [sum_comm]
  have he (t : ℝ) : p*t = ∑ _i : Fin p, t := by simp
  rw [he (E q w f), mul_assoc (p:ℝ) L, he (L * _), ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => price_phase u q i hl hf k h)

abbrev power (x : Fin p → Bool) (h : ℕ) := copies (List.ofFn x) h

omit [NeZero p] in
@[simp] theorem power_length (h : ℕ) : (power u h).length = p*h := by
  rw [power, length_copies, List.length_ofFn]

theorem drift_mean (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hne : ¬ ∃ i : Fin p, ∀ j, v j = u (i+j)) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ n : ℕ,
      |E q (power v n) (drift u v q) - κ*n| ≤ K * width (power v n) := by
  obtain ⟨D,hd,h⟩ := kl_rate u v q hu hv hne
  obtain ⟨L,hl,hf⟩ := drift_lip u v q hu hv
  let F := 2*phaseFee (p := p) q
  have hF : 0 ≤ F := (abs_nonneg _).trans (h 0)
  refine ⟨D*q.s*p, L*(2*exp 1 + 1 + 2*p) + F + D,
    mul_pos (mul_pos hd q.s_pos) (Nat.cast_pos.mpr (NeZero.pos p)), by positivity, fun n => ?_⟩
  let w := power v n
  let k := ⌊q.s * w.length⌋₊
  have hk : |q.s*w.length - k| ≤ 1 :=
    abs_le.mpr ⟨by linarith [show (k:ℝ) ≤ q.s*w.length from
        Nat.floor_le (mul_nonneg q.s_pos.le (Nat.cast_nonneg _))],
      by linarith [show q.s*w.length < (k:ℝ)+1 from Nat.lt_floor_add_one _]⟩
  have he : |kl (bg v q) (bg u q) k - E q w (drift u v q)| ≤
      L * (width w * (2*exp 1) + |q.s*w.length - k| + 2*p) :=
    mean_coupling v q hl.le hf k n
  have h₁ : |D*q.s*p*n - D*k| ≤ D := by
    rw [show D*q.s*p*n - D*k = D*(q.s*w.length - k) by
      unfold w; rw [power_length, Nat.cast_mul]; ring, abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hk
  have h₂ : 0 ≤ L*(1+2*p) + F + D := by positivity
  have h₃ := le_mul_of_one_le_right h₂ (width_ge w)
  change |E q w _ - _| ≤ _ * width w
  have hh : |kl (bg v q) (bg u q) k - D*k| ≤ F := h k
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he, abs_le.mp h₁, h₃, abs_le.mp hh,
    mul_le_mul_of_nonneg_left hk hl.le]

theorem drift_limit (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hne : ¬ ∃ i : Fin p, ∀ j, v j = u (i+j)) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun n : ℕ => E q (power v n) (drift u v q) / n) atTop (𝓝 κ) := by
  obtain ⟨κ,K,hκ,_,h⟩ := drift_mean u v q hu hv hne
  have hw : Tendsto (fun n : ℕ => width (power v n)/n) atTop (𝓝 0) := by
    have ht := ((tendsto_const_div_atTop_nhds_zero_nat (p:ℝ)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2)).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sqrt_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [width, power_length, Nat.cast_mul]
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [show (p:ℝ)/n + (1/n)^2 = ((p:ℝ)*n+1)/n^2 by field_simp,
      sqrt_div (by positivity), sqrt_sq hn'.le]
  refine ⟨κ,hκ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := hw.const_mul K
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, ← mul_div_assoc,
    show E q (power v n) (drift u v q) / (n:ℝ) - κ =
        (E q (power v n) (drift u v q) - κ*n) / n by
      rw [sub_div, mul_div_cancel_right₀ _ hn'.ne'], abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h n) hn'.le

theorem edit_deviation {L t r : ℝ} {f : Word → ℝ} (hf : Alignment.Lip L f)
    (ht : 0 ≤ t) (ht' : t*L ≤ 1) (w : Word) :
    E q w (fun y => flag (r ≤ f y - E q w f)) ≤
      exp (w.length * (t*L)^2 - t*r) := by
  have he (y : Word) : exp (t*(E q w f + r)) * flag (r ≤ f y - E q w f) ≤ exp (t*f y) := by
    unfold flag
    split
    · rename_i hy
      rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
    · rw [mul_zero]; exact (exp_pos _).le
  have h := (E_mono q w he).trans (Alignment.mgf q hf ht ht' w)
  rw [E_mul, ← le_div_iff₀' (exp_pos _), ← exp_sub] at h
  exact h.trans_eq (congrArg exp (by ring))

omit [NeZero p] in
theorem edit_tails {L κ ρ : ℝ} {f : Word → ℝ} (hL : 0 < L) (hf : Alignment.Lip L f)
    (hm : Tendsto (fun n : ℕ => E q (power v n) f / n) atTop (𝓝 κ)) (hr : 0 < ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      E q (power v n) (fun y => flag (¬ |f y - κ*n| ≤ ρ*n)) ≤ 2*exp (-d*n) := by
  let t := min (1/L) (ρ/(4*(p+1:ℝ)*L^2))
  have ht : 0 < t := by unfold t; positivity
  have ht₁ := (le_div_iff₀ hL).mp (show t ≤ 1/L from min_le_left ..)
  have ht₂ := (le_div_iff₀ (by positivity : 0 < 4*(p+1:ℝ)*L^2)).mp
    (show t ≤ ρ/_ from min_le_right ..)
  refine ⟨t*ρ/4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (Metric.tendsto_nhds.mp hm) (ρ/2) (half_pos hr)]
    with n hn hh
  let w := power v n
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn', div_lt_iff₀ hn'] at hh
  have h (y) : flag (¬ |f y - κ*n| ≤ ρ*n) ≤
      flag (ρ*n/2 ≤ f y - E q w f) + flag (ρ*n/2 ≤ -f y - E q w (fun x => -f x)) := by
    rw [E_neg]
    unfold flag w
    rw [abs_le]
    split
    · rename_i he
      split <;> split <;> norm_num
      exact he ⟨by linarith, by linarith⟩
    · split <;> split <;> norm_num
  have he := E_mono q w h
  rw [E_add] at he
  rw [two_mul]
  refine he.trans (add_le_add ((edit_deviation q hf ht.le ht₁ _).trans ?_)
    ((edit_deviation q hf.neg ht.le ht₁ _).trans ?_)) <;>
    rw [exp_le_exp, show w.length = p*n from power_length .., Nat.cast_mul] <;>
    linarith only [mul_le_mul_of_nonneg_right ht₂ (mul_pos ht hn').le,
      show 0 ≤ t^2*L^2*n by positivity]

end Separation

/-! We use the high repetition number as the index. All logarithmic
scales below are in nats per copy, including those of the two clocks. -/

def Slope (x : ℕ → ℝ) (a : ℝ) := Tendsto (fun n => x n / n) atTop (𝓝 a)

structure Pace (x : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < x n
  slope : Slope (fun n => log (x n)) a

section Scales

variable {x y z : ℕ → ℝ} {a b : ℝ}

theorem Slope.const (c : ℝ) : Slope (fun _ => c) 0 :=
  tendsto_const_div_atTop_nhds_zero_nat _

theorem Slope.line (c : ℝ) : Slope (fun n => c*n) c := by
  apply (tendsto_const_nhds (x := c)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

theorem Slope.congr (h : Slope x a) (e : ∀ᶠ n in atTop, x n = y n) : Slope y a :=
  (show Tendsto _ _ _ from h).congr' (e.mono fun _ he => congrArg (· / _) he)

theorem Slope.add (h : Slope x a) (g : Slope y b) : Slope (fun n => x n + y n) (a+b) := by
  unfold Slope at *
  simpa only [add_div] using h.add g

theorem Slope.sub (h : Slope x a) (g : Slope y b) : Slope (fun n => x n - y n) (a-b) := by
  unfold Slope at *
  simpa only [sub_div] using h.sub g

theorem Slope.scale (h : Slope x a) (c : ℝ) : Slope (fun n => c*x n) (c*a) := by
  unfold Slope at *
  simpa only [mul_div_assoc] using h.const_mul c

theorem Slope.max (h : Slope x a) (g : Slope y b) :
    Slope (fun n => max (x n) (y n)) (max a b) := by
  unfold Slope at *
  apply (h.max g).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]

theorem Slope.squeeze (h : Slope x a) (g : Slope z a)
    (h₁ : ∀ᶠ n in atTop, x n ≤ y n) (h₂ : ∀ᶠ n in atTop, y n ≤ z n) : Slope y a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' h g
    (h₁.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))
    (h₂.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))

theorem Slope.mul_vanishing (h : Slope x a) (g : Tendsto y atTop (𝓝 0)) :
    Slope (fun n => x n*y n) 0 := by
  unfold Slope at *
  simpa only [mul_zero, div_mul_eq_mul_div] using h.mul g

theorem Slope.lt (h : Slope x a) (g : Slope y b) (hl : a < b) :
    ∀ᶠ n in atTop, x n < y n := by
  unfold Slope at *
  obtain ⟨c,hc,hc'⟩ := exists_between hl
  filter_upwards [h.eventually (gt_mem_nhds hc),g.eventually (lt_mem_nhds hc'),
    eventually_gt_atTop 0] with n he he' hn
  exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (he.trans he')

theorem Pace.const (h : 0 < a) : Pace (fun _ => a) 0 :=
  ⟨Eventually.of_forall fun _ => h, Slope.const _⟩

theorem Pace.index : Pace (fun n => (n:ℝ)) 0 :=
  ⟨(eventually_gt_atTop 0).mono fun _ hn => Nat.cast_pos.mpr hn,
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop⟩

theorem Pace.exponential (a : ℝ) : Pace (fun n => exp (a*n)) a :=
  ⟨Eventually.of_forall fun _ => exp_pos _,
    (Slope.line a).congr (Eventually.of_forall fun _ => (log_exp _).symm)⟩

theorem Pace.mul (h : Pace x a) (g : Pace y b) : Pace (fun n => x n * y n) (a+b) :=
  ⟨(h.pos.and g.pos).mono fun _ e => mul_pos e.1 e.2, (h.slope.add g.slope).congr
    ((h.pos.and g.pos).mono fun _ e => (log_mul e.1.ne' e.2.ne').symm)⟩

theorem Pace.left (h : Pace x a) {c : ℝ} (hc : 0 < c) : Pace (fun n => c * x n) a := by
  simpa only [zero_add] using (Pace.const hc).mul h

theorem Pace.right (h : Pace x a) {c : ℝ} (hc : 0 < c) : Pace (fun n => x n * c) a := by
  simpa only [add_zero] using h.mul (Pace.const hc)

theorem Pace.div (h : Pace x a) (g : Pace y b) : Pace (fun n => x n / y n) (a-b) :=
  ⟨(h.pos.and g.pos).mono fun _ e => div_pos e.1 e.2, (h.slope.sub g.slope).congr
    ((h.pos.and g.pos).mono fun _ e => (log_div e.1.ne' e.2.ne').symm)⟩

theorem Pace.sqrt (h : Pace x a) : Pace (fun n => √(x n)) (a/2) := by
  refine ⟨h.pos.mono fun _ he => sqrt_pos.mpr he, ?_⟩
  rw [div_eq_inv_mul]
  exact (h.slope.scale _).congr (h.pos.mono fun _ he => by rw [log_sqrt he.le, div_eq_inv_mul])

theorem Pace.squeeze (h : Pace x a) (g : Pace z a)
    (h₁ : ∀ᶠ n in atTop, x n ≤ y n) (h₂ : ∀ᶠ n in atTop, y n ≤ z n) : Pace y a := by
  have hy := (h.pos.and h₁).mono fun _ e => e.1.trans_le e.2
  exact ⟨hy,h.slope.squeeze g.slope ((h.pos.and h₁).mono fun _ e => log_le_log e.1 e.2)
    ((hy.and h₂).mono fun _ e => log_le_log e.1 e.2)⟩

theorem Pace.maximum (h : Pace x a) (g : Pace y b) :
    Pace (fun n => max (x n) (y n)) (max a b) := by
  refine ⟨h.pos.mono fun _ he => he.trans_le (le_max_left ..), (h.slope.max g.slope).congr ?_⟩
  filter_upwards [h.pos, g.pos] with n hx hy
  rcases le_total (x n) (y n) with he|he
  · rw [max_eq_right he, max_eq_right (log_le_log hx he)]
  · rw [max_eq_left he, max_eq_left (log_le_log hy he)]

theorem Pace.add (h : Pace x a) (g : Pace y b) :
    Pace (fun n => x n + y n) (max a b) := by
  apply (h.maximum g).squeeze ((h.maximum g).left zero_lt_two)
  · filter_upwards [h.pos,g.pos] with n hx hy
    exact max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le)
  · exact Eventually.of_forall fun n => by linarith [le_max_left (x n) (y n), le_max_right (x n) (y n)]

theorem Pace.succ (h : Pace x a) (ha : 0 ≤ a) :
    Pace (fun n => x n + 1) a := by
  simpa only [max_eq_left ha] using h.add (Pace.const one_pos)

theorem Pace.lt (h : Pace x a) (g : Pace y b) (hl : a < b) :
    ∀ᶠ n in atTop, x n < y n := by
  filter_upwards [h.pos,g.pos,h.slope.lt g.slope hl] with _ hx hy he
  exact (log_lt_log_iff hx hy).mp he

theorem Pace.decays (h : Pace x a) (ha : a < 0) : Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.pos, h.lt (Pace.const hε) ha] with n hn he
  rwa [Real.dist_eq, sub_zero, abs_of_pos hn]

def extent (a : ℝ) (n : ℕ) := ⌈exp (a*n)⌉₊

theorem extent_pace (ha : 0 ≤ a) : Pace (fun n => (extent a n : ℝ)) a := by
  apply (Pace.exponential a).squeeze ((Pace.exponential a).succ ha)
  · exact Eventually.of_forall fun _ => Nat.le_ceil _
  · exact Eventually.of_forall fun _ => (Nat.ceil_lt_add_one (exp_pos _).le).le

end Scales

section Geometry

open scoped Fin.CommRing
variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}

structure Zone (u v : Fin p → Bool) (q : DeletionRate) where
  hu : Function.Surjective u
  hv : Function.Surjective v
  r : ℝ
  d : ℝ
  hr : 0 < r
  hd : 0 < d
  limit : Slope (fun n => E q (power v n) (drift u v q)) (12*r)
  tails : ∀ᶠ n : ℕ in atTop,
    E q (power v n) (fun y => flag (¬ |drift u v q y - 12*r*n| ≤ r*n)) ≤ 2*exp (-d*n)

theorem zone (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hne : ¬ ∃ i : Fin p, ∀ j, v j = u (i+j)) (q : DeletionRate) : Nonempty (Zone u v q) := by
  obtain ⟨κ,hκ,hm⟩ := drift_limit u v q hu hv hne
  obtain ⟨L,hL,hf⟩ := drift_lip u v q hu hv
  have hr : 0 < κ/12 := by positivity
  obtain ⟨d,hd,ht⟩ := edit_tails v q hL hf hm hr
  exact ⟨⟨hu,hv,_,_,hr,hd,by rwa [show 12*(κ/12) = κ by ring],
    by rwa [show 12*(κ/12) = κ by ring]⟩⟩

namespace Zone
variable (A : Zone u v q)

def H (n : ℕ) := extent A.r n
def b (n : ℕ) := extent (14*A.r) n
def N (n : ℕ) := extent (18*A.r) n
def rad (n : ℕ) := extent (10*A.r) n
def front (n i : ℕ) := i*A.H n
def back (n i : ℕ) := (3*A.b n-i)*A.H n
def band (n : ℕ) := Ico (A.b n) (2*A.b n)
def guard (n : ℕ) := power u (A.N n)

theorem bpos (n) : 0 < A.b n := Nat.ceil_pos.mpr (exp_pos _)
theorem Hpos (n) : 0 < A.H n := Nat.ceil_pos.mpr (exp_pos _)
theorem radpos (n) : 0 < A.rad n := Nat.ceil_pos.mpr (exp_pos _)
theorem band_card (n) : (A.band n).card = A.b n := by rw [band, Nat.card_Ico]; omega

theorem pb : Pace (fun n => (A.b n:ℝ)) (14*A.r) := extent_pace (by have := A.hr; positivity)
theorem pH : Pace (fun n => (A.H n:ℝ)) A.r := extent_pace A.hr.le
theorem pN : Pace (fun n => (A.N n:ℝ)) (18*A.r) := extent_pace (by have := A.hr; positivity)
theorem prad : Pace (fun n => (A.rad n:ℝ)) (10*A.r) := extent_pace (by have := A.hr; positivity)

theorem sides {i : ℕ → ℕ} (hi : ∀ n, i n ∈ A.band n) :
    Pace (fun n => (A.front n (i n):ℝ)) (15*A.r) ∧
    Pace (fun n => (A.back n (i n):ℝ)) (15*A.r) := by
  have e : Pace (fun n => ((A.b n * A.H n:ℕ):ℝ)) (15*A.r) := by
    simp only [Nat.cast_mul, show 15*A.r = 14*A.r + A.r by ring]
    exact A.pb.mul A.pH
  have e' : Pace (fun n => ((2*A.b n * A.H n:ℕ):ℝ)) (15*A.r) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using e.left zero_lt_two
  constructor <;> apply e.squeeze e' <;> apply Eventually.of_forall <;> intro n <;>
    apply Nat.cast_le.mpr <;> apply Nat.mul_le_mul_right <;>
    have := mem_Ico.mp (hi n) <;> omega

end Zone
end Geometry

section Clocks

variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}
  {a b : ℝ} {x y : ℕ → Word}

def Size (x : ℕ → Word) (a : ℝ) := Pace (fun n => ((x n).length:ℝ)+1) a

theorem Size.fixed (w : Word) : Size (fun _ => w) 0 := Pace.const (by positivity)

theorem Size.clock (h : Size x a) : Slope (fun n => Packet.clock (x n)) (a/2) := by
  simpa only [Packet.clock, div_eq_inv_mul] using (Pace.slope h).scale (2:ℝ)⁻¹

theorem Size.append (h : Size x a) (g : Size y b) :
    Size (fun n => x n ++ y n) (max a b) := by
  unfold Size at *
  apply (h.maximum g).squeeze (h.add g) <;> apply Eventually.of_forall <;> intro n <;>
    simp only [List.length_append, Nat.cast_add]
  · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (y n).length])
      (by linarith [Nat.cast_nonneg (α := ℝ) (x n).length])
  · linarith

theorem Size.power (u : Fin p → Bool) {j : ℕ → ℕ} (ha : 0 ≤ a)
    (hj : Pace (fun n => (j n:ℝ)) a) : Size (fun n => Packet.power u (j n)) a := by
  simp only [Size, power_length, Nat.cast_mul]
  exact (hj.left (Nat.cast_pos.mpr (NeZero.pos p))).succ ha

structure Clean (u : Fin p → Bool) (q : DeletionRate) (x : ℕ → Word) (a : ℝ) : Prop where
  size : Size x a
  debit : Slope (fun n => defect u q (x n)) 0

theorem Clean.fixed (u : Fin p → Bool) (q : DeletionRate) (w : Word) :
    Clean u q (fun _ => w) 0 := ⟨Size.fixed _, Slope.const _⟩

theorem defect_low (hu : Function.Surjective u) (q : DeletionRate) (w : Word) :
    -toll ≤ defect u q w := by
  unfold defect
  linarith only [gain_upper q (positive u q hu) w]

theorem Clean.power (hu : Function.Surjective u) (q : DeletionRate)
    {j : ℕ → ℕ} (ha : 0 ≤ a) (hj : Pace (fun n => (j n:ℝ)) a) :
    Clean u q (fun n => Packet.power u (j n)) a := by
  obtain ⟨K,hK⟩ := pure_defect u q hu
  exact ⟨Size.power u ha hj, (Slope.const _).squeeze (Slope.const _)
    (Eventually.of_forall fun _ => defect_low hu q _) (Eventually.of_forall fun _ => hK _)⟩

theorem Clean.append (h : Clean u q x a) (hu : Function.Surjective u) (g : Clean u q y b) :
    Clean u q (fun n => x n ++ y n) (max a b) := by
  have ht := (h.debit.add g.debit).add (Slope.const (log 2 + toll + phaseFee (p := p) q))
  rw [zero_add, zero_add] at ht
  exact ⟨h.size.append g.size, (Slope.const _).squeeze ht (Eventually.of_forall fun _ =>
    defect_low hu q _) (Eventually.of_forall fun _ => defect_append u q hu _ _)⟩

theorem Clean.gain (h : Clean u q x a) :
    Slope (fun n => Packet.gain q (bg u q) (x n)) (a/2) := by
  simpa only [defect, sub_sub_cancel, sub_zero] using h.size.clock.sub h.debit

theorem gain_join (hu : Function.Surjective u)
    (hx : Slope (fun n => gain q (bg u q) (x n)) a)
    (hy : Slope (fun n => gain q (bg u q) (y n)) b)
    (hl : Slope (fun n => loss q (x n) (y n)) 0) :
    Slope (fun n => gain q (bg u q) (x n ++ y n)) (a+b) := by
  let f := phaseFee (p := p) q
  have h₁ := ((hx.add hy).sub hl).sub (Slope.const f)
  have h₂ := ((hx.add hy).sub hl).add (Slope.const f)
  rw [sub_zero, sub_zero] at h₁
  rw [sub_zero, add_zero] at h₂
  apply h₁.squeeze h₂ <;> apply Eventually.of_forall <;> intro n <;> unfold f <;>
    linarith only [abs_le.mp (gain_loss u q hu (x n) (y n))]

theorem loss_small (q : DeletionRate) (h : Size x 0) (y : ℕ → Word) :
    Slope (fun n => loss q (x n) (y n)) 0 := by
  have h₁ := h.clock.add (Slope.const toll)
  rw [zero_div, add_zero] at h₁
  apply (Slope.const 0).squeeze h₁ (Eventually.of_forall fun _ => loss_nn ..)
  exact Eventually.of_forall fun _ => (loss_clock ..).trans (add_le_add (min_le_left ..) le_rfl)

namespace Zone
variable (A : Zone u v q)

theorem guard_clean : Clean u q A.guard (18*A.r) :=
  Clean.power A.hu q (by have := A.hr; positivity) A.pN

theorem high_gain (w : Word) :
    Slope (fun n => gain q (bg u q) (w ++ power v n)) (-(12*A.r)) := by
  have hv := (Clean.power A.hv q (j := id) le_rfl Pace.index).gain
  have e (x) : gain q (bg v q) x - E q x (drift u v q) = gain q (bg u q) x := by
    unfold gain drift llr
    simp only [sub_eq_add_neg, E_add, E_neg]
    ring
  have h := hv.sub A.limit
  simp only [e, id, zero_div, zero_sub] at h
  simpa only [zero_add] using gain_join A.hu (Slope.const (gain q (bg u q) w)) h
    (loss_small q (Size.fixed w) _)

end Zone
end Clocks

section Trimming

variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}

theorem E_on (q : DeletionRate) (w : Word) {f : Word → ℝ} {c : ℝ}
    (hf : ∀ y, y.length ≤ w.length → f y ≤ c) : E q w f ≤ c := by
  rw [← mean_emit]
  exact (mean_mono_on (isLaw_emit ..) fun y hy => hf y (length_emit q hy)).trans_eq
    (mean_const (isLaw_emit ..) _)

theorem E_sandwich (q : DeletionRate) (l x r : Word) {f : Word → ℝ} {c : ℝ}
    (hf : ∀ a b : Word, a.length ≤ l.length → b.length ≤ r.length →
      E q x (fun y => f (a ++ y ++ b)) ≤ c) : E q (l++x++r) f ≤ c := by
  rw [E_append, E_append]
  apply E_on
  intro a ha
  have e : E q x (fun y => E q r (fun b => f (a++y++b))) =
      E q r (fun b => E q x (fun y => f (a++y++b))) := by
    simp only [E, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [e]
  exact E_on q _ fun b hb => hf a b ha hb

theorem move_ends {f : Word → ℝ} {L : ℝ} (hl : 0 ≤ L) (hf : Alignment.Lip L f)
    {l r : Word} {B : ℕ} (h : l.length + r.length ≤ B) (y : Word) :
    |f (l ++ y ++ r) - f y| ≤ L * B := by
  refine (abs_sub_le _ (f (l++y)) _).trans
    ((add_le_add (hf.finish _ _) (hf.start _ _)).trans ?_)
  rw [← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hl

theorem atom_period (u : Fin p → Bool) (q : DeletionRate) (n : ℕ) (y : Word) :
    atom (emit q (power u n)) y ≤ (q.d^p)⁻¹ * bg u q y := by
  rw [le_inv_mul_iff₀ (pow_pos q.pos _)]
  apply le_trans _ (prefix_U u q n y)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q.pos.le _)
  rw [atom_eq]
  apply mean_mono (isLaw_U ..)
  intro z
  by_cases he : z = y
  · simp [he, prefixHit]
  · simp only [he, ite_false, prefixHit]; split <;> norm_num

theorem padded_period (hu : Function.Surjective u) (q : DeletionRate) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r : Word), l.length + r.length ≤ B → ∀ n y,
      atom (emit q (l ++ power u n ++ r)) y ≤ C * bg u q y := by
  let L := 4 * phaseFee (p := p) q - log (q.d^p*q.s)
  have hL : 0 ≤ L := (abs_nonneg _).trans (cost_lip u q hu [] [] true)
  have hp := pow_pos q.pos p
  refine ⟨(q.d^p)⁻¹ * exp (L*B), by positivity, fun l r hr n y => ?_⟩
  rw [atom_eq, mean_emit]
  apply E_sandwich
  intro a b ha hb
  by_cases he : ∃ t : Word, a ++ t ++ b = y
  · obtain ⟨t,rfl⟩ := he
    have hm := move_ends hL (cost_lip u q hu) (l := a) (r := b)
      ((Nat.add_le_add ha hb).trans hr) t
    have hh : bg u q t ≤ exp (L*B) * bg u q (a++t++b) := by
      rw [← log_le_log_iff (positive u q hu _) (mul_pos (exp_pos _) (positive u q hu _)),
        log_mul (exp_pos _).ne' (positive u q hu _).ne', log_exp]
      unfold cost at hm
      linarith only [(abs_le.mp hm).2]
    simp only [List.append_cancel_right_eq, List.append_cancel_left_eq]
    rw [← mean_emit, ← atom_eq, mul_assoc]
    exact (atom_period ..).trans (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hp).le)
  · push Not at he
    simp only [he, ite_false, E_const]
    exact mul_nonneg (by positivity) ((bg u q).nonneg _)

theorem cover_trim {P : Signed} (hp : IsLaw P) (Q : StationaryLaw)
    {T e : ℝ} (hT : 0 ≤ T) (good : Word → Prop)
    (he : mean (fun y => flag (¬good y)) P ≤ e)
    (hg : ∀ y, good y → atom P y ≤ T*Q y) : Covered P Q T e := by
  intro f hf hf'
  apply le_trans _ (add_le_add he le_rfl)
  rw [mean_range, mean_range, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have h₀ := atom_nonneg hp y
  by_cases hy : good y
  · simpa only [flag, not_not, hy, not_true, ite_false, mul_zero, zero_add, mul_assoc] using
      mul_le_mul_of_nonneg_right (hg y hy) (hf y)
  · rw [flag, ite_eq_left hy, mul_one]
    exact (mul_le_of_le_one_right h₀ (hf' y)).trans
      (le_add_of_nonneg_right (mul_nonneg hT (mul_nonneg (Q.nonneg _) (hf _))))

namespace Zone
variable (A : Zone u v q)

def good (B : ℝ) (n : ℕ) (y : Word) :=
  |drift u v q y - 12*A.r*n| ≤ A.r*n + B

theorem trim (B : ℕ) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (l r : Word), l.length + r.length ≤ B →
      E q (l ++ power v n ++ r) (fun y => flag (¬ A.good D n y)) ≤ 2*exp (-A.d*n) := by
  obtain ⟨L,hl,hf⟩ := drift_lip u v q A.hu A.hv
  refine ⟨L*B, ?_⟩
  filter_upwards [A.tails] with n hn
  intro l r hr
  apply E_sandwich
  intro a b ha hb
  apply le_trans _ hn
  refine E_mono q _ fun y => ?_
  unfold flag
  split
  · rename_i he
    rw [ite_eq_left (fun h => he ?_)]
    refine (abs_sub_le _ (drift u v q y) _).trans ?_
    rw [add_comm (A.r*_)]
    exact add_le_add (move_ends hl.le hf ((Nat.add_le_add ha hb).trans hr) y) h
  · split <;> norm_num

include A in
theorem ratio (y : Word) : bg v q y = exp (drift u v q y) * bg u q y := by
  rw [drift, llr, cost, cost, neg_sub_neg, exp_sub, exp_log (positive v q A.hv _),
    exp_log (positive u q A.hu _), div_mul_cancel₀ _ (positive u q A.hu _).ne']

theorem cover (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (l r : Word), l.length + r.length ≤ B →
      ∀ w ∈ ({v,u} : Finset (Fin p → Bool)),
      Covered (emit q (l ++ power w n ++ r)) (bg u q) (C*exp (13*A.r*n)) (2*exp (-A.d*n)) := by
  obtain ⟨D,hd⟩ := A.trim B
  obtain ⟨C,hc,h⟩ := padded_period A.hv q B
  obtain ⟨C',hc',h'⟩ := padded_period A.hu q B
  refine ⟨max (C*exp D) C', lt_max_of_lt_right hc', ?_⟩
  filter_upwards [hd] with n hn
  intro l r hr w hw
  have hc₀ : 0 < max (C*exp D) C' := hc'.trans_le (le_max_right ..)
  rcases mem_insert.mp hw with hw|hw
  · rw [hw]
    apply cover_trim (isLaw_emit ..) _ (by positivity) (A.good D n)
    · rw [mean_emit]; exact hn l r hr
    intro y hy
    have he : drift u v q y ≤ D + 13*A.r*n := by
      linarith only [(abs_le.mp hy).2]
    refine (h l r hr n y).trans ?_
    rw [A.ratio y, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ((bg u q).nonneg _)
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hc.le).trans ?_
    rw [exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le
  · rw [mem_singleton.mp hw]
    apply cover_trim (isLaw_emit ..) _ (by positivity) (fun _ => True)
    · simp only [not_true, flag, ite_false, mean_const (isLaw_emit ..)]
      positivity
    intro y _
    apply (h' l r hr n y).trans
    have := A.hr
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans
      (le_mul_of_one_le_right hc₀.le (one_le_exp_iff.mpr (by positivity)))) ((bg u q).nonneg _)

open scoped Classical

def goodSet (D : ℝ) (k n : ℕ) := (gaps (k+1)).filter (A.good D n)

theorem goodSet_mass (D : ℝ) (k n : ℕ) :
    (∑ y ∈ A.goodSet D k n, bg u q y) ≤ (k+1:ℝ) * exp (D-11*A.r*n) := by
  let c := exp (D-11*A.r*n)
  calc
    _ ≤ ∑ y ∈ A.goodSet D k n, bg v q y * c := by
      apply sum_le_sum
      intro y hy
      have he := (abs_le.mp (mem_filter.mp hy).2).1
      unfold c
      rw [A.ratio y, mul_comm _ (bg u q y), mul_assoc, ← exp_add]
      exact le_mul_of_one_le_right ((bg u q).nonneg _) (one_le_exp_iff.mpr (by linarith))
    _ ≤ ∑ y ∈ gaps (k+1), bg v q y * c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ =>
        mul_nonneg ((bg v q).nonneg _) (exp_pos _).le
    _ = _ := by simp [← sum_mul, sum_gaps, StationaryLaw.total, c]

theorem linear_pace (B : ℕ) :
    Pace (fun n : ℕ => ((B+p*n:ℕ):ℝ)+1) 0 := by
  have h := (Pace.const (by positivity : 0 < (B:ℝ)+1)).add
    (Pace.index.left (Nat.cast_pos.mpr (NeZero.pos p)))
  simp only [max_self] at h
  simpa only [Nat.cast_add, Nat.cast_mul, add_assoc, add_comm, add_left_comm] using h

theorem scan_decay (D : ℝ) (B : ℕ) :
    Tendsto (fun n => E q (power u (A.rad n))
      (fun y => flag (occurs (A.goodSet D (B+p*n) n) y))) atTop (𝓝 0) := by
  have hp := pow_pos q.pos p
  have hr := A.hr
  have h₁ := (A.prad.left (Nat.cast_pos.mpr (NeZero.pos p))).succ (by positivity)
  have h₂ := (linear_pace (p := p) B).mul ((Pace.exponential (-(11*A.r))).left (exp_pos D))
  have h := ((h₁.mul h₂).left (inv_pos.mpr hp)).decays (by linarith)
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun _ => by
      rw [← mean_emit]; exact mean_nn (isLaw_emit ..) fun _ => flag_nn _
  refine Eventually.of_forall fun n => ?_
  rw [le_inv_mul_iff₀ hp]
  apply (scan_bound u q _ _).trans
  refine mul_le_mul_of_nonneg_left ((A.goodSet_mass ..).trans_eq ?_) (by positivity)
  rw [sub_eq_add_neg, ← neg_mul, exp_add]

theorem miss_decay (w : Word) :
    ∃ D : ℝ, Tendsto (fun n => missCost q (A.goodSet D (w.length+p*n) n)
      (w ++ power v n)) atTop (𝓝 0) := by
  obtain ⟨D,hd⟩ := A.trim w.length
  have h := ((Pace.exponential (-A.d)).left zero_lt_two).decays (neg_lt_zero.mpr A.hd)
  refine ⟨D, squeeze_zero' ?_ ?_ h⟩
  · exact Eventually.of_forall fun _ => by
      rw [missCost, ← mean_emit]; exact mean_nn (isLaw_emit ..) fun _ => flag_nn _
  filter_upwards [hd] with n hn
  have hw := hn w [] (by simp)
  rw [List.append_nil] at hw
  apply le_trans _ hw
  rw [missCost, ← mean_emit, ← mean_emit]
  apply mean_mono_on (isLaw_emit ..)
  intro y hy
  have hl := length_emit q hy
  rw [List.length_append, power_length] at hl
  simp only [goodSet, mem_filter, mem_gaps, Nat.lt_succ_of_le hl, true_and, le_refl]

/-- The pure tail is longer than the global count fluctuation, but
shorter than the inverse false-positive mass of a high island. -/
theorem visible {a : ℝ} {j : ℕ → ℕ} (x : ℕ → Word) (w : Word) (y : ℕ → Word)
    (hj : ∀ᶠ n in atTop, A.rad n ≤ j n)
    (hs : Size (fun n => x n ++ power u (j n)) a) (ha : a ≤ 18*A.r) :
    Slope (fun n => loss q (x n ++ power u (j n)) ((w ++ power v n) ++ y n)) 0 := by
  let l n := x n ++ power u (j n)
  let t n := power u (A.rad n)
  let z n := x n ++ power u (j n-A.rad n)
  let I n := w ++ power v n
  let K n := w.length+p*n
  obtain ⟨D,hd⟩ := A.miss_decay w
  let Z n := A.goodSet D (K n) n
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hr := A.hr
  have hden : Pace (fun n => q.s*(t n).length/2) (10*A.r) := by
    simpa only [t, power_length, Nat.cast_mul, div_eq_mul_inv] using
      ((A.prad.left hp).left q.s_pos).right (by norm_num : (0:ℝ) < 2⁻¹)
  have hdev : Tendsto (fun n => 2*width (l n)*(2*exp 1)/(q.s*(t n).length/2))
      atTop (𝓝 0) :=
    ((Pace.right ((Pace.sqrt hs).left zero_lt_two) (by positivity)).div hden).decays
      (by linarith)
  have hbad := (hdev.add (A.scan_decay D w.length)).add hd
  rw [zero_add,zero_add] at hbad
  have hlog := (linear_pace (p := p) w.length).succ le_rfl
  have htop := hlog.slope.add ((Pace.slope hs).mul_vanishing hbad)
  rw [zero_add] at htop
  apply (Slope.const 0).squeeze htop (Eventually.of_forall fun _ => loss_nn ..)
  filter_upwards [hj] with n hn
  have he : l n = z n ++ t n := by
    unfold l z t power
    rw [List.append_assoc, ← copies_add, Nat.sub_add_cancel hn]
  have ht : 0 < (t n).length := by
    rw [show (t n).length = _ from power_length ..]
    exact Nat.mul_pos (NeZero.pos _) (A.radpos _)
  have hwidth : width (z n) ≤ width (l n) := by
    rw [he, width, width, List.length_append (as := z n)]
    gcongr
    exact Nat.le_add_right _ _
  have hz : ∀ y ∈ Z n, y.length ≤ K n := fun y hy =>
    Nat.le_of_lt_succ (mem_gaps.mp (mem_filter.mp hy).1)
  let i := q.s*(z n).length + q.s*(t n).length/2
  apply (locate_loss q hz i (l n) (I n ++ y n)).trans
  apply add_le_add
  · exact le_of_eq (by unfold K; rw [add_assoc]; norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (log_nonneg (by simp))
    rw [he]
    apply (scan_missed q _ _ _ _ ht (Z n)).trans
    have hs' := q.s_pos
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [← he]; linarith) (by positivity))
        (by positivity)) le_rfl) le_rfl

end Zone
end Trimming

section Words

open MonoidAlgebra
variable {P : Signed}

def word (w : Word) : Signed := single (FreeMonoid.ofList w) 1

@[simp] theorem mean_word (w : Word) (f : Word → ℝ) : mean f (word w) = f w := by
  simp [word]

theorem word_law (w : Word) : IsLaw (word w) := by
  simp [IsLaw, word, total, variation_single]

theorem word_mul (x y : Word) : word x * word y = word (x++y) := by
  simp [word, FreeMonoid.ofList_append]

theorem channel_word (q : DeletionRate) (x : Word) :
    channel q (word x) = emit q x := by rw [word, channel_single, one_smul]

def draw (S : Finset ℕ) (f : ℕ → Word) := (S.card:ℝ)⁻¹ • ∑ i ∈ S, word (f i)

theorem draw_law {S : Finset ℕ} (hs : S.Nonempty) (f : ℕ → Word) : IsLaw (draw S f) := by
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h (w) := word_law w
  constructor
  · simp only [draw, map_smul, map_sum, (h _).1, sum_const, nsmul_eq_mul,
      mul_one, smul_eq_mul, inv_mul_cancel₀ hc.ne']
  · apply (variation_smul ..).trans
    rw [abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    apply (variation_sum ..).trans
    simpa using sum_le_sum (s := S) (fun i _ => (h (f i)).2)

theorem mean_draw (S : Finset ℕ) (f : ℕ → Word) (g : Word → ℝ) :
    mean g (draw S f) = (S.card:ℝ)⁻¹ * ∑ i ∈ S, g (f i) := by
  simp [draw]

theorem draw_bound {S : Finset ℕ} (hs : S.Nonempty) (f : ℕ → Word)
    {g : Word → ℝ} {c : ℝ} (h : ∀ i ∈ S, g (f i) ≤ c) : mean g (draw S f) ≤ c := by
  rw [mean_draw, inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hs))]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem word_hit {x : Word} (hp : IsLaw P) (hx : 0 < atom P x)
    {G : Word → Prop} (he : mean (fun w => flag (¬ G w)) P ≤ 0) : G x := by
  by_contra hn
  have h := (partial_mean hp {x} (fun w => flag_nn (¬ G w))).trans he
  simp [flag,hn,not_le.mpr hx] at h

theorem atom_pos {x : Word} (hp : IsLaw P) (hx : x ∈ rangeOf P) : 0 < atom P x :=
  (atom_nonneg hp _).lt_of_ne (atom_range.mp hx).symm

theorem to_bits {t : ℕ} (hp : IsLaw P) (hl : ∀ x, 0 < atom P x → x.length = t) :
    ∃ V : Law (BitWord t), raw V = P ∧ ∀ w, V.mass w = atom P (List.ofFn w) := by
  have h (f : Word → ℝ) :
      ∑ w : BitWord t, atom P (List.ofFn w) * f (List.ofFn w) = mean f P := by
    rw [sum_words_fn _ (fun y => atom P y * f y), mean_range]
    exact (sum_subset (fun x hx => mem_words.mpr (hl _ (atom_pos hp hx)))
      fun x _ hx => by rw [not_ne_iff.mp (mt atom_range.mpr hx), zero_mul]).symm
  let V : Law (BitWord t) := {
    mass := fun w => atom P (List.ofFn w)
    nonneg := fun _ => atom_nonneg hp _
    total := by simpa only [mul_one, mean_const hp] using h (fun _ => 1) }
  refine ⟨V, ?_, fun _ => rfl⟩
  have he (x) : atom (raw V) x = atom P x := by
    rw [atom_eq, atom_eq P, raw, mean_encode]
    exact h (fun y => if y = x then 1 else 0)
  ext w
  exact he w.toList

theorem mean_channel (q : DeletionRate) (P : Signed) (f : Word → ℝ) :
    mean f (channel q P) = mean (fun w => E q w f) P := by
  rw [channel, MonoidAlgebra.lift_apply, Finsupp.sum, map_sum]
  exact sum_congr rfl fun w _ => by
    change mean f (_ • emit q w.toList) = _
    rw [map_smul, smul_eq_mul, mean_emit]
    rfl

theorem mean_tv {Q : Signed} {f : Word → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ∀ w, |f w| ≤ b) : |mean f P - mean f Q| ≤ 2 * TV P Q * b := by
  have h := mean_abs (P-Q) (f := fun w => b⁻¹*f w) fun w => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
    exact hf w
  rw [mean_scale, map_sub, abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb] at h
  unfold TV
  exact h.trans_eq (by ring)

end Words

structure Links where
  a : Word
  b : Word
  c : Word
  d : Word

namespace Zone

variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}
  (A : Zone u v q)

def island (h n : ℕ) (L : Links) (low : Bool) :=
  L.a ++ power v (if low then h else n) ++ L.b ++
    power u (if low then n else h) ++ L.c

def block (h n : ℕ) (L : Links) (low : Bool) (i : ℕ) :=
  power u (A.front n i) ++ island (u := u) (v := v) h n L low ++ power u (A.back n i)

def cell (h n : ℕ) (S : Finset ℕ) (L : Links) : Cell where
  high := draw S (A.block h n L false)
  low := draw S (A.block h n L true)
  connector := word L.d
  contractive := (word_law _).2

theorem cell_laws (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty) (L : Links) :
    IsLaw (A.cell h n S L).high ∧ IsLaw (A.cell h n S L).low ∧
      IsLaw (A.cell h n S L).connector :=
  ⟨draw_law hs _,draw_law hs _,word_law _⟩

theorem emit_block (h n : ℕ) {S : Finset ℕ} (hS : S ⊆ A.band n) (L : Links) (low : Bool) :
    channel q (draw S (A.block h n L low)) =
      placements (U u q (A.H n))
        (emit q (island (u := u) (v := v) h n L low) * U u q (A.H n)) (3*A.b n) S := by
  rw [draw, map_smul, map_sum, placements]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h₁ := mem_Ico.mp (hS hi)
  have e (j : ℕ) : U u q (j*A.H n) = U u q (A.H n) ^ j := by
    rw [Nat.mul_comm, U, copies_mul, emit_copies]; rfl
  rw [channel_word, block, emit_append, emit_append, hole]
  change U u q (i*A.H n) * _ * U u q ((3*A.b n-i)*A.H n) = _
  rw [e, e, mul_assoc, mul_assoc, mul_assoc, ← pow_succ',
    show 3*A.b n-(i+1)+1 = 3*A.b n-i by omega]

def saving := min (A.r/8) (A.d/2)

theorem saving_pos : 0 < A.saving := lt_min (by have := A.hr; positivity) (half_pos A.hd)

theorem hide_one {θ : ℝ} (hθ : 0 < θ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset ℕ), S ⊆ A.band n → θ*A.b n ≤ S.card →
      ∀ (x : Word), x.length ≤ B + p*n →
        (∃ (l r : Word) (w : Fin p → Bool), l.length + r.length ≤ B ∧
          w ∈ ({v,u} : Finset (Fin p → Bool)) ∧ x = l ++ power w n ++ r) →
        variation (placements (U u q (A.H n)) (emit q x * U u q (A.H n)) (3*A.b n) S -
          U u q (A.H n) ^ (3*A.b n)) ≤ exp (-A.saving*n) := by
  obtain ⟨C,hC,hc⟩ := A.cover B
  obtain ⟨L,hL,h⟩ := renewal_lower u q A.hu
  let c := (q.d^p)^2/2
  have hcp : 0 < c := by have := q.pos; unfold c; positivity
  let J (n : ℕ) := L*(B+p*n+1)
  let a (n : ℕ) := exp (-(A.r/3)*n)
  let T (n : ℕ) := C * exp (13*A.r*n)
  let e (n : ℕ) := 2*exp (-A.d*n)
  have hr := A.hr
  have hJ : Pace (fun n => (J n:ℝ)) 0 := by
    simpa only [J, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      (linear_pace (p := p) B).left (Nat.cast_pos.mpr hL)
  have ha : Pace a (-(A.r/3)) := Pace.exponential _
  have hT : Pace T (13*A.r) := (Pace.exponential _).left hC
  have he : Pace e (-A.d) := (Pace.exponential _).left zero_lt_two
  have h₁ := (hJ.left zero_lt_two).lt A.pH hr
  have hp := pow_pos q.pos p
  have h₂ := (Pace.const one_pos).lt ((A.pH.right (half_pos hp)).mul (ha.mul ha))
    (by linarith)
  have h₃ := ((he.add (hJ.mul ha)).left zero_lt_two).add ha
  have h₄ := (((hT.mul (hJ.succ le_rfl)).div (Pace.const hcp)).div ha).div (A.pb.left hθ)
  have he' := (h₃.add h₄).lt (Pace.exponential (-A.saving)) (by
    have h₅ := A.hd
    have h₆ : A.saving ≤ A.r/8 := min_le_left ..
    have h₇ : A.saving ≤ A.d/2 := min_le_right ..
    simp only [max_lt_iff]
    constructor
    · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · linarith)
  filter_upwards [hc,h₁,h₂,he'] with n hg hj hsm hfin
  rintro S hS hs x hx ⟨l,r,w,hw,hw',rfl⟩
  have hbn : 0 < θ*A.b n := mul_pos hθ (Nat.cast_pos.mpr (A.bpos _))
  have hsn := card_pos.mp (Nat.cast_pos.mp (hbn.trans_le hs))
  have hJ' : J n ≤ A.H n := Nat.cast_le (α := ℝ) |>.mp (by linarith [Nat.cast_nonneg (α := ℝ) (J n)])
  have hsm' : 1 ≤ ((A.H n:ℝ) - J n + 1) * q.d^p * a n ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_right
      (show (A.H n:ℝ)/2 ≤ (A.H n:ℝ) - J n + 1 by linarith)
      (mul_nonneg hp.le (sq_nonneg (a n)))
    linarith only [h0,hsm]
  have htl : 0 < T n := mul_pos hC (exp_pos _)
  have hal : 0 < a n := exp_pos _
  have hhide := hide_block u q hJ' hal.le hcp hsm' htl.le (isLaw_emit ..)
    (hg l r hw w hw') (fun y hy => h y (J n) (Nat.mul_le_mul_left _
      (Nat.succ_le_succ ((length_emit q (atom_pos (isLaw_emit ..) hy)).trans hx))))
  have hs' : S ⊆ range (3*A.b n) := fun i hi => mem_range.mpr
    (by have := mem_Ico.mp (hS hi); omega)
  refine (hide_positions (isLaw_U ..) ((isLaw_emit ..).mul (isLaw_U ..)) hhide hal
    (by positivity) hs' hsn).trans (le_trans ?_ hfin.le)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hbn hs)

theorem cell_tv {θ : ℝ} (hθ : 0 < θ) (h : ℕ) (L : Links) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      TV (channel q (A.cell h n S L).high) (channel q (A.cell h n S L).low) ≤
        exp (-A.saving*n) := by
  let B := L.a.length + L.b.length + L.c.length + p*h
  filter_upwards [A.hide_one hθ B] with n hn
  intro S hS hs
  let P := U u q (A.H n) ^ (3*A.b n)
  have hv (low : Bool) :
      variation (channel q (draw S (A.block h n L low)) - P) ≤ exp (-A.saving*n) := by
    rw [A.emit_block h n hS L low]
    apply hn S hS hs
    · cases low <;> simp only [island, Bool.false_eq_true, ite_false, ite_true, B,
        power_length, List.length_append] <;> omega
    · cases low
      · exact ⟨L.a,L.b ++ power u h ++ L.c,v,
          by simp only [List.length_append,power_length,B]; omega, by simp, by simp [island]⟩
      · exact ⟨L.a ++ power v h ++ L.b,L.c,u,
          by simp only [List.length_append,power_length,B]; omega, by simp, rfl⟩
  let X := channel q (draw S (A.block h n L false))
  let Y := channel q (draw S (A.block h n L true))
  have e : variation (P-Y) = variation (Y-P) := by
    have hh (a b : Signed) : variation (a-b) ≤ variation (b-a) := by
      simpa using variation_smul (-1) (b-a)
    exact le_antisymm (hh ..) (hh ..)
  change variation (X-Y)/2 ≤ _
  rw [show X-Y = (X-P)+(P-Y) by abel]
  have he := variation_add (X-P) (P-Y)
  rw [e] at he
  exact (div_le_iff₀ zero_lt_two).mpr ((he.trans (add_le_add (hv false) (hv true))).trans_eq
    (by ring))

def unitWord (h n : ℕ) (L : Links) (low : Bool) (i : ℕ) :=
  A.block h n L low i ++ L.d

def bump (low : Bool) (k : ℕ) := if low then k else k+1

/-- Test every fixed readout, counting the high islands. -/
def Every (h n : ℕ) (S : Finset ℕ) : List Links → (Word → ℕ → Prop) → Prop
  | [], P => P (A.guard n) 0
  | L::ls, P => ∀ low i, i ∈ S → Every h n S ls
      (fun x k => P (A.unitWord h n L low i ++ x) (bump low k))

def Along (h : ℕ) : List Links → ((ℕ → Word) → ℕ → Prop) → Prop
  | [], P => P A.guard 0
  | L::ls, P => ∀ low (i : ℕ → ℕ), (∀ n, i n ∈ A.band n) → Along h ls
      (fun x k => P (fun n => A.unitWord h n L low (i n) ++ x n) (bump low k))

variable {A} {h n : ℕ} {ls : List Links} {S : Finset ℕ}

theorem Every.mono {P Q : Word → ℕ → Prop} (ht : A.Every h n S ls P)
    (hp : ∀ x k, P x k → Q x k) : A.Every h n S ls Q := by
  induction ls generalizing P Q with
  | nil => exact hp _ _ ht
  | cons L ls ih =>
    rw [Every] at ht ⊢
    exact fun low i hi => ih (ht low i hi) (fun _ _ => hp _ _)

theorem Every.and {P Q : Word → ℕ → Prop} (ht : A.Every h n S ls P)
    (hg : A.Every h n S ls Q) : A.Every h n S ls (fun x k => P x k ∧ Q x k) := by
  induction ls generalizing P Q with
  | nil => exact ⟨ht,hg⟩
  | cons L ls ih =>
    rw [Every] at ht hg ⊢
    exact fun low i hi => ih (ht low i hi) (hg low i hi)

theorem Every.subset {P : Word → ℕ → Prop} {T : Finset ℕ} (ht : A.Every h n S ls P)
    (hst : T ⊆ S) : A.Every h n T ls P := by
  induction ls generalizing P with
  | nil => exact ht
  | cons L ls ih =>
    rw [Every] at ht ⊢
    exact fun low i hi => ih (ht low i (hst hi))

theorem Along.mono {P Q : (ℕ → Word) → ℕ → Prop} (ht : A.Along h ls P)
    (hp : ∀ x k, P x k → Q x k) : A.Along h ls Q := by
  induction ls generalizing P Q with
  | nil => exact hp _ _ ht
  | cons L ls ih =>
    rw [Along] at ht ⊢
    exact fun low i hi => ih (ht low i hi) (fun _ _ => hp _ _)

theorem uniform_band {P : ℕ → ℕ → Prop} (A : Zone u v q)
    (h : ∀ i : ℕ → ℕ, (∀ n, i n ∈ A.band n) → ∀ᶠ n in atTop, P n (i n)) :
    ∀ᶠ n in atTop, ∀ i ∈ A.band n, P n i := by
  classical
  have he (n) : ∃ i ∈ A.band n, P n i → ∀ j ∈ A.band n, P n j := by
    by_cases hn : ∀ j ∈ A.band n, P n j
    · exact ⟨A.b n, mem_Ico.mpr ⟨le_rfl, by have := A.bpos n; omega⟩, fun _ => hn⟩
    push Not at hn
    obtain ⟨i,hi,hnot⟩ := hn
    exact ⟨i,hi,fun hp => (hnot hp).elim⟩
  choose i hi hh using he
  exact (h i hi).mono hh

theorem Along.uniform {P : ℕ → Word → ℕ → Prop}
    (ht : A.Along h ls (fun x k => ∀ᶠ n in atTop, P n (x n) k)) :
    ∀ᶠ n in atTop, A.Every h n (A.band n) ls (P n) := by
  induction ls generalizing P with
  | nil => exact ht
  | cons L ls ih =>
    simp only [Every]
    rw [eventually_all]
    intro low
    apply A.uniform_band
    intro i hi
    rw [Along] at ht
    exact ih (P := fun n x k => P n (A.unitWord h n L low (i n) ++ x) (bump low k))
      (ht low i hi)

variable (A)

def pay (a : ℝ) (k : ℕ) := 9*A.r + k*(15*A.r/2-12*A.r) +
  if k = 0 then 0 else (a-15*A.r)/2

theorem pay_step (a : ℝ) (k : ℕ) :
    A.pay a (k+1) = a/2 + (-(12*A.r) + A.pay (15*A.r) k) := by
  simp [pay]
  ring

/-- For a nonempty high set the two outer clocks are both present.
If every sign is low they merge into one. -/
theorem fixed_pay (h : ℕ) (ls : List Links) {x : ℕ → Word} {a : ℝ}
    (hx : Clean u q x a) (ha : 15*A.r ≤ a) (ha' : a ≤ 18*A.r) :
    A.Along h ls (fun y k => Slope (fun n => gain q (bg u q) (x n ++ y n)) (A.pay a k)) := by
  have hr := A.hr
  have hr₁ : 0 ≤ 15*A.r := by positivity
  have hr₂ : 15*A.r ≤ 18*A.r := by linarith
  have h₀ := hr₁.trans ha
  induction ls generalizing x a with
  | nil =>
    rw [Along, show A.pay a 0 = max a (18*A.r)/2 by rw [max_eq_right ha']; simp [pay]; ring]
    exact (hx.append A.hu A.guard_clean).gain
  | cons L ls ih =>
    rw [Along]
    intro low i hi
    have hl := Clean.power A.hu q hr₁ (A.sides hi).1
    have hg := Clean.power A.hu q hr₁ (A.sides hi).2
    have pre := hx.append A.hu hl
    rw [max_eq_left ha] at pre
    have post := hg.append A.hu (Clean.fixed u q L.d)
    rw [max_eq_left hr₁] at post
    cases low
    · let z := L.b ++ power u h ++ L.c
      let tail (n) := z ++ (power u (A.back n (i n)) ++ L.d)
      have ht : Clean u q tail (15*A.r) := by
        simpa only [max_eq_right hr₁,tail] using (Clean.fixed u q z).append A.hu post
      have hrj := A.prad.lt (A.sides hi).1 (by linarith)
      have hj : ∀ᶠ n in atTop, A.rad n ≤ A.front n (i n) :=
        hrj.mono fun _ hn => Nat.cast_le.mp hn.le
      have he := ih ht le_rfl hr₂ hr₁
      apply he.mono
      intro y k hy
      have hw : Size (fun n => L.a ++ power v n) 0 := by
        simpa only [id, max_self] using
          (Size.fixed L.a).append (Size.power v (j := id) le_rfl Pace.index)
      have hxy := gain_join A.hu (A.high_gain L.a) hy (loss_small q hw _)
      have e := gain_join A.hu pre.gain hxy
        (A.visible x L.a (fun n => tail n ++ y n) hj pre.size ha')
      simpa only [bump, Bool.false_eq_true, ite_false, A.pay_step, unitWord, block,
        island, tail, z, List.append_assoc] using e
    · let z := L.a ++ power v h ++ L.b
      have he := (((pre.append A.hu (Clean.fixed u q z)).append A.hu
        (Clean.power A.hu q (j := id) le_rfl Pace.index)).append A.hu (Clean.fixed u q L.c)).append
          A.hu post
      simp only [max_eq_left h₀,max_eq_left ha,id] at he
      simpa only [bump, ite_true, unitWord, block, island, z, List.append_assoc] using
        ih he ha ha' h₀

theorem pay_uniform (h : ℕ) (ls : List Links) (z w : Word) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A.Every h n (A.band n) ls (fun y k =>
      |gain q (bg u q) (z ++ A.guard n ++ w ++ y) / n - A.pay (18*A.r) k| ≤ ε) := by
  have hr := A.hr
  have hx := ((Clean.fixed u q z).append A.hu A.guard_clean).append A.hu (Clean.fixed u q w)
  simp only [max_eq_right (by positivity : 0 ≤ 18*A.r), max_eq_left (by positivity : 0 ≤ 18*A.r)] at hx
  apply Along.uniform
  apply (A.fixed_pay h ls hx (by linarith) le_rfl).mono
  intro y k hy
  exact ((Metric.tendsto_nhds.mp hy) _ hε).mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le

def sample (h n : ℕ) : List Links → Word
  | [] => A.guard n
  | L::ls => A.unitWord h n L false (A.b n) ++ sample h n ls

def headWord (n : ℕ) (z w : Word) := z ++ A.guard n ++ w

def size (h n : ℕ) (ls : List Links) (z w : Word) :=
  (A.headWord n z w ++ A.sample h n ls).length

theorem same_length (h n : ℕ) (ls : List Links) {S : Finset ℕ} (hs : S ⊆ A.band n) :
    A.Every h n S ls (fun y _ => y.length = (A.sample h n ls).length) := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    rw [Every]
    intro low i hi
    apply ih.mono
    intro y _ hy
    have h₁ := mem_Ico.mp (hs hi)
    have e : i + (3*A.b n-i) = A.b n + (3*A.b n-A.b n) := by omega
    have he := congrArg (fun j => p*(j*A.H n)) e
    simp only [add_mul,mul_add] at he
    cases low <;> simp only [sample, unitWord, block, island, front, back, List.length_append,
      hy, power_length, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem sample_size (h : ℕ) (ls : List Links) :
    Size (fun n => A.sample h n ls) (18*A.r) := by
  have hr := A.hr
  have he : 0 ≤ 15*A.r := by positivity
  have h₁ : 15*A.r ≤ 18*A.r := by linarith
  have h₂ := A.sides (i := A.b) (fun n => mem_Ico.mpr
    ⟨le_rfl, by have := A.bpos n; omega⟩)
  induction ls with
  | nil => exact A.guard_clean.size
  | cons L ls ih =>
    have hi := ((((Size.fixed L.a).append (Size.power v (j := id) le_rfl Pace.index)).append
      (Size.fixed L.b)).append (Size.fixed (power u h))).append (Size.fixed L.c)
    simp only [id,max_self] at hi
    simpa only [sample,unitWord,block,island,Bool.false_eq_true,ite_false,max_eq_left he,
      max_self,max_eq_right h₁] using
      ((((Size.power u he h₂.1).append hi).append (Size.power u he h₂.2)).append
        (Size.fixed L.d)).append ih

theorem size_pace (h : ℕ) (ls : List Links) (z w : Word) :
    Pace (fun n => (A.size h n ls z w:ℝ)+1) (18*A.r) := by
  have hr := A.hr
  have he : 0 ≤ 18*A.r := by positivity
  have e := (((Size.fixed z).append A.guard_clean.size).append (Size.fixed w)).append
    (A.sample_size h ls)
  rw [max_eq_right he,max_eq_left he,max_self] at e
  exact e

def cells (h n : ℕ) (S : Finset ℕ) (ls : List Links) := ls.map (A.cell h n S)

def lane (h n : ℕ) (S : Finset ℕ) (ls : List Links) (z w : Word) (odd : Bool) :=
  word (A.headWord n z w) * ((2:ℝ) • parity (A.cells h n S ls) odd) * word (A.guard n)

theorem lane_law (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty) {ls : List Links} (hl : ls ≠ [])
    (z w : Word) (odd : Bool) : IsLaw (A.lane h n S ls z w odd) := by
  refine ((word_law _).mul (parity_isLaw (by simpa [cells] using hl) ?_ _)).mul (word_law _)
  intro c hc
  obtain ⟨L,_,rfl⟩ := List.mem_map.mp hc
  exact A.cell_laws h n hs L

private theorem lane_zero (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty)
    {ls : List Links} {f : Word → ℝ} (he : A.Every h n S ls (fun y _ => f y ≤ 0))
    (odd : Bool) :
    mean f (parity (A.cells h n S ls) odd * word (A.guard n)) ≤ 0 := by
  induction ls generalizing odd f with
  | nil =>
    cases odd
    · simpa [cells,parity] using (show f (A.guard n) ≤ 0 from he)
    · simp [cells,parity]
  | cons L ls ih =>
    rw [Every] at he
    have step (low val : Bool) :
        mean f (draw S (A.block h n L low)*word L.d*parity (A.cells h n S ls) val*
          word (A.guard n)) ≤ 0 := by
      rw [mul_assoc _ (parity ..), mean_mul, mean_mul]
      simp only [mean_word]
      apply draw_bound hs
      intro i hi
      exact ih (f := fun y => f (A.unitWord h n L low i ++ y)) (he low i hi) val
    change mean f (parity (A.cell h n S L :: A.cells h n S ls) odd * word (A.guard n)) ≤ 0
    rw [parity, smul_mul_assoc, add_mul, map_smul, smul_eq_mul, map_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos (step false odd) (step true (!odd)))

theorem lane_supported (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty)
    {ls : List Links} (hl : ls ≠ []) (z w : Word) {G : Word → Prop}
    (he : A.Every h n S ls (fun y _ => G (A.headWord n z w ++ y))) (odd : Bool)
    (x : Word) (hx : 0 < atom (A.lane h n S ls z w odd) x) : G x := by
  apply word_hit (A.lane_law h n hs hl z w odd) hx
  rw [lane, mul_assoc, mean_mul, mean_word, smul_mul_assoc, map_smul, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos zero_le_two (A.lane_zero h n hs ?_ _)
  exact he.mono fun y k hy => by simp [flag,hy]

theorem bits (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty) (hs' : S ⊆ A.band n)
    {ls : List Links} (hl : ls ≠ []) (z w : Word) (odd : Bool) :
    ∃ P : Law (BitWord (A.size h n ls z w)), raw P = A.lane h n S ls z w odd ∧
      ∀ x, P.mass x = atom (A.lane h n S ls z w odd) (List.ofFn x) := by
  apply to_bits (A.lane_law h n hs hl z w odd)
  apply A.lane_supported h n hs hl z w (G := fun x => x.length = A.size h n ls z w)
  exact (A.same_length h n ls hs').mono fun y _ hy => by simp only [size,List.length_append,hy]

end Zone

def delta : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | m+1, g => (delta m (fun k => g (k+1)) - delta m g)/2

theorem delta_affine (m : ℕ) (a b : ℝ) : delta (m+2) (fun k => a+k*b) = 0 := by
  induction m generalizing a with
  | zero => simp [delta]; ring
  | succ m ih =>
    rw [delta, ih, show (fun k : ℕ => a+((k+1:ℕ):ℝ)*b) = (fun k : ℕ => a+b+k*b) by
      funext k; push_cast; ring, ih]; norm_num

namespace Zone

variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}
  (A : Zone u v q)

theorem delta_pay (m : ℕ) :
    delta (m+2) (A.pay (18*A.r)) = -(3*A.r/2) * (-(1/2))^(m+2) := by
  induction m with
  | zero => norm_num [delta,pay]; ring
  | succ m ih =>
    have he : (fun k => A.pay (18*A.r) (k+1)) =
        (fun k : ℕ => (9*A.r + (15*A.r/2-12*A.r) + (18*A.r-15*A.r)/2) +
          k*(15*A.r/2-12*A.r)) := by
      funext k
      simp [pay]
      ring
    rw [delta, he, delta_affine, ih, pow_succ _ (m+2)]
    ring

def signedTail (h n : ℕ) (S : Finset ℕ) (ls : List Links) :=
  ((A.cells h n S ls).map Cell.factor).prod * word (A.guard n)

theorem signed_mean (h n : ℕ) {S : Finset ℕ} (hs : S.Nonempty)
    {ls : List Links} {ε : ℝ} {f : Word → ℝ} {g : ℕ → ℝ}
    (ht : A.Every h n S ls (fun y k => |f y - g k| ≤ ε)) :
    |mean f (A.signedTail h n S ls) - delta ls.length g| ≤ ε := by
  induction ls generalizing f g with
  | nil =>
    simpa [signedTail,cells,delta] using (show |f (A.guard n)-g 0| ≤ ε from ht)
  | cons L ls ih =>
    rw [Every] at ht
    have hb (low : Bool) :
        |mean f (draw S (A.block h n L low)*word L.d*A.signedTail h n S ls) -
          delta ls.length (fun k => g (bump low k))| ≤ ε := by
      let B := A.block h n L low
      let T := A.signedTail h n S ls
      let r := delta ls.length (fun k => g (bump low k))
      let F (x) := mean (fun y => f (x ++ L.d ++ y)) T
      rw [mean_mul,mean_mul]
      simp only [mean_word]
      change |mean F (draw S B) - r| ≤ ε
      rw [← mean_const (draw_law hs B) r, ← mean_sub]
      have e : |mean (fun x => F x - r) (draw S B)| ≤
          mean (fun x => |F x - r|) (draw S B) := by
        simp only [mean_apply]
        simpa only [abs_mul, abs_of_nonneg ((draw_law hs B).nonneg _)] using
          abs_sum_le_sum_abs (fun w => (draw S B).coeff w * (F w.toList - r))
            (draw S B).coeff.support
      exact e.trans (draw_bound hs B fun i hi =>
        ih (f := fun y => f (A.unitWord h n L low i ++ y)) (g := fun k => g (bump low k))
          (ht low i hi))
    have he : A.signedTail h n S (L::ls) =
        (1/2:ℝ) • ((draw S (A.block h n L false) - draw S (A.block h n L true)) *
          word L.d * A.signedTail h n S ls) := by
      simp only [signedTail,cells,List.map_cons,List.prod_cons,Cell.factor,cell,
        smul_mul_assoc,mul_assoc]
    rw [he,map_smul,smul_eq_mul,sub_mul,sub_mul,map_sub,List.length_cons,delta]
    have h₁ := abs_le.mp (hb false)
    have h₂ := abs_le.mp (hb true)
    simp only [bump,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]

theorem lanes_sub (h n : ℕ) (S : Finset ℕ) (ls : List Links) (z w : Word)
    (f : Word → ℝ) :
    mean f (A.lane h n S ls z w false) - mean f (A.lane h n S ls z w true) =
      2 * mean (fun y => f (A.headWord n z w ++ y)) (A.signedTail h n S ls) := by
  rw [← map_sub,lane,lane,← sub_mul,← mul_sub,← smul_sub,parity_difference,
    mul_assoc,mean_mul,mean_word,smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

theorem lane_tv {θ : ℝ} (hθ : 0 < θ) (h : ℕ) (ls : List Links) (z w : Word) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      TV (channel q (A.lane h n S ls z w false)) (channel q (A.lane h n S ls z w true)) ≤
        exp (-(ls.length*A.saving)*n) := by
  classical
  have he := (eventually_all_finset ls.toFinset).2 (fun L _ => A.cell_tv hθ h L)
  filter_upwards [he] with n hn
  intro S hS hs
  apply (parity_tv_channel q _ _ _ (word_law _).2 (word_law _).2).trans
  have eq : exp (-(ls.length*A.saving)*n) = exp (-A.saving*n)^ls.length := by
    rw [← exp_nat_mul]; congr 1; ring
  rw [eq]
  let f (c : Cell) := TV (channel q c.high) (channel q c.low)
  suffices ∀ l : List Cell, (∀ c ∈ l, f c ≤ exp (-A.saving*n)) →
      (l.map f).prod ≤ exp (-A.saving*n)^l.length by
    have e := this (A.cells h n S ls) (by
      intro c hc
      obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hc
      exact hn L (List.mem_toFinset.mpr hL) S hS hs)
    rw [show (A.cells h n S ls).length = ls.length by simp [cells]] at e
    exact e
  intro l
  induction l with
  | nil => simp
  | cons c l ih =>
    intro hl
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (hl _ (List.mem_cons_self ..))
      (ih fun _ hc => hl _ (List.mem_cons_of_mem _ hc))
      (List.prod_nonneg fun _ hx => by
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        exact div_nonneg (variation_nonneg _) zero_le_two) (exp_pos _).le

end Zone

theorem price_tv {p : ℕ} [NeZero p] {u : Fin p → Bool} (hu : Function.Surjective u)
    (q : DeletionRate) :
    ∃ C : ℝ, ∀ {t : ℕ} (P Q : Law (BitWord t)), gapTV q P Q * (t+1:ℝ) ≤ 1 →
      |mean (gain q (bg u q)) (raw P) - mean (gain q (bg u q)) (raw Q) -
        (bill q P - bill q Q) * log 2| ≤ C := by
  let L := 4 * phaseFee (p := p) q - log (q.d^p * q.s)
  let B := |L|+1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨2*B, ?_⟩
  intro t P Q ht
  let f (y : Word) := cost (bg u q) (y.take t)
  have hf (y) : |f y| ≤ B*(t+1:ℝ) := by
    have e := (cost_lip u q hu).start (y.take t) []
    rw [List.append_nil,show cost (bg u q) [] = 0 by simp [cost,StationaryLaw.empty],sub_zero] at e
    exact e.trans (mul_le_mul (show L ≤ B by unfold B; linarith [le_abs_self L])
      ((Nat.cast_le.mpr (List.length_take_le t y)).trans (by linarith))
      (Nat.cast_nonneg _) hb.le)
  have eq (R : Law (BitWord t)) :
      mean (gain q (bg u q)) (raw R) = bill q R * log 2 - mean f (channel q (raw R)) := by
    rw [mean_channel,raw,mean_encode,mean_encode,bill,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have e : E q (List.ofFn x) f = E q (List.ofFn x) (cost (bg u q)) := by
      apply sum_congr rfl
      intro y _
      have hy : y.val.length ≤ t := by simpa using y.property
      simp only [f,List.take_of_length_le hy]
    rw [e,gain,mul_assoc,noise,div_mul_cancel₀ _ log_two.ne',mul_sub]
    rfl
  rw [eq,eq,show ∀ a b c d : ℝ, a*log 2-b-(c*log 2-d)-(a-c)*log 2 = d-b by
    intros; ring,abs_sub_comm]
  apply (mean_tv (by positivity) hf).trans
  unfold gapTV at ht
  linarith only [mul_le_mul_of_nonneg_left ht hb.le]

namespace Zone

variable {p : ℕ} [NeZero p] {u v : Fin p → Bool} {q : DeletionRate}
  (A : Zone u v q)

def Strong (m : ℕ) : Prop :=
  18*A.r < m*A.saving ∧ delta m (A.pay (18*A.r)) < 0

theorem strong : ∃ m, 0 < m ∧ A.Strong m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (18*A.r/A.saving)
  rw [div_lt_iff₀ A.saving_pos] at hk
  refine ⟨2*k+2, by omega, hk.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) A.saving_pos.le), ?_⟩
  rw [delta_pay, pow_add, pow_mul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by have := A.hr; positivity))
    (mul_pos (pow_pos (by norm_num) _) (by norm_num))

theorem cheap {ls : List Links} (hm : A.Strong ls.length) (h : ℕ) (z w : Word)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      TV (channel q (A.lane h n S ls z w false)) (channel q (A.lane h n S ls z w true)) *
        (A.size h n ls z w + 1:ℝ) ≤ 1 := by
  have ht := ((Pace.exponential (-(ls.length*A.saving))).mul (A.size_pace h ls z w)).lt
    (Pace.const one_pos) (by linarith only [hm.1])
  filter_upwards [A.lane_tv hθ h ls z w,ht] with n hn he
  exact fun S hS hs => (mul_le_mul_of_nonneg_right (hn S hS hs) (by positivity)).trans he.le

/-- The signs are conditioned on the number of lows. The exceptional
single-clock term is in the even class. Bills are in bits, not nats. -/
theorem contrast {ls : List Links} (hm : A.Strong ls.length) (h : ℕ) (z w : Word)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      ∃ P Q : Law (BitWord (A.size h n ls z w)),
        (∀ G : Word → Prop, A.Every h n S ls (fun y _ => G (A.headWord n z w ++ y)) →
          (∀ x, 0 < P.mass x → G (List.ofFn x)) ∧ (∀ x, 0 < Q.mass x → G (List.ofFn x))) ∧
        gapTV q P Q * (A.size h n ls z w + 1:ℝ) ≤ 1 ∧
        c*n-C ≤ bill q Q - bill q P := by
  have hl : ls ≠ [] := by
    intro he
    have h' := hm.1
    rw [he,List.length_nil,Nat.cast_zero,zero_mul] at h'
    linarith [A.hr]
  let a := -delta ls.length (A.pay (18*A.r))
  have ha : 0 < a := neg_pos.mpr hm.2
  obtain ⟨C,hC⟩ := price_tv A.hu q
  refine ⟨a/log 2,C/log 2,div_pos ha log_two,?_⟩
  filter_upwards [A.cheap hm h z w hθ,A.pay_uniform h ls z w (half_pos ha),
    eventually_gt_atTop 0] with n hn ht hn'
  intro S hS hs
  have hsn := card_pos.mp (Nat.cast_pos.mp ((mul_pos hθ
    (Nat.cast_pos.mpr (A.bpos _))).trans_le hs))
  obtain ⟨P,hP,hp⟩ := A.bits h n hsn hS hl z w false
  obtain ⟨Q,hQ,hq⟩ := A.bits h n hsn hS hl z w true
  have hd : gapTV q P Q * (A.size h n ls z w+1:ℝ) ≤ 1 := by
    rw [gapTV,hP,hQ]; exact hn S hS hs
  refine ⟨P,Q,fun G hG => ⟨fun x hx => A.lane_supported h n hsn hl z w hG false _
    ((hp x) ▸ hx),fun x hx => A.lane_supported h n hsn hl z w hG true _ ((hq x) ▸ hx)⟩,hd,?_⟩
  let f (x) := gain q (bg u q) x
  have h₁ := (le_abs_self _).trans (A.signed_mean h n hsn
    (f := fun y => (n:ℝ)⁻¹ * f (A.headWord n z w ++ y)) (g := A.pay (18*A.r))
    (ε := a/2) (by simpa only [div_eq_inv_mul,headWord,f] using ht.subset hS))
  rw [mean_scale,sub_le_iff_le_add,inv_mul_le_iff₀ (Nat.cast_pos.mpr hn')] at h₁
  have h₂ := (abs_le.mp (hC P Q hd)).1
  rw [hP,hQ,A.lanes_sub] at h₂
  rw [div_mul_eq_mul_div,← sub_div,div_le_iff₀ log_two]
  dsimp only [a,f] at h₁ ⊢
  linarith only [h₁,h₂]

theorem contrast_log {ls : List Links} (hm : A.Strong ls.length) (h : ℕ) (z w : Word)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      ∃ P Q : Law (BitWord (A.size h n ls z w)),
        (∀ G : Word → Prop, A.Every h n S ls (fun y _ => G (A.headWord n z w ++ y)) →
          (∀ x, 0 < P.mass x → G (List.ofFn x)) ∧ (∀ x, 0 < Q.mass x → G (List.ofFn x))) ∧
        gapTV q P Q * (A.size h n ls z w + 1:ℝ) ≤ 1 ∧
        c * lg (A.N n) - C ≤ bill q Q - bill q P := by
  obtain ⟨c,C,hc,hp⟩ := A.contrast hm h z w hθ
  have hr : 0 < 19*A.r := by linarith [A.hr]
  have ht := A.pN.slope.lt (Slope.line (19*A.r)) (by linarith [A.hr])
  refine ⟨c/(19*A.r)*log 2,C,mul_pos (div_pos hc hr) log_two,?_⟩
  filter_upwards [hp,ht] with n hn he
  intro S hS hs
  obtain ⟨P,Q,hsupp,h₁,h₂⟩ := hn S hS hs
  refine ⟨P,Q,hsupp,h₁,le_trans (sub_le_sub ?_ le_rfl) h₂⟩
  rw [lg,mul_assoc,← mul_div_assoc,mul_comm (log 2),mul_div_cancel_right₀ _ log_two.ne']
  exact (mul_le_mul_of_nonneg_left he.le (div_pos hc hr).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'])

end Zone

end
end DeletionCapacity.Structural.Packet
