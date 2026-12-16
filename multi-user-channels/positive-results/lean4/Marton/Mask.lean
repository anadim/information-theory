import Marton.Word
import Mathlib.Algebra.Order.Ring.GeomSum

/-! Discrete partial disclosure. Give every site an independent uniform
colour, and reveal one colour at a time. The residual at the end of a
step is bounded by its backwards difference, including at retained sites:
the observation used in the residual has fresh noise. -/

noncomputable section
open Finset
namespace Marton
open Sig
namespace Mask
variable {Ω : Type} [Fintype Ω] {m n : ℕ}

def view (Y : Fin n → Sig Ω) (s : Fin n → Prop) : Sig Ω := by
  classical exact word (fun i => if s i then Y i else nil _)

omit [Fintype Ω] in
theorem head (Y : Fin (n+1) → Sig Ω) (s : Fin (n+1) → Prop) [Decidable (s 0)] :
    view Y s = (if s 0 then Y 0 else nil _) ⋈ view (Fin.tail Y) (Fin.tail s) := by
  unfold view
  rw [word]
  congr 1
  split <;> simp [*]

theorem mono (Y : Fin n → Sig Ω) (s t : Fin n → Prop) (h : ∀ i, s i → t i)
    (A : Sig Ω) (p : Dist Ω) : (view Y t).av A.I p ≤ (view Y s).av A.I p := by
  classical
  induction n generalizing p with
  | zero => simp [view,word]
  | succ n ih =>
    rw [head, head Y s,prod_av,prod_av]
    have e := ih (Fin.tail Y) (Fin.tail s) (Fin.tail t) (fun i => h i.succ)
    split
    · split
      · exact av_mono _ e p
      · rw [nil_av]; exact (av_av_le _ _ _ _).trans (e p)
    · rename_i a
      rw [ite_eq_right (mt (h 0) a),nil_av,nil_av]; exact e _

def showUp (Y : Fin n → Sig Ω) (l : Fin n → Fin m) (k : ℕ) :=
  view Y fun i => (l i).val < k

theorem zero (Y : Fin n → Sig Ω) (l : Fin n → Fin m) (p : Dist Ω) :
    (showUp Y l 0).I p = 0 := by
  induction n with
  | zero => simp [showUp,view,word]
  | succ n ih =>
    unfold showUp
    rw [head,ite_eq_right (Nat.not_lt_zero _),chain,nil_I,nil_av,zero_add]
    exact ih (Fin.tail Y) (Fin.tail l)

omit [Fintype Ω] in
theorem full (Y : Fin n → Sig Ω) (l : Fin n → Fin m) : showUp Y l m = word Y := by
  unfold showUp view
  congr 1
  funext i
  exact ite_eq_left (l i).isLt

def except (Y : Fin n → Sig Ω) (l : Fin n → Fin m) (k : ℕ) (i : Fin n) :=
  view Y fun j => j ≠ i ∧ (l j).val < k+1

def gain (Y : Fin n → Sig Ω) (l : Fin n → Fin m) (k : ℕ) (i : Fin n) (p : Dist Ω) :=
  if (l i).val = k then (except Y l k i).av (Y i).I p else 0

theorem step (Y : Fin n → Sig Ω) (l : Fin n → Fin m) (k : ℕ) (p : Dist Ω) :
    (showUp Y l k).I p + (∑ i, gain Y l k i p) ≤ (showUp Y l (k+1)).I p := by
  induction n generalizing p with
  | zero => simp [showUp,view,word]
  | succ n ih =>
    let T := Fin.tail Y
    let b := Fin.tail l
    let A := if (l 0).val < k then Y 0 else nil _
    let B := if (l 0).val < k+1 then Y 0 else nil _
    let S := showUp T b k
    let R := showUp T b (k+1)
    have old : showUp Y l k = A ⋈ S := head _ _
    have new : showUp Y l (k+1) = B ⋈ R := head _ _
    have f (i : Fin n) : gain Y l k i.succ p = B.av (gain T b k i) p := by
      have skip : except Y l k i.succ = B ⋈ except T b k i := by
        unfold except
        rw [head]
        simp only [ne_eq, (Fin.succ_ne_zero i).symm, not_false_eq_true, true_and, Fin.tail_def,
          Fin.succ_inj, B, T, b]
      change (if (b i).val = k then (except Y l k i.succ).av (T i).I p else 0) = _
      rw [skip,prod_av]
      by_cases he : (b i).val = k
      · simp only [he,↓reduceIte,show gain T b k i = (except T b k i).av (T i).I from
          funext fun q => ite_eq_left he]
      · rw [ite_eq_right he,show gain T b k i = fun _ => 0 from funext fun q => ite_eq_right he,
          av_const]
    rw [old, new, Fin.sum_univ_succ]
    simp_rw [f]
    rw [← av_sum B (gain T b k)]
    have u := B.av_mono (ih T b) p
    rw [av_add] at u
    change B.av S.I p + _ ≤ B.av R.I p at u
    by_cases he : (l 0).val = k
    · have a : A = nil _ := ite_eq_right (by omega)
      have g : B = Y 0 := ite_eq_left (by omega)
      have v := ih T b p
      change S.I p + _ ≤ R.I p at v
      have e : gain Y l k 0 p ≤ R.av (Y 0).I p := by
        have skip : except Y l k 0 = nil Ω ⋈ R := by
          unfold except
          rw [head]
          simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte, Fin.tail_def, Fin.succ_ne_zero,
            not_false_eq_true,true_and,R,showUp,T,b]
        rw [gain,ite_eq_left he,skip,prod_av,nil_av]
      have d : B.av (fun q => ∑ i, gain T b k i q) p ≤ ∑ i, gain T b k i p := by
        rw [av_sum]
        apply sum_le_sum; intro i _
        by_cases hi : (b i).val = k
        · rw [show gain T b k i = (except T b k i).av (T i).I from funext fun q => ite_eq_left hi]
          exact av_av_le _ _ _ _
        · rw [show gain T b k i = fun _ => 0 from funext fun q => ite_eq_right hi,av_const]
      rw [a,chain,nil_I,nil_av,prod_I_comm B R,chain]
      rw [g] at d ⊢
      linarith only [d,v,e]
    · have eq : A = B := by unfold A B; split_ifs <;> first | rfl | omega
      rw [eq, chain, chain, gain, ite_eq_right he]
      linarith only [u]

private theorem force_sum (i : Fin n) (k : Fin m) (f g : (Fin n → Fin m) → ℝ)
    (h : ∀ l, f l ≤ g (Function.update l i k)) :
    (∑ l, f l) ≤ m * ∑ l, if l i = k then g l else 0 := by
  let e := Equiv.piSplitAt i (fun _ => Fin m)
  rw [← Equiv.sum_comp e.symm f, ← Equiv.sum_comp e.symm (fun l => if l i = k then g l else 0)]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have a (j : Fin m) (z : {j : Fin n // j ≠ i} → Fin m) : e.symm (j,z) i = j := by
    simp [e,Equiv.piSplitAt_symm_apply]
  simp only [a, ← ite_sum_zero]
  rw [Fintype.sum_ite_eq',show ∀ a : ℝ, m * a = ∑ _ : Fin m, a by intro a; simp]
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro z _
  have eq : Function.update (e.symm (j,z)) i k = e.symm (k,z) := by
    funext t; by_cases ht : t=i
    · subst t; rw [Function.update_self,a]
    · simp [e,Equiv.piSplitAt_symm_apply,ht]
  simpa only [eq] using h (e.symm (j,z))

theorem mean_step (Y : Fin n → Sig Ω) (k : ℕ) (hk : k < m) (p : Dist Ω) (M : Sig Ω) :
    (∑ l : Fin n → Fin m, M.av ((showUp Y l (k+1)).av (bank Y)) p) ≤
      m * ((∑ l : Fin n → Fin m, M.av (showUp Y l (k+1)).I p) -
        ∑ l : Fin n → Fin m, M.av (showUp Y l k).I p) := by
  have e (l : Fin n → Fin m) :
      M.av ((showUp Y l (k+1)).av (bank Y)) p =
        ∑ i, M.av ((showUp Y l (k+1)).av (Y i).I) p := by
    rw [funext (av_bank (showUp Y l (k+1)) Y), av_sum M (fun i => (showUp Y l (k+1)).av (Y i).I)]
  have a (l : Fin n → Fin m) :
      (∑ i, M.av (gain Y l k i) p) ≤ M.av (showUp Y l (k+1)).I p - M.av (showUp Y l k).I p := by
    have H := M.av_mono (step Y l k) p
    rw [av_add,av_sum M (gain Y l k)] at H
    linarith
  simp_rw [e]
  rw [← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum (fun l _ => a l)) (Nat.cast_nonneg m))
  rw [sum_comm, sum_comm (f := fun l i => M.av (gain Y l k i) p), mul_sum]
  apply sum_le_sum; intro i _
  let b : Fin m := ⟨k,hk⟩
  have hg (l : Fin n → Fin m) : M.av (gain Y l k i) p =
      if l i = b then M.av ((except Y l k i).av (Y i).I) p else 0 := by
    by_cases h : (l i).val = k
    · rw [ite_eq_left (show l i = b from Fin.ext h),
        show gain Y l k i = (except Y l k i).av (Y i).I from funext fun q => ite_eq_left h]
    · rw [ite_eq_right (show l i ≠ b from fun he => h (congrArg Fin.val he)),
        show gain Y l k i = fun _ => 0 from funext fun q => ite_eq_right h,av_const]
  simp_rw [hg]
  apply force_sum
  intro l
  apply M.av_mono
  apply mono
  rintro t ⟨ht,u⟩
  simpa only [Function.update_of_ne ht] using u

end Mask
end Marton
