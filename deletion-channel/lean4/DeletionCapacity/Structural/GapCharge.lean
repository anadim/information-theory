import DeletionCapacity.Structural.FlagExperiment

/-! # Coalesced gaps between selected blocks -/

namespace DeletionCapacity.Structural.Information

open BDCFormal Finset

set_option autoImplicit false
noncomputable section

variable {n b N : ℕ} {p : ℝ}

namespace Flags

private theorem bit_true : bit true = 1 := rfl
private theorem bit_false : bit false = 0 := rfl

/-- Start with `u` unselected sites. A one closes the current gap; a
terminal sentinel always closes the last, possibly empty, gap. -/
def bill (n : ℕ) (g : ℕ → ℝ) : {b : ℕ} → BitWord b → ℕ → ℝ
  | 0, _, u => g u
  | _+1, f, u =>
    if f 0 then g u + bill n g (Fin.tail f) 0 else bill n g (Fin.tail f) (u+n)

theorem bill_nonneg (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (f : BitWord b) (u : ℕ) :
    0 ≤ bill n g f u := by
  induction b generalizing u with
  | zero => exact hg _
  | succ b ih =>
    rw [bill]
    split
    · exact add_nonneg (hg _) (ih _ _)
    · exact ih _ _

theorem bill_total (f : BitWord b) (u : ℕ) :
    bill n (fun _ => 1) f u = 1 + ∑ i, bit (f i) := by
  induction b generalizing u with
  | zero => simp [bill]
  | succ b ih =>
    rw [bill, Fin.sum_univ_succ]
    cases f 0 <;> simp [ih, Fin.tail, bit_true, bit_false]

theorem bill_length (f : BitWord b) (u : ℕ) :
    bill n (fun k => k) f u = u + b*(n : ℝ) - (∑ i, bit (f i))*n := by
  induction b generalizing u with
  | zero => simp [bill]
  | succ b ih =>
    rw [bill, Fin.sum_univ_succ]
    cases f 0 <;> simp [ih, Fin.tail, bit_true, bit_false] <;> ring

def number (n k : ℕ) (f : BitWord b) (u : ℕ) := bill n (fun j => if j=k then 1 else 0) f u

theorem histogram (g : ℕ → ℝ) (f : BitWord b) (u : ℕ) (h : u+b*n ≤ N) :
    (∑ k ∈ range (N+1), number n k f u * g k) = bill n g f u := by
  unfold number
  induction b generalizing u with
  | zero =>
    simp only [bill, ite_mul, one_mul, zero_mul]
    simp [show u < N+1 by omega]
  | succ b ih =>
    rw [Nat.succ_mul] at h
    simp only [bill]
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ (by omega)
    · simp only [↓reduceIte, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
      rw [ih _ _ (by omega)]
      simp [show u < N+1 by omega]

def charge (q : DeletionRate) (k : ℕ) := k * C q + fee k

private def S (q : DeletionRate) (P : Law (BitWord N)) (j k : ℕ) := I q (segment P j k)

private theorem S_split (q : DeletionRate) (P : Law (BitWord N)) (j u v : ℕ) :
    S q P j (u+v) ≤ S q P j u + S q P (j+u) v := segment_split q P j u v

private theorem split (q : DeletionRate) (P : Law (BitWord N)) (f : BitWord b) (j u : ℕ) :
    S q P j (u+b*n) ≤ bill n (charge q) f u +
      ∑ i, bit (f i) * S q P (j+u+i.val*n) n := by
  induction b generalizing j u with
  | zero =>
    simp [bill]
    exact I_cap q (segment P j u)
  | succ b ih =>
    rw [bill, Fin.sum_univ_succ, Nat.succ_mul]
    have eq (i : Fin b) : j+u+i.succ.val*n = j+u+n+i.val*n := by
      rw [Fin.val_succ, Nat.succ_mul]; omega
    simp only [eq, Fin.val_zero, Nat.zero_mul, Nat.add_zero]
    cases f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, bit_false, zero_mul, zero_add]
      rw [show u + (b*n+n) = u+n+b*n by omega]
      simpa only [Nat.add_assoc, Fin.tail] using ih (Fin.tail f) j (u+n)
    · simp only [↓reduceIte, bit_true, one_mul]
      have h₁ := S_split q P j u (n+b*n)
      have h₂ := S_split q P (j+u) n (b*n)
      have h₃ := ih (Fin.tail f) (j+u+n) 0
      simp only [Nat.zero_add, Nat.add_zero, Fin.tail] at h₃
      rw [Nat.add_comm (b*n) n]
      have h₄ : S q P j u ≤ charge q u := I_cap q (segment P j u)
      linarith

def weights (n : ℕ) (F : Law (BitWord b)) (k : ℕ) := ∑ f, F.mass f * number n k f 0

theorem weights_nonneg (n : ℕ) (F : Law (BitWord b)) (k : ℕ) : 0 ≤ weights n F k :=
  sum_nonneg fun f _ => mul_nonneg (F.nonneg _) (bill_nonneg _ (fun j => by
    split <;> norm_num) f 0)

theorem integral (n : ℕ) (F : Law (BitWord b)) (g : ℕ → ℝ) :
    (∑ k ∈ range (b*n+1), weights n F k * g k) = ∑ f, F.mass f * bill n g f 0 := by
  simp only [weights, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, histogram g _ 0 (show 0 + b*n ≤ b*n by omega)]

theorem moments (n : ℕ) (F : Law (BitWord b)) (h : ∀ i, ∑ f, F.mass f * bit (f i) = p) :
    (∑ k ∈ range (b*n+1), weights n F k) = b*p+1 ∧
    (∑ k ∈ range (b*n+1), weights n F k * (k:ℝ)) = (b:ℝ)*n*(1-p) := by
  have he : (∑ f, F.mass f * (∑ i, bit (f i))) = b*p := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [h]
  constructor
  · have ht := integral n F (fun _ => 1)
    simp only [mul_one, bill_total, mul_add, sum_add_distrib, he, F.total] at ht
    exact ht.trans (add_comm ..)
  · rw [integral n F (fun k => (k:ℝ))]
    simp only [bill_length, Nat.cast_zero, zero_add, mul_sub, sum_sub_distrib,
      ← mul_assoc, ← sum_mul, he, F.total]
    ring

theorem marked (q : DeletionRate) (F : Law (BitWord b)) (Q : BitWord b → Law (BitWord (b*n)))
    (V : Law (BitWord n)) (h : ∀ i, ∑ f, F.mass f * bit (f i) *
      I q (segment (Q f) (i.val*n) n) ≤ p * I q V) :
    (∑ f, F.mass f * I q (Q f)) ≤
      b*p*I q V + ∑ k ∈ range (b*n+1), weights n F k * charge q k := by
  rw [integral, add_comm]
  have hs (f : BitWord b) := split (n := n) q (Q f) f 0 0
  simp only [Nat.zero_add] at hs
  simp only [S, segment_full] at hs
  refine (sum_le_sum (s := univ) (fun f _ => mul_le_mul_of_nonneg_left (hs f)
    (F.nonneg f))).trans ?_
  simp only [mul_add, sum_add_distrib, mul_sum, ← mul_assoc]
  apply add_le_add le_rfl
  rw [sum_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
    (sum_le_sum (s := univ) (fun i _ => h i))

end Flags

open Flags

theorem gap_charge (q : DeletionRate) (μ : StationaryLaw) (V : Law (BitWord n))
    (hp : 0 < p) (h : ∀ x, p * V.mass x ≤ (μ.block n).mass x) :
    GapCharge n (C q) (C q - μ.infoRate q) p (I q V) := by
  intro b _
  let A := μ.block (b*n)
  let L := fun i : Fin b => window (b*n) (i.val*n) n
  have hL (i : Fin b) : A.map (L i) = μ.block n :=
    μ.block_segment _ _ (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right n i.isLt)
  obtain ⟨F, Q, hA, hF, hm, hs⟩ := experiment q A L (μ.block n) V hL hp h
  obtain ⟨h₁, h₂⟩ := moments n F hm
  refine ⟨range (b*n+1), weights n F, fun k _ => weights_nonneg n F k, h₁, h₂, ?_⟩
  have hu : I q A ≤ b*flagBits p + ∑ f, F.mass f * I q (Q f) := by
    rw [← hA]
    have hi := (mi_mix_upper F Q (deletionChannel (b*n) q.d q.pos.le q.lt_one.le)).trans
      (add_le_add hF le_rfl)
    have e := div_le_div_of_nonneg_right hi log_two.le
    rw [add_div] at e
    simp only [I, deletionInformation, flagBits, div_eq_mul_inv, ← mul_assoc, ← sum_mul] at e ⊢
    exact e
  have hd : (b:ℝ) * n * μ.infoRate q ≤ I q A := by
    rw [← Nat.cast_mul]
    exact μ.block_lower q _
  rw [sub_sub_cancel, add_assoc]
  exact hd.trans (hu.trans (add_le_add le_rfl (marked q F Q V hs)))

theorem rare_conditioning (q : DeletionRate) (μ : StationaryLaw) (V : Law (BitWord n))
    (hp : 0 < p) (hp' : p ≤ 1) (h : ∀ x, p * V.mass x ≤ (μ.block n).mass x) :
    n*C q - n*(C q - μ.infoRate q)/p - flagBits p/p - fee (n*(1-p)/p) ≤ I q V :=
  rare_flag_of_gap_charge hp hp' (gap_charge q μ V hp h)

end
end DeletionCapacity.Structural.Information
