import MimoAllSNR.GaussianTails.RowCover

/-! Finite randomization for existence proofs. Both the lattice and the
product sketch need the second moment of a sum of independent errors. -/

noncomputable section

open Finset Real

namespace MimoAllSNR.GaussianTails.RowCover.Net

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] (μ : Law Ω)

def avg (f : Ω → ℝ) := ∑ x, μ.mass x * f x

theorem const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem add (f g : Ω → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem mul (a : ℝ) (f : Ω → ℝ) :
    μ.avg (fun x => a * f x) = a * μ.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem sum (f : Ω → ι → ℝ) :
    μ.avg (fun x => ∑ i, f x i) = ∑ i, μ.avg (fun x => f x i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem le_const {f : Ω → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : μ.avg f ≤ a :=
  (μ.mono h).trans_eq (μ.const a)

theorem sq (f : Ω → ℝ) : μ.avg f ^ 2 ≤ μ.avg (fun x => f x ^ 2) := by
  have h := μ.mono (f := fun _ => 0)
    (g := fun x => f x ^ 2 - (2 * μ.avg f * f x) + μ.avg f ^ 2)
    (fun x => by nlinarith only [sq_nonneg (f x - μ.avg f)])
  rw [const, add, sub, mul, const] at h
  linarith

theorem exists_le (f : Ω → ℝ) : ∃ x, f x ≤ μ.avg f := by
  have h : ∃ x, 0 < μ.mass x := by
    by_contra! hn
    exact zero_lt_one.not_ge (μ.total.symm.trans_le (sum_nonpos (fun x _ => hn x)))
  obtain ⟨x, hx⟩ := h
  by_contra! hf
  have hlt : μ.avg (fun _ => μ.avg f) < μ.avg f :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).le (μ.nonneg i))
      ⟨x, mem_univ x, mul_lt_mul_of_pos_left (hf x) hx⟩
  exact (μ.const _).not_lt hlt

variable [DecidableEq ι]

def independent (ν : ι → Law Ω) : Law (ι → Ω) where
  mass x := ∏ i, (ν i).mass (x i)
  nonneg _ := prod_nonneg fun i _ => (ν i).nonneg _
  total := by simp_rw [← Fintype.prod_sum, total, prod_const_one]

variable (ν : ι → Law Ω)

theorem product (f : ι → Ω → ℝ) :
    (independent ν).avg (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).avg (f i) := by
  simp only [avg, independent, ← prod_mul_distrib, Fintype.prod_sum]

theorem coord (i : ι) (f : Ω → ℝ) :
    (independent ν).avg (fun x => f (x i)) = (ν i).avg f := by
  have h (j : ι) : (ν j).avg (fun x => if j = i then f x else 1) =
      if j = i then (ν j).avg f else 1 := by by_cases hj : j = i <;> simp [hj, const]
  have hp := product ν (fun j x => if j = i then f x else 1)
  simp_rw [h, Fintype.prod_ite_eq'] at hp
  exact hp

theorem pair {i j : ι} (hij : i ≠ j) (f g : Ω → ℝ) :
    (independent ν).avg (fun x => f (x i) * g (x j)) = (ν i).avg f * (ν j).avg g := by
  let F := fun k x => if k = i then f x else 1
  let G := fun k x => if k = j then g x else 1
  have h (k : ι) : (ν k).avg (fun x => F k x * G k x) =
      (if k = i then (ν k).avg f else 1) * (if k = j then (ν k).avg g else 1) := by
    by_cases hi : k = i
    · subst k; simp [F, G, hij]
    by_cases hj : k = j
    · subst k; simp [F, G, Ne.symm hij]
    simp [F, G, hi, hj, const]
  have hp := product ν (fun k x => F k x * G k x)
  simp_rw [h, prod_mul_distrib] at hp
  simpa only [F, G, Fintype.prod_ite_eq'] using hp

theorem variance_sum (X : ι → Ω → ℝ) (hX : ∀ i, (ν i).avg (X i) = 0) :
    (independent ν).avg (fun x => (∑ i, X i (x i)) ^ 2) =
      ∑ i, (ν i).avg (fun x => X i x ^ 2) := by
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum, sum_eq_single i]
  · exact coord ν i (fun x => X i x * X i x)
  · intro j _ hji
    rw [pair ν hji, hX, zero_mul]
  · simp

end Law

end MimoAllSNR.GaussianTails.RowCover.Net
