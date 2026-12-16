import Marton.Broadcast
import Marton.SevenEntropy
import Marton.Two
import Marton.Three

/-! One-letter Marton guarantees for arbitrary finite joint channel tables.
The sum and ray capacities here use vanishing probability of any error. -/

noncomputable section
namespace Marton.DMBC
variable {X : Type} [Fintype X]

section Two
variable (B : DMBC X (Fin 2))

theorem two_receiver (hp : 0 < B.capacity) :
    3/4 * B.capacity < M₁ (B.marginal 0) (B.marginal 1) := by
  rw [capacity_eq] at hp ⊢
  exact Marton.two_receiver _ hp

theorem two_witness (hp : 0 < B.capacity) :
    ∃ C : Cloud X, 3/4 * B.capacity < C.score (B.marginal 0) (B.marginal 1) := by
  by_contra! h
  apply (B.two_receiver hp).not_ge
  exact Real.sSup_le (Set.forall_mem_range.mpr h) (by positivity)

def rayCapacity (θ : ℝ) := sSup {s : ℝ | 0 ≤ s ∧ B.Achieves (path θ s)}

/-- The denominator is the operational capacity on the same ray.
Both axes are included; strictness holds for every interior share. -/
theorem weighted {θ : ℝ} (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < B.rayCapacity θ) :
    let M := Mθ (B.marginal 0) (B.marginal 1) θ
    (1 - θ*(1-θ)) * B.rayCapacity θ ≤ M ∧
      M ≤ M₁ (B.marginal 0) (B.marginal 1) ∧
      (0 < θ → θ < 1 → (1 - θ*(1-θ)) * B.rayCapacity θ < M) := by
  have e : B.rayCapacity θ = Cθ B.marginal θ := by
    simp only [rayCapacity,Cθ,achieves_iff]
  rw [e] at hp ⊢
  exact Marton.weighted _ ht hp

/-- Both coordinates of the original private rate pair are retained
simultaneously, not optimized under separate laws. -/
theorem weighted_pair {r : Fin 2 → ℝ} (h : B.Achieves r) (hs : 0 < r 0 + r 1) :
    let θ := r 0 / (r 0 + r 1)
    let f := 1 - θ*(1-θ)
    (f * r 0, f * r 1) ∈ region (B.marginal 0) (B.marginal 1) := by
  let s := r 0 + r 1
  let θ := r 0 / s
  have ht : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (h.1 0) hs.le,(div_le_one hs).mpr (le_add_of_nonneg_right (h.1 1))⟩
  have a : θ*s = r 0 := div_mul_cancel₀ _ hs.ne'
  have b : (1-θ)*s = r 1 := by rw [sub_mul,one_mul,a]; unfold s; ring
  have e : path θ s = r := by
    funext i
    fin_cases i <;> simp [path,a,b]
  have hr := (B.achieves_iff _).mp h
  rw [← e] at hr
  have hM := Marton.weighted_pair B.marginal ht hs hr
  rw [ray,mul_left_comm θ,mul_left_comm (1-θ),a,b] at hM
  exact hM

end Two

variable (B : DMBC X (Fin 3))

theorem three_receiver (hp : 0 < B.capacity) :
    11/18 * B.capacity < M₁_seven B.marginal := by
  rw [capacity_eq] at hp ⊢
  exact Marton.three_receiver _ hp

/-- A finite law with actual nonnegative split rates and redundancies
satisfying the pre-elimination covering and joint packing inequalities. -/
theorem seven_witness (hp : 0 < B.capacity) :
    ∃ (C : Seven.Law X) (R : Seven.Split), Seven.Feasible B.marginal C R ∧
      11/18 * B.capacity < R.sum := by
  have h := B.three_receiver hp
  rw [M₁_seven,Seven.sums_eq_entropy] at h
  by_contra! hn
  apply h.not_ge
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨C,R,hR,rfl⟩
  exact hn C R hR

end Marton.DMBC
