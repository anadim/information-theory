import MimoAllSNR.GaussianTails.Quad.Diagonal
import MimoAllSNR.GaussianTails.Quad.Flat

/-! The two zero-centered signed quadratic estimates for one Gaussian
row. In the exceptional regime the trace off the leading eigenvector
is automatically small, so the flat estimate also proves the first. -/

noncomputable section

open Filter Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover

open Scale (spike)
open Tail (Mat)
open Tail.Shifted (form)

namespace Quad

variable {n m : ℕ} {i : Fin m} {a b : X m} {w s r τ : ℝ}

private theorem exceptional_trace (H : Scales n a i w s r)
    (hn : (65536 / edge) ^ 2 ≤ n) (hs : n * s ≤ 65536) :
    |∑ j ∈ rest i, a j| ≤ edge := by
  have hd := edge_pos
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hh : 65536 ≤ edge * √n := (div_le_iff₀' hd).mp (le_sqrt_of_sq_le hn)
  have h₁ : √n * s ≤ edge := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hn₀)
    rw [mul_right_comm, Real.mul_self_sqrt hn₀.le]
    exact hs.trans hh
  have hu : (rest i).card ≤ n := (card_le_univ _).trans (by simpa using H.dim)
  have h₂ := sum_mul_sq_le_sq_mul_sq (rest i) (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h₂
  refine le_trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) H.spos.le)) h₁
  rw [mul_pow, Real.sq_sqrt hn₀.le]
  exact h₂.trans (mul_le_mul (Nat.cast_le.mpr hu) H.tail
    (sum_nonneg fun _ _ => sq_nonneg _) hn₀.le)

def totalCost := 1 + 2 * awayCost + 256 * flatCost

theorem totalCost_ge : 1 ≤ totalCost := by
  unfold totalCost
  linarith only [awayCost_pos, flatCost_pos]

theorem Scales.zero_center (H : Scales n a i w s r) (hn : (65536 / edge) ^ 2 ≤ n)
    (hb : (1 / 256) ^ 2 ≤ sqNorm b) (hτ : τ ≤ s) :
    prob a b 0 w * √(τ + w) ≤ totalCost * w ∧
      (|∑ j ∈ rest i, a j| ≤ edge → prob a b 0 w ≤ totalCost * w) := by
  obtain ⟨B, hB, hc, h⟩ := H.envelope
  have hw := H.wpos
  have hs := H.spos
  have hf := H.flat hb hB hc
  have h₁ : √(τ + w) ≤ 2 * √s := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hs.le]
    exact ⟨by positivity, by linarith only [H.width, hτ, hs]⟩
  have h₂ : prob a b 0 w * √s ≤ (awayCost + 128 * flatCost) * w := by
    rw [add_mul]
    rcases h with ha | ha
    · exact (H.away hb hB ha).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) flatCost_pos.le) hw.le))
    refine (mul_le_mul (hf (exceptional_trace H hn ha)) (root_le H.sb) (sqrt_nonneg _)
      (mul_nonneg flatCost_pos.le hw.le)).trans ?_
    linarith only [mul_pos awayCost_pos hw]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ (prob_nonneg _ _ _ _)).trans ?_
    unfold totalCost
    linarith only [h₂, hw]
  intro ht
  refine (hf ht).trans (mul_le_mul_of_nonneg_right ?_ hw.le)
  unfold totalCost
  linarith only [awayCost_pos, flatCost_pos]

private theorem scales_of_matrix {M : Mat m m} (hM : M.IsHermitian) (hm : m ≤ n)
    (hnorm : ‖M‖ ≤ 7169) (hw : exp (-(n : ℝ) ^ 6) ≤ w) (hw' : w < 1)
    (hshift : ∀ v, -(4096 * (w + (n : ℝ)⁻¹)) * ‖v‖ ^ 2 ≤ form M v)
    (hi : ∀ j, |hM.eigenvalues j| ≤ |hM.eigenvalues i|)
    (ht : 0 ≤ τ) (he : τ ^ 2 = ∑ j ∈ rest i, hM.eigenvalues j ^ 2) :
    Scales n hM.eigenvalues i w (max w τ) (max (max w τ) |hM.eigenvalues i|) := by
  have hs := eigen_norm hM
  rw [split_sq i, cut_sq, ← he] at hs
  have hb := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine ⟨hm, hw, le_max_left _ _, ?_, ?_, hi, rfl, ?_, ?_⟩
  · rw [← he]
    exact pow_le_pow_left₀ ht (le_max_right _ _) _
  · intro h
    rw [max_eq_right (lt_of_not_ge (fun h' => h.not_ge (max_le le_rfl h'))).le, he]
  · refine max_le (max_le (by linarith only [hw']) ?_) ?_
    · apply le_of_sq_le_sq _ (by norm_num)
      linarith only [hs, hb, sq_nonneg (hM.eigenvalues i)]
    apply abs_le_of_sq_le_sq _ (by norm_num)
    linarith only [hs, hb, sq_nonneg τ]
  intro j
  have hh := hshift (hM.eigenvectorBasis j)
  rwa [eigen_form hM, hM.eigenvectorBasis.norm_eq_one, one_pow, mul_one] at hh

theorem intervals (hn : (65536 / edge) ^ 2 ≤ n) : Intervals n edge totalCost := by
  intro m hm b M hb _ hM hnorm w hw hw' hshift
  let E := hM.eigenvectorBasis
  let a := hM.eigenvalues
  let y := (E.repr b).ofLp
  have hy : (1 / 256) ^ 2 ≤ sqNorm y :=
    (pow_le_pow_left₀ (by norm_num) hb 2).trans_eq (coordinate_norm E b).symm
  have hm₀ : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    subst m
    norm_num [sqNorm] at hy
  have : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |a j|) univ_nonempty
  let R := M - spike (a i) (E i).ofLp
  obtain ⟨he, ht⟩ := spike_residual hM i
  have H := scales_of_matrix (i := i) hM hm hnorm hw hw' hshift
    (fun j => hi j (mem_univ _)) (norm_nonneg R) he
  have hh := H.zero_center hn hy (le_max_right w ‖R‖)
  refine ⟨a i, (E i).ofLp, ?_⟩
  rw [diagonal_interval hM, ht]
  exact hh

end Quad

/-- The signed Gaussian interval lemma, with no statistical inputs. -/
theorem quadraticIntervals : QuadraticIntervals := by
  refine ⟨Quad.edge, Quad.totalCost, Quad.edge_pos, by norm_num [Quad.edge],
    Quad.totalCost_ge, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((65536 / Quad.edge) ^ 2))] with n hn
  exact Quad.intervals hn

end MimoAllSNR.GaussianTails.RowCover
