import MimoAllSNR.BitFirst.AreaComparison
import MimoAllSNR.GaussianTails.QuadraticIntervals
import MimoAllSNR.GaussianTails.Shifted

/-! Uniform bit and block risk for the concrete detector. The training
and channel proofs share the interfaces in `Reduction`. Only the work
claims below need a product circuit bound. -/

open Filter MeasureTheory

namespace MimoAllSNR.AllSNR

open GaussianTails.RowCover

theorem fiberEstimate : FiberEstimate :=
  fibers quadraticIntervals matrixNets

theorem regularRadiusEstimate : RegularRadiusEstimate :=
  fiberEstimate.regular

theorem shiftedEstimate : ShiftedEstimate :=
  regularRadiusEstimate.fixed.shifted

theorem channelEstimates : ChannelEstimates :=
  shiftedEstimate.channel

/-- One dimension threshold suffices for both relative errors, uniformly
over all positive SNRs. -/
theorem all_snr : UniformRelativeRisk bounded :=
  all_snr_of_regular fixedAMP regularRadiusEstimate

/-- The branch budget is fixed by `execute`; a fast realization of exact
spectral decomposition is not inferred from this reservation bound. -/
theorem all_snr_and_work {M : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hm : Complexity.ProductBound M (9 / 4 + ε / 2)) :
    UniformRelativeRisk (fun n ρ z => (execute M n ρ z).1) ∧ WorkBounds M (11 / 4 + ε) := by
  have he : (fun n ρ z => (execute M n ρ z).1) = detector (boundedPlan bitFirst) := by
    funext n ρ z
    exact congrArg Prod.fst (execute_spec M n ρ z)
  rw [he, show (11 / 4 : ℝ) = 9 / 4 + 1 / 2 by norm_num]
  exact ⟨all_snr, work_bounds (by norm_num) hε hm⟩

/-- The matrix price is the minimum size of a certified square-product
circuit. The work statement is for the reservation; accuracy of a
spectral kernel does not bound its own running time. -/
theorem circuit_reservation {S : Family}
    (hS : ∀ n ρ, 0 < ρ → Measurable (S n ρ) ∧ SpectralComputation ρ (S n ρ))
    {w ε : ℝ} (hw : 2 ≤ w) (hε : 0 < ε) (hsub : w + 1 / 2 + ε < 3)
    (hm : Complexity.ProductBound Complexity.productSize (w + ε / 2)) :
    let run := executeWith S Complexity.productSize
    (∀ n ρ, 0 < ρ → Measurable (fun z => (run n ρ z).1)) ∧
    UniformRelativeRisk (fun n ρ z => (run n ρ z).1) ∧
    (∀ n ρ z, (run n ρ z).2 = work Complexity.productSize n ρ z) ∧
    WorkBounds Complexity.productSize (w + 1 / 2 + ε) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ρ z, ‖(run n ρ z).2‖ ≤ c * (n : ℝ) ^ 3 := by
  dsimp only
  simp only [executeWith_spec, work_eq, implies_true, true_and]
  exact ⟨fun n ρ hρ => measurable_withSpectral hρ (hS n ρ hρ).1,
    withSpectral_all_snr bitEstimates channelEstimates hS, work_bounds hw hε hm, by
      rw [← work_eq]
      exact subcubic_reservation hw hε hsub hm⟩

/-- The exact measurable spectral rule witnesses the accuracy interface.
No statistical hypothesis is needed for the risk or reservation claims. -/
theorem all_snr_subcubic_reservation {ε : ℝ} (hε : 0 < ε) (h₁ : ε < 1 / 4)
    (hm : Complexity.ProductBound Complexity.productSize (9 / 4 + ε / 2)) :
    let run := execute Complexity.productSize
    (∀ n ρ, 0 < ρ → Measurable (fun z => (run n ρ z).1)) ∧
    UniformRelativeRisk (fun n ρ z => (run n ρ z).1) ∧
    WorkBounds Complexity.productSize (11 / 4 + ε) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ρ z, ‖(run n ρ z).2‖ ≤ c * (n : ℝ) ^ 3 := by
  obtain ⟨hmeas, risk, _, bound, sub⟩ := circuit_reservation
    (S := spectralRule) (fun n ρ _ => ⟨measurable_spectralRule n ρ, spectralRule_computation n ρ⟩)
    (by norm_num : (2 : ℝ) ≤ 9 / 4) hε (by linarith) hm
  rw [show (11 / 4 : ℝ) = 9 / 4 + 1 / 2 by norm_num]
  exact ⟨hmeas, risk, bound, sub⟩

end MimoAllSNR.AllSNR
