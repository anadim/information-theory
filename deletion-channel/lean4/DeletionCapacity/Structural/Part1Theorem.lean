import DeletionCapacity.Structural.AnalyticInputs
import DeletionCapacity.Structural.Part1Closure

/-! # Infinite memory at operational capacity for every interior deletion rate

The marker is a raw cylinder, not a marker in the trace. The empty word gives
the ordinary predictive matrix. No ergodicity or full-support assumption is made.
-/

namespace DeletionCapacity.Structural

open BDCFormal Information

set_option autoImplicit false

variable {q : DeletionRate} {μ : StationaryLaw} {z : Word}

theorem infinite_marker_rank (hμ : Optimal q μ) (hz : 0 < μ z) :
    ¬ FiniteRank (markerHankel μ z) :=
  fun ⟨r, hr⟩ => infinite_marker_rank_of_inputs (part1AnalyticInputs q) hμ hz r hr

theorem marker_minors (hμ : Optimal q μ) (hz : 0 < μ z) (n : ℕ) :
    ∃ X Y : Fin n → Word, ((markerHankel μ z).submatrix X Y).det ≠ 0 :=
  (infinite_marker_rank_of_inputs (part1AnalyticInputs q) hμ hz).minor hz n

theorem no_finite_predictive_rank (hμ : Optimal q μ) : InfiniteRank (hankel μ) :=
  no_finite_predictive_rank_of_inputs (part1AnalyticInputs q) hμ

theorem no_finite_order_markov (hμ : Optimal q μ) : ∀ k, ¬ μ.MarkovOrderLE k :=
  no_finite_markov_of_inputs (part1AnalyticInputs q) hμ

theorem no_finite_hidden_state (hμ : Optimal q μ) : ∀ S (H : HiddenMarkov S), μ ≠ H.law :=
  no_finite_hidden_state_of_inputs (part1AnalyticInputs q) hμ

theorem no_finite_run_length_markov (hμ : Optimal q μ) :
    ∀ k S, ¬ Nonempty (RunLengthMarkov μ k S) :=
  no_finite_run_markov_of_inputs (part1AnalyticInputs q) hμ

/-- Attainment and the exclusions for *every* attaining stationary law. -/
theorem part1_operational (q : DeletionRate) :
    (∃ μ : StationaryLaw, μ.infoRate q = operationalCapacity q.d q.pos.le q.lt_one.le) ∧
    ∀ μ : StationaryLaw, μ.infoRate q = operationalCapacity q.d q.pos.le q.lt_one.le →
      (∀ z, 0 < μ z → ¬ FiniteRank (markerHankel μ z)) ∧
      InfiniteRank (hankel μ) ∧ (∀ k, ¬ μ.MarkovOrderLE k) ∧
      (∀ S (H : HiddenMarkov S), μ ≠ H.law) ∧
      (∀ k S, ¬ Nonempty (RunLengthMarkov μ k S)) := by
  refine ⟨stationary_attainment q, fun μ h => ?_⟩
  have hμ := (optimal_iff_operational q μ).mpr h
  exact ⟨fun _ => infinite_marker_rank hμ, no_finite_predictive_rank hμ,
    no_finite_order_markov hμ, no_finite_hidden_state hμ, no_finite_run_length_markov hμ⟩

/-- A fixed positive marker mass and rank bound force a uniform loss in bits/raw site. -/
theorem marker_gap (q : DeletionRate) (z : Word) (r : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : StationaryLaw, τ ≤ μ z ∧ RankLE (markerHankel μ z) r →
      μ.infoRate q ≤ operationalCapacity q.d q.pos.le q.lt_one.le - ε := by
  rw [operational_eq_infoRate]
  exact marker_gap_of_inputs (part1AnalyticInputs q) z r hτ

/-- The loss is uniform for fixed run memory and label count, with no length cutoff. -/
theorem run_gap (q : DeletionRate) (k S : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : StationaryLaw, Nonempty (RunLengthMarkov μ k S) →
      μ.infoRate q ≤ operationalCapacity q.d q.pos.le q.lt_one.le - ε := by
  rw [operational_eq_infoRate]
  exact run_gap_of_inputs (part1AnalyticInputs q) k S

end DeletionCapacity.Structural
