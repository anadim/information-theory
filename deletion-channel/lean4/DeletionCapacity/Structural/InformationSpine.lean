import DeletionCapacity.Structural.InformationBasic
import DeletionCapacity.Structural.ThresholdCoding
import DeletionCapacity.Structural.StationaryInformation
import DeletionCapacity.Structural.Attainment
import DeletionCapacity.Structural.FlagExperiment
import DeletionCapacity.Structural.GapCharge
import DeletionCapacity.Structural.SwitchRarity
import DeletionCapacity.Structural.SurvivorSupport

/-! # Operational and stationary information at every interior deletion rate -/

namespace DeletionCapacity.Structural.Information

open BDCFormal

theorem optimal_iff_operational (q : DeletionRate) (μ : StationaryLaw) :
    Optimal q μ ↔ μ.infoRate q = operationalCapacity q.d q.pos.le q.lt_one.le := by
  rw [operational_eq_infoRate]
  rfl

theorem stationary_attainment (q : DeletionRate) :
    ∃ μ : StationaryLaw, μ.infoRate q = operationalCapacity q.d q.pos.le q.lt_one.le := by
  obtain ⟨μ, h⟩ := exists_optimal q
  exact ⟨μ, (optimal_iff_operational q μ).mp h⟩

end DeletionCapacity.Structural.Information
