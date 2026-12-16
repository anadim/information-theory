import BdcUpper.Basic
import DeletionCapacity.Structural.SubsequenceMoments
import DeletionCapacity.Structural.PredictiveRank
import DeletionCapacity.Structural.RunLengthMarkov
import DeletionCapacity.Structural.FiniteRankBridge
import DeletionCapacity.Structural.CommonExterior
import DeletionCapacity.Structural.ExteriorRays
import DeletionCapacity.Structural.InformationSpine
import DeletionCapacity.Structural.PacketAlgebra
import DeletionCapacity.Structural.PeriodicOrbits

/-! Connection between the structural cylinders and the finite deletion channel. -/

namespace DeletionCapacity.Structural.DeletionRate

open BdcUpper Filter Topology

theorem tracePrefix_eq_mean (q : DeletionRate) (w x : Word) :
    q.tracePrefix w x = mean ⟨q.d, q.pos, q.lt_one⟩ x (fun y => if w <+: y then 1 else 0) := by
  induction x generalizing w with
  | nil => cases w <;> simp [mean_nil]
  | cons a x ih =>
    cases w with
    | nil => simp [mean, expect_const]
    | cons b w =>
      rw [tracePrefix_cons, mean_cons, ih, ih]
      by_cases h : b = a
      · subst b
        simp [Anchor.s, s]
      · simp [h, mean, expect_const]

theorem survivor_prefix_limit (q : DeletionRate) (μ : StationaryLaw) (w : Word) :
    Tendsto (fun n => μ.mean n (fun x =>
      mean ⟨q.d, q.pos, q.lt_one⟩ x (fun y => if w <+: y then 1 else 0)))
      atTop (𝓝 (q.survivor μ w)) := by
  simp only [← tracePrefix_eq_mean]
  exact q.tendsto_tracePrefix μ w

end DeletionCapacity.Structural.DeletionRate
