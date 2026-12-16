import BdcUpper.Main
import Mathlib.Topology.Order.LiminfLimsup

namespace BdcUpper.W3
open BDCFormal Filter
open scoped Topology

/-- Outside the physical open-right domain the extension is irrelevant to the
left limit at one. Inside it, the numerator is operational capacity. -/
noncomputable def bitsPerSurvivor (d : ℝ) : ℝ :=
  if h : 0 ≤ d ∧ d < 1 then operationalCapacity d h.1 h.2.le / (1-d) else 0

noncomputable def cStarLimsup : ℝ := limsup bitsPerSurvivor (𝓝[<] (1:ℝ))

theorem bitsPerSurvivor_nonneg (d : ℝ) : 0 ≤ bitsPerSurvivor d := by
  unfold bitsPerSurvivor
  split
  next h =>
    exact div_nonneg (Real.sSup_nonneg' ⟨0, zero_achievable d h.1 h.2.le, le_rfl⟩)
      (sub_nonneg.mpr h.2.le)
  next => rfl

theorem cStarLimsup_of_anchor {a β : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    (h : ∀ d (hd : a ≤ d) (hd1 : d < 1),
      operationalCapacity d (ha.trans hd) hd1.le ≤ (1-d)*β) : cStarLimsup ≤ β := by
  refine limsup_le_of_le ((𝓝[<] (1:ℝ)).isCoboundedUnder_le_of_le bitsPerSurvivor_nonneg) ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt),
    (self_mem_nhdsWithin : Set.Iio (1:ℝ) ∈ 𝓝[<] 1)] with d hlow hhigh
  have hl : a ≤ d := (show a < d from hlow).le
  have hu : d < 1 := hhigh
  have dom : 0 ≤ d ∧ d < 1 := ⟨ha.trans hl,hu⟩
  have bound : operationalCapacity d dom.1 dom.2.le / (1-d) ≤ β :=
    (div_le_iff₀ (sub_pos.mpr hu)).mpr (by simpa only [mul_comm] using h d hl hu)
  simpa [bitsPerSurvivor,dom] using bound

theorem ordinary_limit_eq_cStarLimsup {c : ℝ}
    (h : Tendsto bitsPerSurvivor (𝓝[<] (1:ℝ)) (𝓝 c)) : c = cStarLimsup :=
  h.limsup_eq.symm

end BdcUpper.W3
