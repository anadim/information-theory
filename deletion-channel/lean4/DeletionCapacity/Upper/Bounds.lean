import BdcUpper
import DeletionCapacity.Upper.Quarter
import DeletionCapacity.Upper.High
import DeletionCapacity.Upper.Routing
import DeletionCapacity.Upper.ThreeQuarters
import DeletionCapacity.Upper.BelowFifth
import DeletionCapacity.Upper.PhysicalGap
import DeletionCapacity.Upper.SignedConverse
import DeletionCapacity.Upper.SmallDRouting
import DeletionCapacity.Upper.SmallD05
import DeletionCapacity.Upper.SmallD10
import DeletionCapacity.Upper.SmallDSharp05
import DeletionCapacity.Upper.SmallDSharp10
import DeletionCapacity.Upper.SurvivorLimit

/-! Kernel-checked upper bounds for `BDCFormal.operationalCapacity`. -/

namespace DeletionCapacity.Upper.Bounds
open BdcUpper BDCFormal

open SmallDSharp05 in
theorem twentieth : Certified (1/20) (15395707/20000000) := by
  have h := of_spectral ready passed spectrum eigen (15395707/20000000)
    (by decide +kernel) (by decide +kernel)
  simpa [cert, SmallDSharp.Data.trie, grid, log0, LogTick.ofEntry] using h

open SmallDSharp10 in
theorem tenth : Certified (1/10) (494683/781250) := by
  have h := of_spectral ready passed spectrum eigen (494683/781250)
    (by decide +kernel) (by decide +kernel)
  simpa [cert, SmallDSharp.Data.trie, grid, log0, LogTick.ofEntry] using h

theorem twentieth_raw :
    operationalCapacity (1/20) (by norm_num) (by norm_num) ≤ 7312961/10000000 :=
  (SmallDSharp05.sharpened _ le_rfl (by norm_num)).trans (by norm_num)

theorem tenth_raw :
    operationalCapacity (1/10) (by norm_num) (by norm_num) ≤ 5698749/10000000 :=
  (SmallDSharp10.sharpened _ le_rfl (by norm_num)).trans (by norm_num)

open HalfTwelveTwentyFive in
theorem half : Certified (1/2) (12/25) := by
  have h := of_window data accepted (12/25) (by decide +kernel) (by decide +kernel)
  simpa [data, e0, LogTick.ofEntry] using h

open TraceQuarter TraceQuarterBank in
theorem thirteen_twentieths : Certified (13/20) (248947855/1000000000) := by
  have h := allNice (fun u => by simpa only [zero_add] using Quarter.covered u)
  have t := of_tail data (fun w => (h w).1) 197646336 (fun w => (h w).2)
    (248947855/1000000000) (by decide +kernel) (by decide +kernel)
  simpa [data, base, e0, LogTick.ofEntry] using t

open ThreeQuarters in
theorem three_quarters : Certified (3/4) (208220991/1000000000) := by
  have h := of_spectral ready passed spectrum eigen (208220991/1000000000)
    (by decide +kernel) (by decide +kernel)
  simpa [cert, log0, LogTick.ofEntry] using h

open BelowFifth in
theorem four_fifths : Certified (4/5) (19898959/100000000) := by
  have h := of_spectral ready passed spectrum eigen (19898959/100000000)
    (by decide +kernel) (by decide +kernel)
  simpa [cert, log0, LogTick.ofEntry] using h

/-- Deletion probability and *per-survivor* coefficient. Identity routing
and the all-deletion endpoint are included in each `upper` term. -/
noncomputable def anchors : List Point :=
  [(1/20,15395707/20000000), (1/10,494683/781250),
   (1/2,12/25), (13/20,248947855/1000000000),
   (3/4,208220991/1000000000), (4/5,19898959/100000000)]

theorem certified : ∀ q ∈ anchors, Certified q.1 q.2 := by
  simp only [anchors,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨twentieth,tenth,half,thirteen_twentieths,three_quarters,four_fifths⟩

/-- The minimum of survival, the individual transports, and every
two-noisy-anchor bound with the full survivor-label entropy charge. -/
theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ envelope anchors d :=
  envelope_le anchors certified hd hd1

theorem all_d_bracket (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    (1-d)*W3.cStarLimsup ≤ operationalCapacity d hd.le hd1 ∧
    operationalCapacity d hd.le hd1 ≤ envelope anchors d :=
  ⟨survivor_floor d hd hd1, all_d d hd hd1⟩

end DeletionCapacity.Upper.Bounds
