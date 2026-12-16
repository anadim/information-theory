import DeletionCapacity.Upper.Quarter.Coverage
import BdcUpper.Endpoint

namespace DeletionCapacity.Upper.Quarter
open BDCFormal BdcUpper TraceQuarter TraceQuarterBank

theorem capacity (d : ℝ) (hd : 13/20 ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d) * (248947855/1000000000) := by
  apply including_one (by norm_num : (0 : ℝ) ≤ 13/20) _ d hd hd1
  intro t ht ht1
  have h := allNice (fun u => by simpa only [zero_add] using covered u)
  have ha : (data.base.grid.d.prob : ℝ) ≤ t := by
    simpa [data, base, e0, LogTick.ofEntry] using ht
  have r := data.capacity (fun w => (h w).1) 197646336 (fun w => (h w).2)
    (248947855/1000000000) (by decide +kernel) (by decide +kernel) ha ht1
  simpa using r

end DeletionCapacity.Upper.Quarter
