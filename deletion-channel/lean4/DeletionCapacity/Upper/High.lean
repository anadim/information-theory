import DeletionCapacity.Upper.High.Coverage
import DeletionCapacity.Upper.AllD
import BdcUpper.Endpoint
import BdcUpper.W3LimitBase

namespace DeletionCapacity.Upper.High
open BDCFormal BdcUpper FoldedBelow22 FoldedBelow22Bank

theorem capacity (d : ℝ) (hd : 3/4 ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d) * (217582932/1000000000) := by
  apply including_one (by norm_num : (0 : ℝ) ≤ 3/4) _ d hd hd1
  intro t ht ht1
  have h := allNice (fun u => by simpa only [zero_add] using covered u)
  have ha : (data.base.grid.d.prob : ℝ) ≤ t := by
    simpa [data, base, e0, LogTick.ofEntry] using ht
  have r := data.capacity (fun w => (h w).1) 241659904 (fun w => (h w).2)
    (217582932/1000000000) (by decide +kernel) (by decide +kernel) ha ht1
  simpa using r

theorem limsup_le : W3.cStarLimsup ≤ 217582932/1000000000 :=
  W3.cStarLimsup_of_anchor (a := 3/4) (by norm_num) (by norm_num)
    (fun d hd hd1 => capacity d hd hd1.le)

theorem limsup_lt : W3.cStarLimsup < 136/625 :=
  limsup_le.trans_lt (by norm_num)

theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (3/4) (217582932/1000000000) d := by
  have h := allNice (fun u => by simpa only [zero_add] using covered u)
  have result := of_tail data (fun w => (h w).1) 241659904 (fun w => (h w).2)
    (217582932/1000000000) (by decide +kernel) (by decide +kernel) d hd hd1
  simpa [data, base, e0, LogTick.ofEntry] using result

end DeletionCapacity.Upper.High
