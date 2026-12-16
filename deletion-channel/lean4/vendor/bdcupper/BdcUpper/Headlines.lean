import BdcUpper.HalfTwelveTwentyFive
import BdcUpper.Endpoint

namespace BdcUpper
open BDCFormal

/-- In bits per input, at deletion probability one half. The normalized tail
coefficient proved by this same finite certificate is 12/25, not 6/25. -/
theorem capacity_half_le_six_twentyfifths :
    operationalCapacity ((1 : ℝ)/2) (by norm_num) (by norm_num) ≤ 6/25 := by
  calc
    _ ≤ (1-(1:ℝ)/2)*(12/25) := HalfTwelveTwentyFive.headline _ le_rfl (by norm_num)
    _ = _ := by norm_num

theorem capacity_half_through_one (d : ℝ) (hd : (1:ℝ)/2 ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(12/25) :=
  including_one (by norm_num : (0:ℝ) ≤ 1/2) HalfTwelveTwentyFive.headline d hd hd1

#print axioms capacity_half_le_six_twentyfifths
#print axioms capacity_half_through_one
end BdcUpper
