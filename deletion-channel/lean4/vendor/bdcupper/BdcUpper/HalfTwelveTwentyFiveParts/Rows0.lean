import BdcUpper.HalfTwelveTwentyFiveParts.Data

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem leaf0 : data.row [false,false,false,false,false] false ∧ data.row [false,false,false,false,false] true := by decide +kernel
theorem leaf1 : data.row [false,false,false,false,true] false ∧ data.row [false,false,false,false,true] true := by decide +kernel
theorem leaf2 : data.row [false,false,false,true,false] false ∧ data.row [false,false,false,true,false] true := by decide +kernel
theorem leaf3 : data.row [false,false,false,true,true] false ∧ data.row [false,false,false,true,true] true := by decide +kernel
end BdcUpper.HalfTwelveTwentyFive
