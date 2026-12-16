import BdcUpper.HalfTwelveTwentyFiveParts.Data
import BdcUpper.HalfTwelveTwentyFiveParts.Rows0

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem leaf28 : data.row [true,true,true,false,false] false ∧ data.row [true,true,true,false,false] true := 
  ⟨data.row_of_mirror [true,true,true,false,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf3.2,
   data.row_of_mirror [true,true,true,false,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf3.1⟩
theorem leaf29 : data.row [true,true,true,false,true] false ∧ data.row [true,true,true,false,true] true := 
  ⟨data.row_of_mirror [true,true,true,false,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf2.2,
   data.row_of_mirror [true,true,true,false,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf2.1⟩
theorem leaf30 : data.row [true,true,true,true,false] false ∧ data.row [true,true,true,true,false] true := 
  ⟨data.row_of_mirror [true,true,true,true,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf1.2,
   data.row_of_mirror [true,true,true,true,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf1.1⟩
theorem leaf31 : data.row [true,true,true,true,true] false ∧ data.row [true,true,true,true,true] true := 
  ⟨data.row_of_mirror [true,true,true,true,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf0.2,
   data.row_of_mirror [true,true,true,true,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf0.1⟩
end BdcUpper.HalfTwelveTwentyFive
