import BdcUpper.HalfTwelveTwentyFiveParts.Data
import BdcUpper.HalfTwelveTwentyFiveParts.Rows3

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem leaf16 : data.row [true,false,false,false,false] false ∧ data.row [true,false,false,false,false] true := 
  ⟨data.row_of_mirror [true,false,false,false,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf15.2,
   data.row_of_mirror [true,false,false,false,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf15.1⟩
theorem leaf17 : data.row [true,false,false,false,true] false ∧ data.row [true,false,false,false,true] true := 
  ⟨data.row_of_mirror [true,false,false,false,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf14.2,
   data.row_of_mirror [true,false,false,false,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf14.1⟩
theorem leaf18 : data.row [true,false,false,true,false] false ∧ data.row [true,false,false,true,false] true := 
  ⟨data.row_of_mirror [true,false,false,true,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf13.2,
   data.row_of_mirror [true,false,false,true,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf13.1⟩
theorem leaf19 : data.row [true,false,false,true,true] false ∧ data.row [true,false,false,true,true] true := 
  ⟨data.row_of_mirror [true,false,false,true,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf12.2,
   data.row_of_mirror [true,false,false,true,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf12.1⟩
end BdcUpper.HalfTwelveTwentyFive
