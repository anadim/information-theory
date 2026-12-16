import BdcUpper.HalfTwelveTwentyFiveParts.Data
import BdcUpper.HalfTwelveTwentyFiveParts.Rows2

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem leaf20 : data.row [true,false,true,false,false] false ∧ data.row [true,false,true,false,false] true := 
  ⟨data.row_of_mirror [true,false,true,false,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf11.2,
   data.row_of_mirror [true,false,true,false,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf11.1⟩
theorem leaf21 : data.row [true,false,true,false,true] false ∧ data.row [true,false,true,false,true] true := 
  ⟨data.row_of_mirror [true,false,true,false,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf10.2,
   data.row_of_mirror [true,false,true,false,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf10.1⟩
theorem leaf22 : data.row [true,false,true,true,false] false ∧ data.row [true,false,true,true,false] true := 
  ⟨data.row_of_mirror [true,false,true,true,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf9.2,
   data.row_of_mirror [true,false,true,true,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf9.1⟩
theorem leaf23 : data.row [true,false,true,true,true] false ∧ data.row [true,false,true,true,true] true := 
  ⟨data.row_of_mirror [true,false,true,true,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf8.2,
   data.row_of_mirror [true,false,true,true,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf8.1⟩
end BdcUpper.HalfTwelveTwentyFive
