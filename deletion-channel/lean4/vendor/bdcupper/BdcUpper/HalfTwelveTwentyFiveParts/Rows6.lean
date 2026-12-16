import BdcUpper.HalfTwelveTwentyFiveParts.Data
import BdcUpper.HalfTwelveTwentyFiveParts.Rows1

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem leaf24 : data.row [true,true,false,false,false] false ∧ data.row [true,true,false,false,false] true := 
  ⟨data.row_of_mirror [true,true,false,false,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf7.2,
   data.row_of_mirror [true,true,false,false,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf7.1⟩
theorem leaf25 : data.row [true,true,false,false,true] false ∧ data.row [true,true,false,false,true] true := 
  ⟨data.row_of_mirror [true,true,false,false,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf6.2,
   data.row_of_mirror [true,true,false,false,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf6.1⟩
theorem leaf26 : data.row [true,true,false,true,false] false ∧ data.row [true,true,false,true,false] true := 
  ⟨data.row_of_mirror [true,true,false,true,false] false flip flip_put (by decide +kernel) (by decide +kernel) leaf5.2,
   data.row_of_mirror [true,true,false,true,false] true flip flip_put (by decide +kernel) (by decide +kernel) leaf5.1⟩
theorem leaf27 : data.row [true,true,false,true,true] false ∧ data.row [true,true,false,true,true] true := 
  ⟨data.row_of_mirror [true,true,false,true,true] false flip flip_put (by decide +kernel) (by decide +kernel) leaf4.2,
   data.row_of_mirror [true,true,false,true,true] true flip flip_put (by decide +kernel) (by decide +kernel) leaf4.1⟩
end BdcUpper.HalfTwelveTwentyFive
