import DeletionCapacity.Upper.SmallDSharp05Spectrum

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

theorem branch_false : Spectral.words 10 (fun u => validRow (false::u)) = true := by
  decide +kernel

end DeletionCapacity.Upper.SmallDSharp05
