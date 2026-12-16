import DeletionCapacity.Upper.SmallDSharp05BranchFalse
import DeletionCapacity.Upper.SmallDSharp05BranchTrue

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

theorem eigen : Spectral.checked ready spectrum :=
  ⟨by decide +kernel,SmallDSharp.split 10 validRow branch_false branch_true⟩

end DeletionCapacity.Upper.SmallDSharp05
