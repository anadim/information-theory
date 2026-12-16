import DeletionCapacity.Structural.FrameClosure
import DeletionCapacity.Structural.GapBill

namespace DeletionCapacity.Structural

theorem part1AnalyticInputs (q : DeletionRate) : Part1AnalyticInputs q :=
  ⟨cutBound q, scoreTail q, gapBill q⟩

end DeletionCapacity.Structural
