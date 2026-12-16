import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3456 : ∀ j : Fin 4, cell (3456 + j.val) :=
  tile sound 3456 4 (by decide +kernel)
private theorem tile3460 : ∀ j : Fin 4, cell (3460 + j.val) :=
  tile sound 3460 4 (by decide +kernel)
private theorem tile3464 : ∀ j : Fin 3, cell (3464 + j.val) :=
  tile sound 3464 3 (by decide +kernel)

theorem block3456 : ∀ j : Fin 11, cell (3456 + j.val) :=
  (join (p := cell) (o := 3456) (a := 4) (b := 7)
    tile3456 (join (p := cell) (o := 3460) (a := 4) (b := 3)
    tile3460 tile3464))

end DeletionCapacity.Upper.High
