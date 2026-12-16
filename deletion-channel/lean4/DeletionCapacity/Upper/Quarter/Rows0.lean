import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile0 : ∀ j : Fin 4, cell (0 + j.val) :=
  tile sound 0 4 (by decide +kernel)
private theorem tile4 : ∀ j : Fin 4, cell (4 + j.val) :=
  tile sound 4 4 (by decide +kernel)
private theorem tile8 : ∀ j : Fin 4, cell (8 + j.val) :=
  tile sound 8 4 (by decide +kernel)
private theorem tile12 : ∀ j : Fin 4, cell (12 + j.val) :=
  tile sound 12 4 (by decide +kernel)
private theorem tile16 : ∀ j : Fin 4, cell (16 + j.val) :=
  tile sound 16 4 (by decide +kernel)
private theorem tile20 : ∀ j : Fin 4, cell (20 + j.val) :=
  tile sound 20 4 (by decide +kernel)
private theorem tile24 : ∀ j : Fin 4, cell (24 + j.val) :=
  tile sound 24 4 (by decide +kernel)
private theorem tile28 : ∀ j : Fin 4, cell (28 + j.val) :=
  tile sound 28 4 (by decide +kernel)

theorem block0 : ∀ j : Fin 32, cell (0 + j.val) :=
  (join (p := cell) (o := 0) (a := 16) (b := 16)
    (join (p := cell) (o := 0) (a := 8) (b := 8)
    (join (p := cell) (o := 0) (a := 4) (b := 4)
    tile0 tile4) (join (p := cell) (o := 8) (a := 4) (b := 4)
    tile8 tile12)) (join (p := cell) (o := 16) (a := 8) (b := 8)
    (join (p := cell) (o := 16) (a := 4) (b := 4)
    tile16 tile20) (join (p := cell) (o := 24) (a := 4) (b := 4)
    tile24 tile28)))

end DeletionCapacity.Upper.Quarter
