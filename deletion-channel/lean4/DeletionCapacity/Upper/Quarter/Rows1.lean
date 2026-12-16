import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile32 : ∀ j : Fin 4, cell (32 + j.val) :=
  tile sound 32 4 (by decide +kernel)
private theorem tile36 : ∀ j : Fin 4, cell (36 + j.val) :=
  tile sound 36 4 (by decide +kernel)
private theorem tile40 : ∀ j : Fin 4, cell (40 + j.val) :=
  tile sound 40 4 (by decide +kernel)
private theorem tile44 : ∀ j : Fin 4, cell (44 + j.val) :=
  tile sound 44 4 (by decide +kernel)
private theorem tile48 : ∀ j : Fin 4, cell (48 + j.val) :=
  tile sound 48 4 (by decide +kernel)
private theorem tile52 : ∀ j : Fin 4, cell (52 + j.val) :=
  tile sound 52 4 (by decide +kernel)
private theorem tile56 : ∀ j : Fin 4, cell (56 + j.val) :=
  tile sound 56 4 (by decide +kernel)
private theorem tile60 : ∀ j : Fin 4, cell (60 + j.val) :=
  tile sound 60 4 (by decide +kernel)

theorem block32 : ∀ j : Fin 32, cell (32 + j.val) :=
  (join (p := cell) (o := 32) (a := 16) (b := 16)
    (join (p := cell) (o := 32) (a := 8) (b := 8)
    (join (p := cell) (o := 32) (a := 4) (b := 4)
    tile32 tile36) (join (p := cell) (o := 40) (a := 4) (b := 4)
    tile40 tile44)) (join (p := cell) (o := 48) (a := 8) (b := 8)
    (join (p := cell) (o := 48) (a := 4) (b := 4)
    tile48 tile52) (join (p := cell) (o := 56) (a := 4) (b := 4)
    tile56 tile60)))

end DeletionCapacity.Upper.Quarter
