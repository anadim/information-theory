import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile192 : ∀ j : Fin 4, cell (192 + j.val) :=
  tile sound 192 4 (by decide +kernel)
private theorem tile196 : ∀ j : Fin 4, cell (196 + j.val) :=
  tile sound 196 4 (by decide +kernel)
private theorem tile200 : ∀ j : Fin 4, cell (200 + j.val) :=
  tile sound 200 4 (by decide +kernel)
private theorem tile204 : ∀ j : Fin 4, cell (204 + j.val) :=
  tile sound 204 4 (by decide +kernel)
private theorem tile208 : ∀ j : Fin 4, cell (208 + j.val) :=
  tile sound 208 4 (by decide +kernel)
private theorem tile212 : ∀ j : Fin 4, cell (212 + j.val) :=
  tile sound 212 4 (by decide +kernel)
private theorem tile216 : ∀ j : Fin 4, cell (216 + j.val) :=
  tile sound 216 4 (by decide +kernel)
private theorem tile220 : ∀ j : Fin 4, cell (220 + j.val) :=
  tile sound 220 4 (by decide +kernel)

theorem block192 : ∀ j : Fin 32, cell (192 + j.val) :=
  (join (p := cell) (o := 192) (a := 16) (b := 16)
    (join (p := cell) (o := 192) (a := 8) (b := 8)
    (join (p := cell) (o := 192) (a := 4) (b := 4)
    tile192 tile196) (join (p := cell) (o := 200) (a := 4) (b := 4)
    tile200 tile204)) (join (p := cell) (o := 208) (a := 8) (b := 8)
    (join (p := cell) (o := 208) (a := 4) (b := 4)
    tile208 tile212) (join (p := cell) (o := 216) (a := 4) (b := 4)
    tile216 tile220)))

end DeletionCapacity.Upper.Quarter
