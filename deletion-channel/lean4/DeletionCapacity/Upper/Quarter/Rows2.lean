import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile64 : ∀ j : Fin 4, cell (64 + j.val) :=
  tile sound 64 4 (by decide +kernel)
private theorem tile68 : ∀ j : Fin 4, cell (68 + j.val) :=
  tile sound 68 4 (by decide +kernel)
private theorem tile72 : ∀ j : Fin 4, cell (72 + j.val) :=
  tile sound 72 4 (by decide +kernel)
private theorem tile76 : ∀ j : Fin 4, cell (76 + j.val) :=
  tile sound 76 4 (by decide +kernel)
private theorem tile80 : ∀ j : Fin 4, cell (80 + j.val) :=
  tile sound 80 4 (by decide +kernel)
private theorem tile84 : ∀ j : Fin 4, cell (84 + j.val) :=
  tile sound 84 4 (by decide +kernel)
private theorem tile88 : ∀ j : Fin 4, cell (88 + j.val) :=
  tile sound 88 4 (by decide +kernel)
private theorem tile92 : ∀ j : Fin 4, cell (92 + j.val) :=
  tile sound 92 4 (by decide +kernel)

theorem block64 : ∀ j : Fin 32, cell (64 + j.val) :=
  (join (p := cell) (o := 64) (a := 16) (b := 16)
    (join (p := cell) (o := 64) (a := 8) (b := 8)
    (join (p := cell) (o := 64) (a := 4) (b := 4)
    tile64 tile68) (join (p := cell) (o := 72) (a := 4) (b := 4)
    tile72 tile76)) (join (p := cell) (o := 80) (a := 8) (b := 8)
    (join (p := cell) (o := 80) (a := 4) (b := 4)
    tile80 tile84) (join (p := cell) (o := 88) (a := 4) (b := 4)
    tile88 tile92)))

end DeletionCapacity.Upper.Quarter
