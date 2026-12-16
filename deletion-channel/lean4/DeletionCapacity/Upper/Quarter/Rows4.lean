import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile128 : ∀ j : Fin 4, cell (128 + j.val) :=
  tile sound 128 4 (by decide +kernel)
private theorem tile132 : ∀ j : Fin 4, cell (132 + j.val) :=
  tile sound 132 4 (by decide +kernel)
private theorem tile136 : ∀ j : Fin 4, cell (136 + j.val) :=
  tile sound 136 4 (by decide +kernel)
private theorem tile140 : ∀ j : Fin 4, cell (140 + j.val) :=
  tile sound 140 4 (by decide +kernel)
private theorem tile144 : ∀ j : Fin 4, cell (144 + j.val) :=
  tile sound 144 4 (by decide +kernel)
private theorem tile148 : ∀ j : Fin 4, cell (148 + j.val) :=
  tile sound 148 4 (by decide +kernel)
private theorem tile152 : ∀ j : Fin 4, cell (152 + j.val) :=
  tile sound 152 4 (by decide +kernel)
private theorem tile156 : ∀ j : Fin 4, cell (156 + j.val) :=
  tile sound 156 4 (by decide +kernel)

theorem block128 : ∀ j : Fin 32, cell (128 + j.val) :=
  (join (p := cell) (o := 128) (a := 16) (b := 16)
    (join (p := cell) (o := 128) (a := 8) (b := 8)
    (join (p := cell) (o := 128) (a := 4) (b := 4)
    tile128 tile132) (join (p := cell) (o := 136) (a := 4) (b := 4)
    tile136 tile140)) (join (p := cell) (o := 144) (a := 8) (b := 8)
    (join (p := cell) (o := 144) (a := 4) (b := 4)
    tile144 tile148) (join (p := cell) (o := 152) (a := 4) (b := 4)
    tile152 tile156)))

end DeletionCapacity.Upper.Quarter
