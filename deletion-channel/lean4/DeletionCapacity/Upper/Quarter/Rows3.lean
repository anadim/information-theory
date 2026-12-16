import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile96 : ∀ j : Fin 4, cell (96 + j.val) :=
  tile sound 96 4 (by decide +kernel)
private theorem tile100 : ∀ j : Fin 4, cell (100 + j.val) :=
  tile sound 100 4 (by decide +kernel)
private theorem tile104 : ∀ j : Fin 4, cell (104 + j.val) :=
  tile sound 104 4 (by decide +kernel)
private theorem tile108 : ∀ j : Fin 4, cell (108 + j.val) :=
  tile sound 108 4 (by decide +kernel)
private theorem tile112 : ∀ j : Fin 4, cell (112 + j.val) :=
  tile sound 112 4 (by decide +kernel)
private theorem tile116 : ∀ j : Fin 4, cell (116 + j.val) :=
  tile sound 116 4 (by decide +kernel)
private theorem tile120 : ∀ j : Fin 4, cell (120 + j.val) :=
  tile sound 120 4 (by decide +kernel)
private theorem tile124 : ∀ j : Fin 4, cell (124 + j.val) :=
  tile sound 124 4 (by decide +kernel)

theorem block96 : ∀ j : Fin 32, cell (96 + j.val) :=
  (join (p := cell) (o := 96) (a := 16) (b := 16)
    (join (p := cell) (o := 96) (a := 8) (b := 8)
    (join (p := cell) (o := 96) (a := 4) (b := 4)
    tile96 tile100) (join (p := cell) (o := 104) (a := 4) (b := 4)
    tile104 tile108)) (join (p := cell) (o := 112) (a := 8) (b := 8)
    (join (p := cell) (o := 112) (a := 4) (b := 4)
    tile112 tile116) (join (p := cell) (o := 120) (a := 4) (b := 4)
    tile120 tile124)))

end DeletionCapacity.Upper.Quarter
