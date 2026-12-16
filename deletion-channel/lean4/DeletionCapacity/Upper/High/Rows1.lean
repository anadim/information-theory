import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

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

theorem block64 : ∀ j : Fin 64, cell (64 + j.val) :=
  (join (p := cell) (o := 64) (a := 32) (b := 32)
    (join (p := cell) (o := 64) (a := 16) (b := 16)
    (join (p := cell) (o := 64) (a := 8) (b := 8)
    (join (p := cell) (o := 64) (a := 4) (b := 4)
    tile64 tile68) (join (p := cell) (o := 72) (a := 4) (b := 4)
    tile72 tile76)) (join (p := cell) (o := 80) (a := 8) (b := 8)
    (join (p := cell) (o := 80) (a := 4) (b := 4)
    tile80 tile84) (join (p := cell) (o := 88) (a := 4) (b := 4)
    tile88 tile92))) (join (p := cell) (o := 96) (a := 16) (b := 16)
    (join (p := cell) (o := 96) (a := 8) (b := 8)
    (join (p := cell) (o := 96) (a := 4) (b := 4)
    tile96 tile100) (join (p := cell) (o := 104) (a := 4) (b := 4)
    tile104 tile108)) (join (p := cell) (o := 112) (a := 8) (b := 8)
    (join (p := cell) (o := 112) (a := 4) (b := 4)
    tile112 tile116) (join (p := cell) (o := 120) (a := 4) (b := 4)
    tile120 tile124))))

end DeletionCapacity.Upper.High
