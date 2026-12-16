import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile448 : ∀ j : Fin 4, cell (448 + j.val) :=
  tile sound 448 4 (by decide +kernel)
private theorem tile452 : ∀ j : Fin 4, cell (452 + j.val) :=
  tile sound 452 4 (by decide +kernel)
private theorem tile456 : ∀ j : Fin 4, cell (456 + j.val) :=
  tile sound 456 4 (by decide +kernel)
private theorem tile460 : ∀ j : Fin 4, cell (460 + j.val) :=
  tile sound 460 4 (by decide +kernel)
private theorem tile464 : ∀ j : Fin 4, cell (464 + j.val) :=
  tile sound 464 4 (by decide +kernel)
private theorem tile468 : ∀ j : Fin 4, cell (468 + j.val) :=
  tile sound 468 4 (by decide +kernel)
private theorem tile472 : ∀ j : Fin 4, cell (472 + j.val) :=
  tile sound 472 4 (by decide +kernel)
private theorem tile476 : ∀ j : Fin 4, cell (476 + j.val) :=
  tile sound 476 4 (by decide +kernel)
private theorem tile480 : ∀ j : Fin 4, cell (480 + j.val) :=
  tile sound 480 4 (by decide +kernel)
private theorem tile484 : ∀ j : Fin 4, cell (484 + j.val) :=
  tile sound 484 4 (by decide +kernel)
private theorem tile488 : ∀ j : Fin 4, cell (488 + j.val) :=
  tile sound 488 4 (by decide +kernel)
private theorem tile492 : ∀ j : Fin 4, cell (492 + j.val) :=
  tile sound 492 4 (by decide +kernel)
private theorem tile496 : ∀ j : Fin 4, cell (496 + j.val) :=
  tile sound 496 4 (by decide +kernel)
private theorem tile500 : ∀ j : Fin 4, cell (500 + j.val) :=
  tile sound 500 4 (by decide +kernel)
private theorem tile504 : ∀ j : Fin 4, cell (504 + j.val) :=
  tile sound 504 4 (by decide +kernel)
private theorem tile508 : ∀ j : Fin 4, cell (508 + j.val) :=
  tile sound 508 4 (by decide +kernel)

theorem block448 : ∀ j : Fin 64, cell (448 + j.val) :=
  (join (p := cell) (o := 448) (a := 32) (b := 32)
    (join (p := cell) (o := 448) (a := 16) (b := 16)
    (join (p := cell) (o := 448) (a := 8) (b := 8)
    (join (p := cell) (o := 448) (a := 4) (b := 4)
    tile448 tile452) (join (p := cell) (o := 456) (a := 4) (b := 4)
    tile456 tile460)) (join (p := cell) (o := 464) (a := 8) (b := 8)
    (join (p := cell) (o := 464) (a := 4) (b := 4)
    tile464 tile468) (join (p := cell) (o := 472) (a := 4) (b := 4)
    tile472 tile476))) (join (p := cell) (o := 480) (a := 16) (b := 16)
    (join (p := cell) (o := 480) (a := 8) (b := 8)
    (join (p := cell) (o := 480) (a := 4) (b := 4)
    tile480 tile484) (join (p := cell) (o := 488) (a := 4) (b := 4)
    tile488 tile492)) (join (p := cell) (o := 496) (a := 8) (b := 8)
    (join (p := cell) (o := 496) (a := 4) (b := 4)
    tile496 tile500) (join (p := cell) (o := 504) (a := 4) (b := 4)
    tile504 tile508))))

end DeletionCapacity.Upper.High
