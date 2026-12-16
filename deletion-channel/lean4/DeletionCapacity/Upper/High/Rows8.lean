import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile512 : ∀ j : Fin 4, cell (512 + j.val) :=
  tile sound 512 4 (by decide +kernel)
private theorem tile516 : ∀ j : Fin 4, cell (516 + j.val) :=
  tile sound 516 4 (by decide +kernel)
private theorem tile520 : ∀ j : Fin 4, cell (520 + j.val) :=
  tile sound 520 4 (by decide +kernel)
private theorem tile524 : ∀ j : Fin 4, cell (524 + j.val) :=
  tile sound 524 4 (by decide +kernel)
private theorem tile528 : ∀ j : Fin 4, cell (528 + j.val) :=
  tile sound 528 4 (by decide +kernel)
private theorem tile532 : ∀ j : Fin 4, cell (532 + j.val) :=
  tile sound 532 4 (by decide +kernel)
private theorem tile536 : ∀ j : Fin 4, cell (536 + j.val) :=
  tile sound 536 4 (by decide +kernel)
private theorem tile540 : ∀ j : Fin 4, cell (540 + j.val) :=
  tile sound 540 4 (by decide +kernel)
private theorem tile544 : ∀ j : Fin 4, cell (544 + j.val) :=
  tile sound 544 4 (by decide +kernel)
private theorem tile548 : ∀ j : Fin 4, cell (548 + j.val) :=
  tile sound 548 4 (by decide +kernel)
private theorem tile552 : ∀ j : Fin 4, cell (552 + j.val) :=
  tile sound 552 4 (by decide +kernel)
private theorem tile556 : ∀ j : Fin 4, cell (556 + j.val) :=
  tile sound 556 4 (by decide +kernel)
private theorem tile560 : ∀ j : Fin 4, cell (560 + j.val) :=
  tile sound 560 4 (by decide +kernel)
private theorem tile564 : ∀ j : Fin 4, cell (564 + j.val) :=
  tile sound 564 4 (by decide +kernel)
private theorem tile568 : ∀ j : Fin 4, cell (568 + j.val) :=
  tile sound 568 4 (by decide +kernel)
private theorem tile572 : ∀ j : Fin 4, cell (572 + j.val) :=
  tile sound 572 4 (by decide +kernel)

theorem block512 : ∀ j : Fin 64, cell (512 + j.val) :=
  (join (p := cell) (o := 512) (a := 32) (b := 32)
    (join (p := cell) (o := 512) (a := 16) (b := 16)
    (join (p := cell) (o := 512) (a := 8) (b := 8)
    (join (p := cell) (o := 512) (a := 4) (b := 4)
    tile512 tile516) (join (p := cell) (o := 520) (a := 4) (b := 4)
    tile520 tile524)) (join (p := cell) (o := 528) (a := 8) (b := 8)
    (join (p := cell) (o := 528) (a := 4) (b := 4)
    tile528 tile532) (join (p := cell) (o := 536) (a := 4) (b := 4)
    tile536 tile540))) (join (p := cell) (o := 544) (a := 16) (b := 16)
    (join (p := cell) (o := 544) (a := 8) (b := 8)
    (join (p := cell) (o := 544) (a := 4) (b := 4)
    tile544 tile548) (join (p := cell) (o := 552) (a := 4) (b := 4)
    tile552 tile556)) (join (p := cell) (o := 560) (a := 8) (b := 8)
    (join (p := cell) (o := 560) (a := 4) (b := 4)
    tile560 tile564) (join (p := cell) (o := 568) (a := 4) (b := 4)
    tile568 tile572))))

end DeletionCapacity.Upper.High
