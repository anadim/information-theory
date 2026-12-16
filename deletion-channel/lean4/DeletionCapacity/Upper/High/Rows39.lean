import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2496 : ∀ j : Fin 4, cell (2496 + j.val) :=
  tile sound 2496 4 (by decide +kernel)
private theorem tile2500 : ∀ j : Fin 4, cell (2500 + j.val) :=
  tile sound 2500 4 (by decide +kernel)
private theorem tile2504 : ∀ j : Fin 4, cell (2504 + j.val) :=
  tile sound 2504 4 (by decide +kernel)
private theorem tile2508 : ∀ j : Fin 4, cell (2508 + j.val) :=
  tile sound 2508 4 (by decide +kernel)
private theorem tile2512 : ∀ j : Fin 4, cell (2512 + j.val) :=
  tile sound 2512 4 (by decide +kernel)
private theorem tile2516 : ∀ j : Fin 4, cell (2516 + j.val) :=
  tile sound 2516 4 (by decide +kernel)
private theorem tile2520 : ∀ j : Fin 4, cell (2520 + j.val) :=
  tile sound 2520 4 (by decide +kernel)
private theorem tile2524 : ∀ j : Fin 4, cell (2524 + j.val) :=
  tile sound 2524 4 (by decide +kernel)
private theorem tile2528 : ∀ j : Fin 4, cell (2528 + j.val) :=
  tile sound 2528 4 (by decide +kernel)
private theorem tile2532 : ∀ j : Fin 4, cell (2532 + j.val) :=
  tile sound 2532 4 (by decide +kernel)
private theorem tile2536 : ∀ j : Fin 4, cell (2536 + j.val) :=
  tile sound 2536 4 (by decide +kernel)
private theorem tile2540 : ∀ j : Fin 4, cell (2540 + j.val) :=
  tile sound 2540 4 (by decide +kernel)
private theorem tile2544 : ∀ j : Fin 4, cell (2544 + j.val) :=
  tile sound 2544 4 (by decide +kernel)
private theorem tile2548 : ∀ j : Fin 4, cell (2548 + j.val) :=
  tile sound 2548 4 (by decide +kernel)
private theorem tile2552 : ∀ j : Fin 4, cell (2552 + j.val) :=
  tile sound 2552 4 (by decide +kernel)
private theorem tile2556 : ∀ j : Fin 4, cell (2556 + j.val) :=
  tile sound 2556 4 (by decide +kernel)

theorem block2496 : ∀ j : Fin 64, cell (2496 + j.val) :=
  (join (p := cell) (o := 2496) (a := 32) (b := 32)
    (join (p := cell) (o := 2496) (a := 16) (b := 16)
    (join (p := cell) (o := 2496) (a := 8) (b := 8)
    (join (p := cell) (o := 2496) (a := 4) (b := 4)
    tile2496 tile2500) (join (p := cell) (o := 2504) (a := 4) (b := 4)
    tile2504 tile2508)) (join (p := cell) (o := 2512) (a := 8) (b := 8)
    (join (p := cell) (o := 2512) (a := 4) (b := 4)
    tile2512 tile2516) (join (p := cell) (o := 2520) (a := 4) (b := 4)
    tile2520 tile2524))) (join (p := cell) (o := 2528) (a := 16) (b := 16)
    (join (p := cell) (o := 2528) (a := 8) (b := 8)
    (join (p := cell) (o := 2528) (a := 4) (b := 4)
    tile2528 tile2532) (join (p := cell) (o := 2536) (a := 4) (b := 4)
    tile2536 tile2540)) (join (p := cell) (o := 2544) (a := 8) (b := 8)
    (join (p := cell) (o := 2544) (a := 4) (b := 4)
    tile2544 tile2548) (join (p := cell) (o := 2552) (a := 4) (b := 4)
    tile2552 tile2556))))

end DeletionCapacity.Upper.High
