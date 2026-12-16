import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2432 : ∀ j : Fin 4, cell (2432 + j.val) :=
  tile sound 2432 4 (by decide +kernel)
private theorem tile2436 : ∀ j : Fin 4, cell (2436 + j.val) :=
  tile sound 2436 4 (by decide +kernel)
private theorem tile2440 : ∀ j : Fin 4, cell (2440 + j.val) :=
  tile sound 2440 4 (by decide +kernel)
private theorem tile2444 : ∀ j : Fin 4, cell (2444 + j.val) :=
  tile sound 2444 4 (by decide +kernel)
private theorem tile2448 : ∀ j : Fin 4, cell (2448 + j.val) :=
  tile sound 2448 4 (by decide +kernel)
private theorem tile2452 : ∀ j : Fin 4, cell (2452 + j.val) :=
  tile sound 2452 4 (by decide +kernel)
private theorem tile2456 : ∀ j : Fin 4, cell (2456 + j.val) :=
  tile sound 2456 4 (by decide +kernel)
private theorem tile2460 : ∀ j : Fin 4, cell (2460 + j.val) :=
  tile sound 2460 4 (by decide +kernel)
private theorem tile2464 : ∀ j : Fin 4, cell (2464 + j.val) :=
  tile sound 2464 4 (by decide +kernel)
private theorem tile2468 : ∀ j : Fin 4, cell (2468 + j.val) :=
  tile sound 2468 4 (by decide +kernel)
private theorem tile2472 : ∀ j : Fin 4, cell (2472 + j.val) :=
  tile sound 2472 4 (by decide +kernel)
private theorem tile2476 : ∀ j : Fin 4, cell (2476 + j.val) :=
  tile sound 2476 4 (by decide +kernel)
private theorem tile2480 : ∀ j : Fin 4, cell (2480 + j.val) :=
  tile sound 2480 4 (by decide +kernel)
private theorem tile2484 : ∀ j : Fin 4, cell (2484 + j.val) :=
  tile sound 2484 4 (by decide +kernel)
private theorem tile2488 : ∀ j : Fin 4, cell (2488 + j.val) :=
  tile sound 2488 4 (by decide +kernel)
private theorem tile2492 : ∀ j : Fin 4, cell (2492 + j.val) :=
  tile sound 2492 4 (by decide +kernel)

theorem block2432 : ∀ j : Fin 64, cell (2432 + j.val) :=
  (join (p := cell) (o := 2432) (a := 32) (b := 32)
    (join (p := cell) (o := 2432) (a := 16) (b := 16)
    (join (p := cell) (o := 2432) (a := 8) (b := 8)
    (join (p := cell) (o := 2432) (a := 4) (b := 4)
    tile2432 tile2436) (join (p := cell) (o := 2440) (a := 4) (b := 4)
    tile2440 tile2444)) (join (p := cell) (o := 2448) (a := 8) (b := 8)
    (join (p := cell) (o := 2448) (a := 4) (b := 4)
    tile2448 tile2452) (join (p := cell) (o := 2456) (a := 4) (b := 4)
    tile2456 tile2460))) (join (p := cell) (o := 2464) (a := 16) (b := 16)
    (join (p := cell) (o := 2464) (a := 8) (b := 8)
    (join (p := cell) (o := 2464) (a := 4) (b := 4)
    tile2464 tile2468) (join (p := cell) (o := 2472) (a := 4) (b := 4)
    tile2472 tile2476)) (join (p := cell) (o := 2480) (a := 8) (b := 8)
    (join (p := cell) (o := 2480) (a := 4) (b := 4)
    tile2480 tile2484) (join (p := cell) (o := 2488) (a := 4) (b := 4)
    tile2488 tile2492))))

end DeletionCapacity.Upper.High
