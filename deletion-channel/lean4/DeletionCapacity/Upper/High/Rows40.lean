import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2560 : ∀ j : Fin 4, cell (2560 + j.val) :=
  tile sound 2560 4 (by decide +kernel)
private theorem tile2564 : ∀ j : Fin 4, cell (2564 + j.val) :=
  tile sound 2564 4 (by decide +kernel)
private theorem tile2568 : ∀ j : Fin 4, cell (2568 + j.val) :=
  tile sound 2568 4 (by decide +kernel)
private theorem tile2572 : ∀ j : Fin 4, cell (2572 + j.val) :=
  tile sound 2572 4 (by decide +kernel)
private theorem tile2576 : ∀ j : Fin 4, cell (2576 + j.val) :=
  tile sound 2576 4 (by decide +kernel)
private theorem tile2580 : ∀ j : Fin 4, cell (2580 + j.val) :=
  tile sound 2580 4 (by decide +kernel)
private theorem tile2584 : ∀ j : Fin 4, cell (2584 + j.val) :=
  tile sound 2584 4 (by decide +kernel)
private theorem tile2588 : ∀ j : Fin 4, cell (2588 + j.val) :=
  tile sound 2588 4 (by decide +kernel)
private theorem tile2592 : ∀ j : Fin 4, cell (2592 + j.val) :=
  tile sound 2592 4 (by decide +kernel)
private theorem tile2596 : ∀ j : Fin 4, cell (2596 + j.val) :=
  tile sound 2596 4 (by decide +kernel)
private theorem tile2600 : ∀ j : Fin 4, cell (2600 + j.val) :=
  tile sound 2600 4 (by decide +kernel)
private theorem tile2604 : ∀ j : Fin 4, cell (2604 + j.val) :=
  tile sound 2604 4 (by decide +kernel)
private theorem tile2608 : ∀ j : Fin 4, cell (2608 + j.val) :=
  tile sound 2608 4 (by decide +kernel)
private theorem tile2612 : ∀ j : Fin 4, cell (2612 + j.val) :=
  tile sound 2612 4 (by decide +kernel)
private theorem tile2616 : ∀ j : Fin 4, cell (2616 + j.val) :=
  tile sound 2616 4 (by decide +kernel)
private theorem tile2620 : ∀ j : Fin 4, cell (2620 + j.val) :=
  tile sound 2620 4 (by decide +kernel)

theorem block2560 : ∀ j : Fin 64, cell (2560 + j.val) :=
  (join (p := cell) (o := 2560) (a := 32) (b := 32)
    (join (p := cell) (o := 2560) (a := 16) (b := 16)
    (join (p := cell) (o := 2560) (a := 8) (b := 8)
    (join (p := cell) (o := 2560) (a := 4) (b := 4)
    tile2560 tile2564) (join (p := cell) (o := 2568) (a := 4) (b := 4)
    tile2568 tile2572)) (join (p := cell) (o := 2576) (a := 8) (b := 8)
    (join (p := cell) (o := 2576) (a := 4) (b := 4)
    tile2576 tile2580) (join (p := cell) (o := 2584) (a := 4) (b := 4)
    tile2584 tile2588))) (join (p := cell) (o := 2592) (a := 16) (b := 16)
    (join (p := cell) (o := 2592) (a := 8) (b := 8)
    (join (p := cell) (o := 2592) (a := 4) (b := 4)
    tile2592 tile2596) (join (p := cell) (o := 2600) (a := 4) (b := 4)
    tile2600 tile2604)) (join (p := cell) (o := 2608) (a := 8) (b := 8)
    (join (p := cell) (o := 2608) (a := 4) (b := 4)
    tile2608 tile2612) (join (p := cell) (o := 2616) (a := 4) (b := 4)
    tile2616 tile2620))))

end DeletionCapacity.Upper.High
