import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2624 : ∀ j : Fin 4, cell (2624 + j.val) :=
  tile sound 2624 4 (by decide +kernel)
private theorem tile2628 : ∀ j : Fin 4, cell (2628 + j.val) :=
  tile sound 2628 4 (by decide +kernel)
private theorem tile2632 : ∀ j : Fin 4, cell (2632 + j.val) :=
  tile sound 2632 4 (by decide +kernel)
private theorem tile2636 : ∀ j : Fin 4, cell (2636 + j.val) :=
  tile sound 2636 4 (by decide +kernel)
private theorem tile2640 : ∀ j : Fin 4, cell (2640 + j.val) :=
  tile sound 2640 4 (by decide +kernel)
private theorem tile2644 : ∀ j : Fin 4, cell (2644 + j.val) :=
  tile sound 2644 4 (by decide +kernel)
private theorem tile2648 : ∀ j : Fin 4, cell (2648 + j.val) :=
  tile sound 2648 4 (by decide +kernel)
private theorem tile2652 : ∀ j : Fin 4, cell (2652 + j.val) :=
  tile sound 2652 4 (by decide +kernel)
private theorem tile2656 : ∀ j : Fin 4, cell (2656 + j.val) :=
  tile sound 2656 4 (by decide +kernel)
private theorem tile2660 : ∀ j : Fin 4, cell (2660 + j.val) :=
  tile sound 2660 4 (by decide +kernel)
private theorem tile2664 : ∀ j : Fin 4, cell (2664 + j.val) :=
  tile sound 2664 4 (by decide +kernel)
private theorem tile2668 : ∀ j : Fin 4, cell (2668 + j.val) :=
  tile sound 2668 4 (by decide +kernel)
private theorem tile2672 : ∀ j : Fin 4, cell (2672 + j.val) :=
  tile sound 2672 4 (by decide +kernel)
private theorem tile2676 : ∀ j : Fin 4, cell (2676 + j.val) :=
  tile sound 2676 4 (by decide +kernel)
private theorem tile2680 : ∀ j : Fin 4, cell (2680 + j.val) :=
  tile sound 2680 4 (by decide +kernel)
private theorem tile2684 : ∀ j : Fin 4, cell (2684 + j.val) :=
  tile sound 2684 4 (by decide +kernel)

theorem block2624 : ∀ j : Fin 64, cell (2624 + j.val) :=
  (join (p := cell) (o := 2624) (a := 32) (b := 32)
    (join (p := cell) (o := 2624) (a := 16) (b := 16)
    (join (p := cell) (o := 2624) (a := 8) (b := 8)
    (join (p := cell) (o := 2624) (a := 4) (b := 4)
    tile2624 tile2628) (join (p := cell) (o := 2632) (a := 4) (b := 4)
    tile2632 tile2636)) (join (p := cell) (o := 2640) (a := 8) (b := 8)
    (join (p := cell) (o := 2640) (a := 4) (b := 4)
    tile2640 tile2644) (join (p := cell) (o := 2648) (a := 4) (b := 4)
    tile2648 tile2652))) (join (p := cell) (o := 2656) (a := 16) (b := 16)
    (join (p := cell) (o := 2656) (a := 8) (b := 8)
    (join (p := cell) (o := 2656) (a := 4) (b := 4)
    tile2656 tile2660) (join (p := cell) (o := 2664) (a := 4) (b := 4)
    tile2664 tile2668)) (join (p := cell) (o := 2672) (a := 8) (b := 8)
    (join (p := cell) (o := 2672) (a := 4) (b := 4)
    tile2672 tile2676) (join (p := cell) (o := 2680) (a := 4) (b := 4)
    tile2680 tile2684))))

end DeletionCapacity.Upper.High
