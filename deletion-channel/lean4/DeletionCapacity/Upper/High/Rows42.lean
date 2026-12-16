import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2688 : ∀ j : Fin 4, cell (2688 + j.val) :=
  tile sound 2688 4 (by decide +kernel)
private theorem tile2692 : ∀ j : Fin 4, cell (2692 + j.val) :=
  tile sound 2692 4 (by decide +kernel)
private theorem tile2696 : ∀ j : Fin 4, cell (2696 + j.val) :=
  tile sound 2696 4 (by decide +kernel)
private theorem tile2700 : ∀ j : Fin 4, cell (2700 + j.val) :=
  tile sound 2700 4 (by decide +kernel)
private theorem tile2704 : ∀ j : Fin 4, cell (2704 + j.val) :=
  tile sound 2704 4 (by decide +kernel)
private theorem tile2708 : ∀ j : Fin 4, cell (2708 + j.val) :=
  tile sound 2708 4 (by decide +kernel)
private theorem tile2712 : ∀ j : Fin 4, cell (2712 + j.val) :=
  tile sound 2712 4 (by decide +kernel)
private theorem tile2716 : ∀ j : Fin 4, cell (2716 + j.val) :=
  tile sound 2716 4 (by decide +kernel)
private theorem tile2720 : ∀ j : Fin 4, cell (2720 + j.val) :=
  tile sound 2720 4 (by decide +kernel)
private theorem tile2724 : ∀ j : Fin 4, cell (2724 + j.val) :=
  tile sound 2724 4 (by decide +kernel)
private theorem tile2728 : ∀ j : Fin 4, cell (2728 + j.val) :=
  tile sound 2728 4 (by decide +kernel)
private theorem tile2732 : ∀ j : Fin 4, cell (2732 + j.val) :=
  tile sound 2732 4 (by decide +kernel)
private theorem tile2736 : ∀ j : Fin 4, cell (2736 + j.val) :=
  tile sound 2736 4 (by decide +kernel)
private theorem tile2740 : ∀ j : Fin 4, cell (2740 + j.val) :=
  tile sound 2740 4 (by decide +kernel)
private theorem tile2744 : ∀ j : Fin 4, cell (2744 + j.val) :=
  tile sound 2744 4 (by decide +kernel)
private theorem tile2748 : ∀ j : Fin 4, cell (2748 + j.val) :=
  tile sound 2748 4 (by decide +kernel)

theorem block2688 : ∀ j : Fin 64, cell (2688 + j.val) :=
  (join (p := cell) (o := 2688) (a := 32) (b := 32)
    (join (p := cell) (o := 2688) (a := 16) (b := 16)
    (join (p := cell) (o := 2688) (a := 8) (b := 8)
    (join (p := cell) (o := 2688) (a := 4) (b := 4)
    tile2688 tile2692) (join (p := cell) (o := 2696) (a := 4) (b := 4)
    tile2696 tile2700)) (join (p := cell) (o := 2704) (a := 8) (b := 8)
    (join (p := cell) (o := 2704) (a := 4) (b := 4)
    tile2704 tile2708) (join (p := cell) (o := 2712) (a := 4) (b := 4)
    tile2712 tile2716))) (join (p := cell) (o := 2720) (a := 16) (b := 16)
    (join (p := cell) (o := 2720) (a := 8) (b := 8)
    (join (p := cell) (o := 2720) (a := 4) (b := 4)
    tile2720 tile2724) (join (p := cell) (o := 2728) (a := 4) (b := 4)
    tile2728 tile2732)) (join (p := cell) (o := 2736) (a := 8) (b := 8)
    (join (p := cell) (o := 2736) (a := 4) (b := 4)
    tile2736 tile2740) (join (p := cell) (o := 2744) (a := 4) (b := 4)
    tile2744 tile2748))))

end DeletionCapacity.Upper.High
