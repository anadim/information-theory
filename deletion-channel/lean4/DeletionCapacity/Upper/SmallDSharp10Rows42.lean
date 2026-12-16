import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t2688 : ∀ j : Fin 4, cell (2688+j.val) :=
  tile sound 2688 4 (by decide +kernel)
private theorem t2692 : ∀ j : Fin 4, cell (2692+j.val) :=
  tile sound 2692 4 (by decide +kernel)
private theorem t2696 : ∀ j : Fin 4, cell (2696+j.val) :=
  tile sound 2696 4 (by decide +kernel)
private theorem t2700 : ∀ j : Fin 4, cell (2700+j.val) :=
  tile sound 2700 4 (by decide +kernel)
private theorem t2704 : ∀ j : Fin 4, cell (2704+j.val) :=
  tile sound 2704 4 (by decide +kernel)
private theorem t2708 : ∀ j : Fin 4, cell (2708+j.val) :=
  tile sound 2708 4 (by decide +kernel)
private theorem t2712 : ∀ j : Fin 4, cell (2712+j.val) :=
  tile sound 2712 4 (by decide +kernel)
private theorem t2716 : ∀ j : Fin 4, cell (2716+j.val) :=
  tile sound 2716 4 (by decide +kernel)
private theorem t2720 : ∀ j : Fin 4, cell (2720+j.val) :=
  tile sound 2720 4 (by decide +kernel)
private theorem t2724 : ∀ j : Fin 4, cell (2724+j.val) :=
  tile sound 2724 4 (by decide +kernel)
private theorem t2728 : ∀ j : Fin 4, cell (2728+j.val) :=
  tile sound 2728 4 (by decide +kernel)
private theorem t2732 : ∀ j : Fin 4, cell (2732+j.val) :=
  tile sound 2732 4 (by decide +kernel)
private theorem t2736 : ∀ j : Fin 4, cell (2736+j.val) :=
  tile sound 2736 4 (by decide +kernel)
private theorem t2740 : ∀ j : Fin 4, cell (2740+j.val) :=
  tile sound 2740 4 (by decide +kernel)
private theorem t2744 : ∀ j : Fin 4, cell (2744+j.val) :=
  tile sound 2744 4 (by decide +kernel)
private theorem t2748 : ∀ j : Fin 4, cell (2748+j.val) :=
  tile sound 2748 4 (by decide +kernel)

theorem rows2688 : ∀ j : Fin 64, cell (2688+j.val) :=
  (join (p := cell) (o := 2688) (a := 32) (b := 32)
    (join (p := cell) (o := 2688) (a := 16) (b := 16)
    (join (p := cell) (o := 2688) (a := 8) (b := 8)
    (join (p := cell) (o := 2688) (a := 4) (b := 4)
    t2688 t2692) (join (p := cell) (o := 2696) (a := 4) (b := 4)
    t2696 t2700)) (join (p := cell) (o := 2704) (a := 8) (b := 8)
    (join (p := cell) (o := 2704) (a := 4) (b := 4)
    t2704 t2708) (join (p := cell) (o := 2712) (a := 4) (b := 4)
    t2712 t2716))) (join (p := cell) (o := 2720) (a := 16) (b := 16)
    (join (p := cell) (o := 2720) (a := 8) (b := 8)
    (join (p := cell) (o := 2720) (a := 4) (b := 4)
    t2720 t2724) (join (p := cell) (o := 2728) (a := 4) (b := 4)
    t2728 t2732)) (join (p := cell) (o := 2736) (a := 8) (b := 8)
    (join (p := cell) (o := 2736) (a := 4) (b := 4)
    t2736 t2740) (join (p := cell) (o := 2744) (a := 4) (b := 4)
    t2744 t2748))))

end DeletionCapacity.Upper.SmallDSharp10
