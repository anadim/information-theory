import DeletionCapacity.Upper.ThreeQuarters.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2688 : ∀ j : Fin 8, cell (2688+j.val) :=
  tile quick_sound 2688 8 (by decide +kernel)
private theorem t2696 : ∀ j : Fin 8, cell (2696+j.val) :=
  tile quick_sound 2696 8 (by decide +kernel)
private theorem t2704 : ∀ j : Fin 8, cell (2704+j.val) :=
  tile quick_sound 2704 8 (by decide +kernel)
private theorem t2712 : ∀ j : Fin 8, cell (2712+j.val) :=
  tile quick_sound 2712 8 (by decide +kernel)
private theorem t2720 : ∀ j : Fin 8, cell (2720+j.val) :=
  tile quick_sound 2720 8 (by decide +kernel)
private theorem t2728 : ∀ j : Fin 8, cell (2728+j.val) :=
  tile quick_sound 2728 8 (by decide +kernel)
private theorem t2736 : ∀ j : Fin 8, cell (2736+j.val) :=
  tile quick_sound 2736 8 (by decide +kernel)
private theorem t2744 : ∀ j : Fin 8, cell (2744+j.val) :=
  tile quick_sound 2744 8 (by decide +kernel)
private theorem t2752 : ∀ j : Fin 8, cell (2752+j.val) :=
  tile quick_sound 2752 8 (by decide +kernel)
private theorem t2760 : ∀ j : Fin 8, cell (2760+j.val) :=
  tile quick_sound 2760 8 (by decide +kernel)
private theorem t2768 : ∀ j : Fin 8, cell (2768+j.val) :=
  tile quick_sound 2768 8 (by decide +kernel)
private theorem t2776 : ∀ j : Fin 8, cell (2776+j.val) :=
  tile quick_sound 2776 8 (by decide +kernel)
private theorem t2784 : ∀ j : Fin 8, cell (2784+j.val) :=
  tile quick_sound 2784 8 (by decide +kernel)
private theorem t2792 : ∀ j : Fin 8, cell (2792+j.val) :=
  tile quick_sound 2792 8 (by decide +kernel)
private theorem t2800 : ∀ j : Fin 8, cell (2800+j.val) :=
  tile quick_sound 2800 8 (by decide +kernel)
private theorem t2808 : ∀ j : Fin 8, cell (2808+j.val) :=
  tile quick_sound 2808 8 (by decide +kernel)

theorem rows2688 : ∀ j : Fin 128, cell (2688+j.val) :=
  (join (p := cell) (o := 2688) (a := 64) (b := 64)
    (join (p := cell) (o := 2688) (a := 32) (b := 32)
    (join (p := cell) (o := 2688) (a := 16) (b := 16)
    (join (p := cell) (o := 2688) (a := 8) (b := 8)
    t2688 t2696) (join (p := cell) (o := 2704) (a := 8) (b := 8)
    t2704 t2712)) (join (p := cell) (o := 2720) (a := 16) (b := 16)
    (join (p := cell) (o := 2720) (a := 8) (b := 8)
    t2720 t2728) (join (p := cell) (o := 2736) (a := 8) (b := 8)
    t2736 t2744))) (join (p := cell) (o := 2752) (a := 32) (b := 32)
    (join (p := cell) (o := 2752) (a := 16) (b := 16)
    (join (p := cell) (o := 2752) (a := 8) (b := 8)
    t2752 t2760) (join (p := cell) (o := 2768) (a := 8) (b := 8)
    t2768 t2776)) (join (p := cell) (o := 2784) (a := 16) (b := 16)
    (join (p := cell) (o := 2784) (a := 8) (b := 8)
    t2784 t2792) (join (p := cell) (o := 2800) (a := 8) (b := 8)
    t2800 t2808))))

end DeletionCapacity.Upper.ThreeQuarters
