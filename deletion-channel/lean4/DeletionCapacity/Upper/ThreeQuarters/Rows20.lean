import DeletionCapacity.Upper.ThreeQuarters.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2560 : ∀ j : Fin 8, cell (2560+j.val) :=
  tile quick_sound 2560 8 (by decide +kernel)
private theorem t2568 : ∀ j : Fin 8, cell (2568+j.val) :=
  tile quick_sound 2568 8 (by decide +kernel)
private theorem t2576 : ∀ j : Fin 8, cell (2576+j.val) :=
  tile quick_sound 2576 8 (by decide +kernel)
private theorem t2584 : ∀ j : Fin 8, cell (2584+j.val) :=
  tile quick_sound 2584 8 (by decide +kernel)
private theorem t2592 : ∀ j : Fin 8, cell (2592+j.val) :=
  tile quick_sound 2592 8 (by decide +kernel)
private theorem t2600 : ∀ j : Fin 8, cell (2600+j.val) :=
  tile quick_sound 2600 8 (by decide +kernel)
private theorem t2608 : ∀ j : Fin 8, cell (2608+j.val) :=
  tile quick_sound 2608 8 (by decide +kernel)
private theorem t2616 : ∀ j : Fin 8, cell (2616+j.val) :=
  tile quick_sound 2616 8 (by decide +kernel)
private theorem t2624 : ∀ j : Fin 8, cell (2624+j.val) :=
  tile quick_sound 2624 8 (by decide +kernel)
private theorem t2632 : ∀ j : Fin 8, cell (2632+j.val) :=
  tile quick_sound 2632 8 (by decide +kernel)
private theorem t2640 : ∀ j : Fin 8, cell (2640+j.val) :=
  tile quick_sound 2640 8 (by decide +kernel)
private theorem t2648 : ∀ j : Fin 8, cell (2648+j.val) :=
  tile quick_sound 2648 8 (by decide +kernel)
private theorem t2656 : ∀ j : Fin 8, cell (2656+j.val) :=
  tile quick_sound 2656 8 (by decide +kernel)
private theorem t2664 : ∀ j : Fin 8, cell (2664+j.val) :=
  tile quick_sound 2664 8 (by decide +kernel)
private theorem t2672 : ∀ j : Fin 8, cell (2672+j.val) :=
  tile quick_sound 2672 8 (by decide +kernel)
private theorem t2680 : ∀ j : Fin 8, cell (2680+j.val) :=
  tile quick_sound 2680 8 (by decide +kernel)

theorem rows2560 : ∀ j : Fin 128, cell (2560+j.val) :=
  (join (p := cell) (o := 2560) (a := 64) (b := 64)
    (join (p := cell) (o := 2560) (a := 32) (b := 32)
    (join (p := cell) (o := 2560) (a := 16) (b := 16)
    (join (p := cell) (o := 2560) (a := 8) (b := 8)
    t2560 t2568) (join (p := cell) (o := 2576) (a := 8) (b := 8)
    t2576 t2584)) (join (p := cell) (o := 2592) (a := 16) (b := 16)
    (join (p := cell) (o := 2592) (a := 8) (b := 8)
    t2592 t2600) (join (p := cell) (o := 2608) (a := 8) (b := 8)
    t2608 t2616))) (join (p := cell) (o := 2624) (a := 32) (b := 32)
    (join (p := cell) (o := 2624) (a := 16) (b := 16)
    (join (p := cell) (o := 2624) (a := 8) (b := 8)
    t2624 t2632) (join (p := cell) (o := 2640) (a := 8) (b := 8)
    t2640 t2648)) (join (p := cell) (o := 2656) (a := 16) (b := 16)
    (join (p := cell) (o := 2656) (a := 8) (b := 8)
    t2656 t2664) (join (p := cell) (o := 2672) (a := 8) (b := 8)
    t2672 t2680))))

end DeletionCapacity.Upper.ThreeQuarters
