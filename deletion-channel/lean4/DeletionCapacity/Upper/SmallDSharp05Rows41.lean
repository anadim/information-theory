import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2624 : ∀ j : Fin 4, cell (2624+j.val) :=
  tile sound 2624 4 (by decide +kernel)
private theorem t2628 : ∀ j : Fin 4, cell (2628+j.val) :=
  tile sound 2628 4 (by decide +kernel)
private theorem t2632 : ∀ j : Fin 4, cell (2632+j.val) :=
  tile sound 2632 4 (by decide +kernel)
private theorem t2636 : ∀ j : Fin 4, cell (2636+j.val) :=
  tile sound 2636 4 (by decide +kernel)
private theorem t2640 : ∀ j : Fin 4, cell (2640+j.val) :=
  tile sound 2640 4 (by decide +kernel)
private theorem t2644 : ∀ j : Fin 4, cell (2644+j.val) :=
  tile sound 2644 4 (by decide +kernel)
private theorem t2648 : ∀ j : Fin 4, cell (2648+j.val) :=
  tile sound 2648 4 (by decide +kernel)
private theorem t2652 : ∀ j : Fin 4, cell (2652+j.val) :=
  tile sound 2652 4 (by decide +kernel)
private theorem t2656 : ∀ j : Fin 4, cell (2656+j.val) :=
  tile sound 2656 4 (by decide +kernel)
private theorem t2660 : ∀ j : Fin 4, cell (2660+j.val) :=
  tile sound 2660 4 (by decide +kernel)
private theorem t2664 : ∀ j : Fin 4, cell (2664+j.val) :=
  tile sound 2664 4 (by decide +kernel)
private theorem t2668 : ∀ j : Fin 4, cell (2668+j.val) :=
  tile sound 2668 4 (by decide +kernel)
private theorem t2672 : ∀ j : Fin 4, cell (2672+j.val) :=
  tile sound 2672 4 (by decide +kernel)
private theorem t2676 : ∀ j : Fin 4, cell (2676+j.val) :=
  tile sound 2676 4 (by decide +kernel)
private theorem t2680 : ∀ j : Fin 4, cell (2680+j.val) :=
  tile sound 2680 4 (by decide +kernel)
private theorem t2684 : ∀ j : Fin 4, cell (2684+j.val) :=
  tile sound 2684 4 (by decide +kernel)

theorem rows2624 : ∀ j : Fin 64, cell (2624+j.val) :=
  (join (p := cell) (o := 2624) (a := 32) (b := 32)
    (join (p := cell) (o := 2624) (a := 16) (b := 16)
    (join (p := cell) (o := 2624) (a := 8) (b := 8)
    (join (p := cell) (o := 2624) (a := 4) (b := 4)
    t2624 t2628) (join (p := cell) (o := 2632) (a := 4) (b := 4)
    t2632 t2636)) (join (p := cell) (o := 2640) (a := 8) (b := 8)
    (join (p := cell) (o := 2640) (a := 4) (b := 4)
    t2640 t2644) (join (p := cell) (o := 2648) (a := 4) (b := 4)
    t2648 t2652))) (join (p := cell) (o := 2656) (a := 16) (b := 16)
    (join (p := cell) (o := 2656) (a := 8) (b := 8)
    (join (p := cell) (o := 2656) (a := 4) (b := 4)
    t2656 t2660) (join (p := cell) (o := 2664) (a := 4) (b := 4)
    t2664 t2668)) (join (p := cell) (o := 2672) (a := 8) (b := 8)
    (join (p := cell) (o := 2672) (a := 4) (b := 4)
    t2672 t2676) (join (p := cell) (o := 2680) (a := 4) (b := 4)
    t2680 t2684))))

end DeletionCapacity.Upper.SmallDSharp05
