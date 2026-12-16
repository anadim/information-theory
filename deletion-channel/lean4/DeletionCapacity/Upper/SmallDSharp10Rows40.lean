import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t2560 : ∀ j : Fin 4, cell (2560+j.val) :=
  tile sound 2560 4 (by decide +kernel)
private theorem t2564 : ∀ j : Fin 4, cell (2564+j.val) :=
  tile sound 2564 4 (by decide +kernel)
private theorem t2568 : ∀ j : Fin 4, cell (2568+j.val) :=
  tile sound 2568 4 (by decide +kernel)
private theorem t2572 : ∀ j : Fin 4, cell (2572+j.val) :=
  tile sound 2572 4 (by decide +kernel)
private theorem t2576 : ∀ j : Fin 4, cell (2576+j.val) :=
  tile sound 2576 4 (by decide +kernel)
private theorem t2580 : ∀ j : Fin 4, cell (2580+j.val) :=
  tile sound 2580 4 (by decide +kernel)
private theorem t2584 : ∀ j : Fin 4, cell (2584+j.val) :=
  tile sound 2584 4 (by decide +kernel)
private theorem t2588 : ∀ j : Fin 4, cell (2588+j.val) :=
  tile sound 2588 4 (by decide +kernel)
private theorem t2592 : ∀ j : Fin 4, cell (2592+j.val) :=
  tile sound 2592 4 (by decide +kernel)
private theorem t2596 : ∀ j : Fin 4, cell (2596+j.val) :=
  tile sound 2596 4 (by decide +kernel)
private theorem t2600 : ∀ j : Fin 4, cell (2600+j.val) :=
  tile sound 2600 4 (by decide +kernel)
private theorem t2604 : ∀ j : Fin 4, cell (2604+j.val) :=
  tile sound 2604 4 (by decide +kernel)
private theorem t2608 : ∀ j : Fin 4, cell (2608+j.val) :=
  tile sound 2608 4 (by decide +kernel)
private theorem t2612 : ∀ j : Fin 4, cell (2612+j.val) :=
  tile sound 2612 4 (by decide +kernel)
private theorem t2616 : ∀ j : Fin 4, cell (2616+j.val) :=
  tile sound 2616 4 (by decide +kernel)
private theorem t2620 : ∀ j : Fin 4, cell (2620+j.val) :=
  tile sound 2620 4 (by decide +kernel)

theorem rows2560 : ∀ j : Fin 64, cell (2560+j.val) :=
  (join (p := cell) (o := 2560) (a := 32) (b := 32)
    (join (p := cell) (o := 2560) (a := 16) (b := 16)
    (join (p := cell) (o := 2560) (a := 8) (b := 8)
    (join (p := cell) (o := 2560) (a := 4) (b := 4)
    t2560 t2564) (join (p := cell) (o := 2568) (a := 4) (b := 4)
    t2568 t2572)) (join (p := cell) (o := 2576) (a := 8) (b := 8)
    (join (p := cell) (o := 2576) (a := 4) (b := 4)
    t2576 t2580) (join (p := cell) (o := 2584) (a := 4) (b := 4)
    t2584 t2588))) (join (p := cell) (o := 2592) (a := 16) (b := 16)
    (join (p := cell) (o := 2592) (a := 8) (b := 8)
    (join (p := cell) (o := 2592) (a := 4) (b := 4)
    t2592 t2596) (join (p := cell) (o := 2600) (a := 4) (b := 4)
    t2600 t2604)) (join (p := cell) (o := 2608) (a := 8) (b := 8)
    (join (p := cell) (o := 2608) (a := 4) (b := 4)
    t2608 t2612) (join (p := cell) (o := 2616) (a := 4) (b := 4)
    t2616 t2620))))

end DeletionCapacity.Upper.SmallDSharp10
