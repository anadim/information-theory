import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3456 : ∀ j : Fin 4, cell (3456+j.val) :=
  tile sound 3456 4 (by decide +kernel)
private theorem t3460 : ∀ j : Fin 4, cell (3460+j.val) :=
  tile sound 3460 4 (by decide +kernel)
private theorem t3464 : ∀ j : Fin 4, cell (3464+j.val) :=
  tile sound 3464 4 (by decide +kernel)
private theorem t3468 : ∀ j : Fin 4, cell (3468+j.val) :=
  tile sound 3468 4 (by decide +kernel)
private theorem t3472 : ∀ j : Fin 4, cell (3472+j.val) :=
  tile sound 3472 4 (by decide +kernel)
private theorem t3476 : ∀ j : Fin 4, cell (3476+j.val) :=
  tile sound 3476 4 (by decide +kernel)
private theorem t3480 : ∀ j : Fin 4, cell (3480+j.val) :=
  tile sound 3480 4 (by decide +kernel)
private theorem t3484 : ∀ j : Fin 4, cell (3484+j.val) :=
  tile sound 3484 4 (by decide +kernel)
private theorem t3488 : ∀ j : Fin 4, cell (3488+j.val) :=
  tile sound 3488 4 (by decide +kernel)
private theorem t3492 : ∀ j : Fin 4, cell (3492+j.val) :=
  tile sound 3492 4 (by decide +kernel)
private theorem t3496 : ∀ j : Fin 4, cell (3496+j.val) :=
  tile sound 3496 4 (by decide +kernel)
private theorem t3500 : ∀ j : Fin 4, cell (3500+j.val) :=
  tile sound 3500 4 (by decide +kernel)
private theorem t3504 : ∀ j : Fin 4, cell (3504+j.val) :=
  tile sound 3504 4 (by decide +kernel)
private theorem t3508 : ∀ j : Fin 4, cell (3508+j.val) :=
  tile sound 3508 4 (by decide +kernel)
private theorem t3512 : ∀ j : Fin 4, cell (3512+j.val) :=
  tile sound 3512 4 (by decide +kernel)
private theorem t3516 : ∀ j : Fin 4, cell (3516+j.val) :=
  tile sound 3516 4 (by decide +kernel)

theorem rows3456 : ∀ j : Fin 64, cell (3456+j.val) :=
  (join (p := cell) (o := 3456) (a := 32) (b := 32)
    (join (p := cell) (o := 3456) (a := 16) (b := 16)
    (join (p := cell) (o := 3456) (a := 8) (b := 8)
    (join (p := cell) (o := 3456) (a := 4) (b := 4)
    t3456 t3460) (join (p := cell) (o := 3464) (a := 4) (b := 4)
    t3464 t3468)) (join (p := cell) (o := 3472) (a := 8) (b := 8)
    (join (p := cell) (o := 3472) (a := 4) (b := 4)
    t3472 t3476) (join (p := cell) (o := 3480) (a := 4) (b := 4)
    t3480 t3484))) (join (p := cell) (o := 3488) (a := 16) (b := 16)
    (join (p := cell) (o := 3488) (a := 8) (b := 8)
    (join (p := cell) (o := 3488) (a := 4) (b := 4)
    t3488 t3492) (join (p := cell) (o := 3496) (a := 4) (b := 4)
    t3496 t3500)) (join (p := cell) (o := 3504) (a := 8) (b := 8)
    (join (p := cell) (o := 3504) (a := 4) (b := 4)
    t3504 t3508) (join (p := cell) (o := 3512) (a := 4) (b := 4)
    t3512 t3516))))

end DeletionCapacity.Upper.SmallDSharp05
