import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3520 : ∀ j : Fin 4, cell (3520+j.val) :=
  tile sound 3520 4 (by decide +kernel)
private theorem t3524 : ∀ j : Fin 4, cell (3524+j.val) :=
  tile sound 3524 4 (by decide +kernel)
private theorem t3528 : ∀ j : Fin 4, cell (3528+j.val) :=
  tile sound 3528 4 (by decide +kernel)
private theorem t3532 : ∀ j : Fin 4, cell (3532+j.val) :=
  tile sound 3532 4 (by decide +kernel)
private theorem t3536 : ∀ j : Fin 4, cell (3536+j.val) :=
  tile sound 3536 4 (by decide +kernel)
private theorem t3540 : ∀ j : Fin 4, cell (3540+j.val) :=
  tile sound 3540 4 (by decide +kernel)
private theorem t3544 : ∀ j : Fin 4, cell (3544+j.val) :=
  tile sound 3544 4 (by decide +kernel)
private theorem t3548 : ∀ j : Fin 4, cell (3548+j.val) :=
  tile sound 3548 4 (by decide +kernel)
private theorem t3552 : ∀ j : Fin 4, cell (3552+j.val) :=
  tile sound 3552 4 (by decide +kernel)
private theorem t3556 : ∀ j : Fin 4, cell (3556+j.val) :=
  tile sound 3556 4 (by decide +kernel)
private theorem t3560 : ∀ j : Fin 4, cell (3560+j.val) :=
  tile sound 3560 4 (by decide +kernel)
private theorem t3564 : ∀ j : Fin 4, cell (3564+j.val) :=
  tile sound 3564 4 (by decide +kernel)
private theorem t3568 : ∀ j : Fin 4, cell (3568+j.val) :=
  tile sound 3568 4 (by decide +kernel)
private theorem t3572 : ∀ j : Fin 4, cell (3572+j.val) :=
  tile sound 3572 4 (by decide +kernel)
private theorem t3576 : ∀ j : Fin 4, cell (3576+j.val) :=
  tile sound 3576 4 (by decide +kernel)
private theorem t3580 : ∀ j : Fin 4, cell (3580+j.val) :=
  tile sound 3580 4 (by decide +kernel)

theorem rows3520 : ∀ j : Fin 64, cell (3520+j.val) :=
  (join (p := cell) (o := 3520) (a := 32) (b := 32)
    (join (p := cell) (o := 3520) (a := 16) (b := 16)
    (join (p := cell) (o := 3520) (a := 8) (b := 8)
    (join (p := cell) (o := 3520) (a := 4) (b := 4)
    t3520 t3524) (join (p := cell) (o := 3528) (a := 4) (b := 4)
    t3528 t3532)) (join (p := cell) (o := 3536) (a := 8) (b := 8)
    (join (p := cell) (o := 3536) (a := 4) (b := 4)
    t3536 t3540) (join (p := cell) (o := 3544) (a := 4) (b := 4)
    t3544 t3548))) (join (p := cell) (o := 3552) (a := 16) (b := 16)
    (join (p := cell) (o := 3552) (a := 8) (b := 8)
    (join (p := cell) (o := 3552) (a := 4) (b := 4)
    t3552 t3556) (join (p := cell) (o := 3560) (a := 4) (b := 4)
    t3560 t3564)) (join (p := cell) (o := 3568) (a := 8) (b := 8)
    (join (p := cell) (o := 3568) (a := 4) (b := 4)
    t3568 t3572) (join (p := cell) (o := 3576) (a := 4) (b := 4)
    t3576 t3580))))

end DeletionCapacity.Upper.SmallDSharp10
