import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3456 : ∀ j : Fin 8, cell (3456+j.val) :=
  tile wide_sound 3456 8 (by decide +kernel)
private theorem t3464 : ∀ j : Fin 8, cell (3464+j.val) :=
  tile wide_sound 3464 8 (by decide +kernel)
private theorem t3472 : ∀ j : Fin 8, cell (3472+j.val) :=
  tile wide_sound 3472 8 (by decide +kernel)
private theorem t3480 : ∀ j : Fin 8, cell (3480+j.val) :=
  tile wide_sound 3480 8 (by decide +kernel)
private theorem t3488 : ∀ j : Fin 8, cell (3488+j.val) :=
  tile wide_sound 3488 8 (by decide +kernel)
private theorem t3496 : ∀ j : Fin 8, cell (3496+j.val) :=
  tile wide_sound 3496 8 (by decide +kernel)
private theorem t3504 : ∀ j : Fin 8, cell (3504+j.val) :=
  tile wide_sound 3504 8 (by decide +kernel)
private theorem t3512 : ∀ j : Fin 8, cell (3512+j.val) :=
  tile wide_sound 3512 8 (by decide +kernel)
private theorem t3520 : ∀ j : Fin 8, cell (3520+j.val) :=
  tile wide_sound 3520 8 (by decide +kernel)
private theorem t3528 : ∀ j : Fin 8, cell (3528+j.val) :=
  tile wide_sound 3528 8 (by decide +kernel)
private theorem t3536 : ∀ j : Fin 8, cell (3536+j.val) :=
  tile wide_sound 3536 8 (by decide +kernel)
private theorem t3544 : ∀ j : Fin 8, cell (3544+j.val) :=
  tile wide_sound 3544 8 (by decide +kernel)
private theorem t3552 : ∀ j : Fin 8, cell (3552+j.val) :=
  tile wide_sound 3552 8 (by decide +kernel)
private theorem t3560 : ∀ j : Fin 8, cell (3560+j.val) :=
  tile wide_sound 3560 8 (by decide +kernel)
private theorem t3568 : ∀ j : Fin 8, cell (3568+j.val) :=
  tile wide_sound 3568 8 (by decide +kernel)
private theorem t3576 : ∀ j : Fin 8, cell (3576+j.val) :=
  tile wide_sound 3576 8 (by decide +kernel)

theorem rows3456 : ∀ j : Fin 128, cell (3456+j.val) :=
  (join (p := cell) (o := 3456) (a := 64) (b := 64)
    (join (p := cell) (o := 3456) (a := 32) (b := 32)
    (join (p := cell) (o := 3456) (a := 16) (b := 16)
    (join (p := cell) (o := 3456) (a := 8) (b := 8)
    t3456 t3464) (join (p := cell) (o := 3472) (a := 8) (b := 8)
    t3472 t3480)) (join (p := cell) (o := 3488) (a := 16) (b := 16)
    (join (p := cell) (o := 3488) (a := 8) (b := 8)
    t3488 t3496) (join (p := cell) (o := 3504) (a := 8) (b := 8)
    t3504 t3512))) (join (p := cell) (o := 3520) (a := 32) (b := 32)
    (join (p := cell) (o := 3520) (a := 16) (b := 16)
    (join (p := cell) (o := 3520) (a := 8) (b := 8)
    t3520 t3528) (join (p := cell) (o := 3536) (a := 8) (b := 8)
    t3536 t3544)) (join (p := cell) (o := 3552) (a := 16) (b := 16)
    (join (p := cell) (o := 3552) (a := 8) (b := 8)
    t3552 t3560) (join (p := cell) (o := 3568) (a := 8) (b := 8)
    t3568 t3576))))

end DeletionCapacity.Upper.BelowFifth
