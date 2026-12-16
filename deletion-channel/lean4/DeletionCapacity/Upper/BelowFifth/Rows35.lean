import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4480 : ∀ j : Fin 8, cell (4480+j.val) :=
  tile wide_sound 4480 8 (by decide +kernel)
private theorem t4488 : ∀ j : Fin 8, cell (4488+j.val) :=
  tile wide_sound 4488 8 (by decide +kernel)
private theorem t4496 : ∀ j : Fin 8, cell (4496+j.val) :=
  tile wide_sound 4496 8 (by decide +kernel)
private theorem t4504 : ∀ j : Fin 8, cell (4504+j.val) :=
  tile wide_sound 4504 8 (by decide +kernel)
private theorem t4512 : ∀ j : Fin 8, cell (4512+j.val) :=
  tile wide_sound 4512 8 (by decide +kernel)
private theorem t4520 : ∀ j : Fin 8, cell (4520+j.val) :=
  tile wide_sound 4520 8 (by decide +kernel)
private theorem t4528 : ∀ j : Fin 8, cell (4528+j.val) :=
  tile wide_sound 4528 8 (by decide +kernel)
private theorem t4536 : ∀ j : Fin 8, cell (4536+j.val) :=
  tile wide_sound 4536 8 (by decide +kernel)
private theorem t4544 : ∀ j : Fin 8, cell (4544+j.val) :=
  tile wide_sound 4544 8 (by decide +kernel)
private theorem t4552 : ∀ j : Fin 8, cell (4552+j.val) :=
  tile wide_sound 4552 8 (by decide +kernel)
private theorem t4560 : ∀ j : Fin 8, cell (4560+j.val) :=
  tile wide_sound 4560 8 (by decide +kernel)
private theorem t4568 : ∀ j : Fin 8, cell (4568+j.val) :=
  tile wide_sound 4568 8 (by decide +kernel)
private theorem t4576 : ∀ j : Fin 8, cell (4576+j.val) :=
  tile wide_sound 4576 8 (by decide +kernel)
private theorem t4584 : ∀ j : Fin 8, cell (4584+j.val) :=
  tile wide_sound 4584 8 (by decide +kernel)
private theorem t4592 : ∀ j : Fin 8, cell (4592+j.val) :=
  tile wide_sound 4592 8 (by decide +kernel)
private theorem t4600 : ∀ j : Fin 8, cell (4600+j.val) :=
  tile wide_sound 4600 8 (by decide +kernel)

theorem rows4480 : ∀ j : Fin 128, cell (4480+j.val) :=
  (join (p := cell) (o := 4480) (a := 64) (b := 64)
    (join (p := cell) (o := 4480) (a := 32) (b := 32)
    (join (p := cell) (o := 4480) (a := 16) (b := 16)
    (join (p := cell) (o := 4480) (a := 8) (b := 8)
    t4480 t4488) (join (p := cell) (o := 4496) (a := 8) (b := 8)
    t4496 t4504)) (join (p := cell) (o := 4512) (a := 16) (b := 16)
    (join (p := cell) (o := 4512) (a := 8) (b := 8)
    t4512 t4520) (join (p := cell) (o := 4528) (a := 8) (b := 8)
    t4528 t4536))) (join (p := cell) (o := 4544) (a := 32) (b := 32)
    (join (p := cell) (o := 4544) (a := 16) (b := 16)
    (join (p := cell) (o := 4544) (a := 8) (b := 8)
    t4544 t4552) (join (p := cell) (o := 4560) (a := 8) (b := 8)
    t4560 t4568)) (join (p := cell) (o := 4576) (a := 16) (b := 16)
    (join (p := cell) (o := 4576) (a := 8) (b := 8)
    t4576 t4584) (join (p := cell) (o := 4592) (a := 8) (b := 8)
    t4592 t4600))))

end DeletionCapacity.Upper.BelowFifth
