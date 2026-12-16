import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t384 : ∀ j : Fin 8, cell (384+j.val) :=
  tile packed_sound 384 8 (by decide +kernel)
private theorem t392 : ∀ j : Fin 8, cell (392+j.val) :=
  tile packed_sound 392 8 (by decide +kernel)
private theorem t400 : ∀ j : Fin 8, cell (400+j.val) :=
  tile packed_sound 400 8 (by decide +kernel)
private theorem t408 : ∀ j : Fin 8, cell (408+j.val) :=
  tile packed_sound 408 8 (by decide +kernel)
private theorem t416 : ∀ j : Fin 8, cell (416+j.val) :=
  tile packed_sound 416 8 (by decide +kernel)
private theorem t424 : ∀ j : Fin 8, cell (424+j.val) :=
  tile packed_sound 424 8 (by decide +kernel)
private theorem t432 : ∀ j : Fin 8, cell (432+j.val) :=
  tile packed_sound 432 8 (by decide +kernel)
private theorem t440 : ∀ j : Fin 8, cell (440+j.val) :=
  tile packed_sound 440 8 (by decide +kernel)
private theorem t448 : ∀ j : Fin 8, cell (448+j.val) :=
  tile packed_sound 448 8 (by decide +kernel)
private theorem t456 : ∀ j : Fin 8, cell (456+j.val) :=
  tile packed_sound 456 8 (by decide +kernel)
private theorem t464 : ∀ j : Fin 8, cell (464+j.val) :=
  tile packed_sound 464 8 (by decide +kernel)
private theorem t472 : ∀ j : Fin 8, cell (472+j.val) :=
  tile packed_sound 472 8 (by decide +kernel)
private theorem t480 : ∀ j : Fin 8, cell (480+j.val) :=
  tile packed_sound 480 8 (by decide +kernel)
private theorem t488 : ∀ j : Fin 8, cell (488+j.val) :=
  tile packed_sound 488 8 (by decide +kernel)
private theorem t496 : ∀ j : Fin 8, cell (496+j.val) :=
  tile packed_sound 496 8 (by decide +kernel)
private theorem t504 : ∀ j : Fin 8, cell (504+j.val) :=
  tile packed_sound 504 8 (by decide +kernel)

theorem rows384 : ∀ j : Fin 128, cell (384+j.val) :=
  (join (p := cell) (o := 384) (a := 64) (b := 64)
    (join (p := cell) (o := 384) (a := 32) (b := 32)
    (join (p := cell) (o := 384) (a := 16) (b := 16)
    (join (p := cell) (o := 384) (a := 8) (b := 8)
    t384 t392) (join (p := cell) (o := 400) (a := 8) (b := 8)
    t400 t408)) (join (p := cell) (o := 416) (a := 16) (b := 16)
    (join (p := cell) (o := 416) (a := 8) (b := 8)
    t416 t424) (join (p := cell) (o := 432) (a := 8) (b := 8)
    t432 t440))) (join (p := cell) (o := 448) (a := 32) (b := 32)
    (join (p := cell) (o := 448) (a := 16) (b := 16)
    (join (p := cell) (o := 448) (a := 8) (b := 8)
    t448 t456) (join (p := cell) (o := 464) (a := 8) (b := 8)
    t464 t472)) (join (p := cell) (o := 480) (a := 16) (b := 16)
    (join (p := cell) (o := 480) (a := 8) (b := 8)
    t480 t488) (join (p := cell) (o := 496) (a := 8) (b := 8)
    t496 t504))))

end DeletionCapacity.Upper.BelowFifth
