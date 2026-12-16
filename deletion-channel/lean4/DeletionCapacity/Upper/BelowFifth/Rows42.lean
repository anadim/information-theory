import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5376 : ∀ j : Fin 8, cell (5376+j.val) :=
  tile wide_sound 5376 8 (by decide +kernel)
private theorem t5384 : ∀ j : Fin 8, cell (5384+j.val) :=
  tile wide_sound 5384 8 (by decide +kernel)
private theorem t5392 : ∀ j : Fin 8, cell (5392+j.val) :=
  tile wide_sound 5392 8 (by decide +kernel)
private theorem t5400 : ∀ j : Fin 8, cell (5400+j.val) :=
  tile wide_sound 5400 8 (by decide +kernel)
private theorem t5408 : ∀ j : Fin 8, cell (5408+j.val) :=
  tile wide_sound 5408 8 (by decide +kernel)
private theorem t5416 : ∀ j : Fin 8, cell (5416+j.val) :=
  tile wide_sound 5416 8 (by decide +kernel)
private theorem t5424 : ∀ j : Fin 8, cell (5424+j.val) :=
  tile wide_sound 5424 8 (by decide +kernel)
private theorem t5432 : ∀ j : Fin 8, cell (5432+j.val) :=
  tile wide_sound 5432 8 (by decide +kernel)
private theorem t5440 : ∀ j : Fin 8, cell (5440+j.val) :=
  tile wide_sound 5440 8 (by decide +kernel)
private theorem t5448 : ∀ j : Fin 8, cell (5448+j.val) :=
  tile wide_sound 5448 8 (by decide +kernel)
private theorem t5456 : ∀ j : Fin 8, cell (5456+j.val) :=
  tile wide_sound 5456 8 (by decide +kernel)
private theorem t5464 : ∀ j : Fin 8, cell (5464+j.val) :=
  tile wide_sound 5464 8 (by decide +kernel)
private theorem t5472 : ∀ j : Fin 8, cell (5472+j.val) :=
  tile wide_sound 5472 8 (by decide +kernel)
private theorem t5480 : ∀ j : Fin 8, cell (5480+j.val) :=
  tile wide_sound 5480 8 (by decide +kernel)
private theorem t5488 : ∀ j : Fin 8, cell (5488+j.val) :=
  tile wide_sound 5488 8 (by decide +kernel)
private theorem t5496 : ∀ j : Fin 8, cell (5496+j.val) :=
  tile wide_sound 5496 8 (by decide +kernel)

theorem rows5376 : ∀ j : Fin 128, cell (5376+j.val) :=
  (join (p := cell) (o := 5376) (a := 64) (b := 64)
    (join (p := cell) (o := 5376) (a := 32) (b := 32)
    (join (p := cell) (o := 5376) (a := 16) (b := 16)
    (join (p := cell) (o := 5376) (a := 8) (b := 8)
    t5376 t5384) (join (p := cell) (o := 5392) (a := 8) (b := 8)
    t5392 t5400)) (join (p := cell) (o := 5408) (a := 16) (b := 16)
    (join (p := cell) (o := 5408) (a := 8) (b := 8)
    t5408 t5416) (join (p := cell) (o := 5424) (a := 8) (b := 8)
    t5424 t5432))) (join (p := cell) (o := 5440) (a := 32) (b := 32)
    (join (p := cell) (o := 5440) (a := 16) (b := 16)
    (join (p := cell) (o := 5440) (a := 8) (b := 8)
    t5440 t5448) (join (p := cell) (o := 5456) (a := 8) (b := 8)
    t5456 t5464)) (join (p := cell) (o := 5472) (a := 16) (b := 16)
    (join (p := cell) (o := 5472) (a := 8) (b := 8)
    t5472 t5480) (join (p := cell) (o := 5488) (a := 8) (b := 8)
    t5488 t5496))))

end DeletionCapacity.Upper.BelowFifth
