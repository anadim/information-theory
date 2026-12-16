import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t384 : ∀ j : Fin 4, cell (384+j.val) :=
  tile sound 384 4 (by decide +kernel)
private theorem t388 : ∀ j : Fin 4, cell (388+j.val) :=
  tile sound 388 4 (by decide +kernel)
private theorem t392 : ∀ j : Fin 4, cell (392+j.val) :=
  tile sound 392 4 (by decide +kernel)
private theorem t396 : ∀ j : Fin 4, cell (396+j.val) :=
  tile sound 396 4 (by decide +kernel)
private theorem t400 : ∀ j : Fin 4, cell (400+j.val) :=
  tile sound 400 4 (by decide +kernel)
private theorem t404 : ∀ j : Fin 4, cell (404+j.val) :=
  tile sound 404 4 (by decide +kernel)
private theorem t408 : ∀ j : Fin 4, cell (408+j.val) :=
  tile sound 408 4 (by decide +kernel)
private theorem t412 : ∀ j : Fin 4, cell (412+j.val) :=
  tile sound 412 4 (by decide +kernel)
private theorem t416 : ∀ j : Fin 4, cell (416+j.val) :=
  tile sound 416 4 (by decide +kernel)
private theorem t420 : ∀ j : Fin 4, cell (420+j.val) :=
  tile sound 420 4 (by decide +kernel)
private theorem t424 : ∀ j : Fin 4, cell (424+j.val) :=
  tile sound 424 4 (by decide +kernel)
private theorem t428 : ∀ j : Fin 4, cell (428+j.val) :=
  tile sound 428 4 (by decide +kernel)
private theorem t432 : ∀ j : Fin 4, cell (432+j.val) :=
  tile sound 432 4 (by decide +kernel)
private theorem t436 : ∀ j : Fin 4, cell (436+j.val) :=
  tile sound 436 4 (by decide +kernel)
private theorem t440 : ∀ j : Fin 4, cell (440+j.val) :=
  tile sound 440 4 (by decide +kernel)
private theorem t444 : ∀ j : Fin 4, cell (444+j.val) :=
  tile sound 444 4 (by decide +kernel)

theorem rows384 : ∀ j : Fin 64, cell (384+j.val) :=
  (join (p := cell) (o := 384) (a := 32) (b := 32)
    (join (p := cell) (o := 384) (a := 16) (b := 16)
    (join (p := cell) (o := 384) (a := 8) (b := 8)
    (join (p := cell) (o := 384) (a := 4) (b := 4)
    t384 t388) (join (p := cell) (o := 392) (a := 4) (b := 4)
    t392 t396)) (join (p := cell) (o := 400) (a := 8) (b := 8)
    (join (p := cell) (o := 400) (a := 4) (b := 4)
    t400 t404) (join (p := cell) (o := 408) (a := 4) (b := 4)
    t408 t412))) (join (p := cell) (o := 416) (a := 16) (b := 16)
    (join (p := cell) (o := 416) (a := 8) (b := 8)
    (join (p := cell) (o := 416) (a := 4) (b := 4)
    t416 t420) (join (p := cell) (o := 424) (a := 4) (b := 4)
    t424 t428)) (join (p := cell) (o := 432) (a := 8) (b := 8)
    (join (p := cell) (o := 432) (a := 4) (b := 4)
    t432 t436) (join (p := cell) (o := 440) (a := 4) (b := 4)
    t440 t444))))

end DeletionCapacity.Upper.SmallDSharp10
