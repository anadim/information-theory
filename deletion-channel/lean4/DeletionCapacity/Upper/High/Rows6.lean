import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile384 : ∀ j : Fin 4, cell (384 + j.val) :=
  tile sound 384 4 (by decide +kernel)
private theorem tile388 : ∀ j : Fin 4, cell (388 + j.val) :=
  tile sound 388 4 (by decide +kernel)
private theorem tile392 : ∀ j : Fin 4, cell (392 + j.val) :=
  tile sound 392 4 (by decide +kernel)
private theorem tile396 : ∀ j : Fin 4, cell (396 + j.val) :=
  tile sound 396 4 (by decide +kernel)
private theorem tile400 : ∀ j : Fin 4, cell (400 + j.val) :=
  tile sound 400 4 (by decide +kernel)
private theorem tile404 : ∀ j : Fin 4, cell (404 + j.val) :=
  tile sound 404 4 (by decide +kernel)
private theorem tile408 : ∀ j : Fin 4, cell (408 + j.val) :=
  tile sound 408 4 (by decide +kernel)
private theorem tile412 : ∀ j : Fin 4, cell (412 + j.val) :=
  tile sound 412 4 (by decide +kernel)
private theorem tile416 : ∀ j : Fin 4, cell (416 + j.val) :=
  tile sound 416 4 (by decide +kernel)
private theorem tile420 : ∀ j : Fin 4, cell (420 + j.val) :=
  tile sound 420 4 (by decide +kernel)
private theorem tile424 : ∀ j : Fin 4, cell (424 + j.val) :=
  tile sound 424 4 (by decide +kernel)
private theorem tile428 : ∀ j : Fin 4, cell (428 + j.val) :=
  tile sound 428 4 (by decide +kernel)
private theorem tile432 : ∀ j : Fin 4, cell (432 + j.val) :=
  tile sound 432 4 (by decide +kernel)
private theorem tile436 : ∀ j : Fin 4, cell (436 + j.val) :=
  tile sound 436 4 (by decide +kernel)
private theorem tile440 : ∀ j : Fin 4, cell (440 + j.val) :=
  tile sound 440 4 (by decide +kernel)
private theorem tile444 : ∀ j : Fin 4, cell (444 + j.val) :=
  tile sound 444 4 (by decide +kernel)

theorem block384 : ∀ j : Fin 64, cell (384 + j.val) :=
  (join (p := cell) (o := 384) (a := 32) (b := 32)
    (join (p := cell) (o := 384) (a := 16) (b := 16)
    (join (p := cell) (o := 384) (a := 8) (b := 8)
    (join (p := cell) (o := 384) (a := 4) (b := 4)
    tile384 tile388) (join (p := cell) (o := 392) (a := 4) (b := 4)
    tile392 tile396)) (join (p := cell) (o := 400) (a := 8) (b := 8)
    (join (p := cell) (o := 400) (a := 4) (b := 4)
    tile400 tile404) (join (p := cell) (o := 408) (a := 4) (b := 4)
    tile408 tile412))) (join (p := cell) (o := 416) (a := 16) (b := 16)
    (join (p := cell) (o := 416) (a := 8) (b := 8)
    (join (p := cell) (o := 416) (a := 4) (b := 4)
    tile416 tile420) (join (p := cell) (o := 424) (a := 4) (b := 4)
    tile424 tile428)) (join (p := cell) (o := 432) (a := 8) (b := 8)
    (join (p := cell) (o := 432) (a := 4) (b := 4)
    tile432 tile436) (join (p := cell) (o := 440) (a := 4) (b := 4)
    tile440 tile444))))

end DeletionCapacity.Upper.High
