import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t448 : ∀ j : Fin 4, cell (448+j.val) :=
  tile sound 448 4 (by decide +kernel)
private theorem t452 : ∀ j : Fin 4, cell (452+j.val) :=
  tile sound 452 4 (by decide +kernel)
private theorem t456 : ∀ j : Fin 4, cell (456+j.val) :=
  tile sound 456 4 (by decide +kernel)
private theorem t460 : ∀ j : Fin 4, cell (460+j.val) :=
  tile sound 460 4 (by decide +kernel)
private theorem t464 : ∀ j : Fin 4, cell (464+j.val) :=
  tile sound 464 4 (by decide +kernel)
private theorem t468 : ∀ j : Fin 4, cell (468+j.val) :=
  tile sound 468 4 (by decide +kernel)
private theorem t472 : ∀ j : Fin 4, cell (472+j.val) :=
  tile sound 472 4 (by decide +kernel)
private theorem t476 : ∀ j : Fin 4, cell (476+j.val) :=
  tile sound 476 4 (by decide +kernel)
private theorem t480 : ∀ j : Fin 4, cell (480+j.val) :=
  tile sound 480 4 (by decide +kernel)
private theorem t484 : ∀ j : Fin 4, cell (484+j.val) :=
  tile sound 484 4 (by decide +kernel)
private theorem t488 : ∀ j : Fin 4, cell (488+j.val) :=
  tile sound 488 4 (by decide +kernel)
private theorem t492 : ∀ j : Fin 4, cell (492+j.val) :=
  tile sound 492 4 (by decide +kernel)
private theorem t496 : ∀ j : Fin 4, cell (496+j.val) :=
  tile sound 496 4 (by decide +kernel)
private theorem t500 : ∀ j : Fin 4, cell (500+j.val) :=
  tile sound 500 4 (by decide +kernel)
private theorem t504 : ∀ j : Fin 4, cell (504+j.val) :=
  tile sound 504 4 (by decide +kernel)
private theorem t508 : ∀ j : Fin 4, cell (508+j.val) :=
  tile sound 508 4 (by decide +kernel)

theorem rows448 : ∀ j : Fin 64, cell (448+j.val) :=
  (join (p := cell) (o := 448) (a := 32) (b := 32)
    (join (p := cell) (o := 448) (a := 16) (b := 16)
    (join (p := cell) (o := 448) (a := 8) (b := 8)
    (join (p := cell) (o := 448) (a := 4) (b := 4)
    t448 t452) (join (p := cell) (o := 456) (a := 4) (b := 4)
    t456 t460)) (join (p := cell) (o := 464) (a := 8) (b := 8)
    (join (p := cell) (o := 464) (a := 4) (b := 4)
    t464 t468) (join (p := cell) (o := 472) (a := 4) (b := 4)
    t472 t476))) (join (p := cell) (o := 480) (a := 16) (b := 16)
    (join (p := cell) (o := 480) (a := 8) (b := 8)
    (join (p := cell) (o := 480) (a := 4) (b := 4)
    t480 t484) (join (p := cell) (o := 488) (a := 4) (b := 4)
    t488 t492)) (join (p := cell) (o := 496) (a := 8) (b := 8)
    (join (p := cell) (o := 496) (a := 4) (b := 4)
    t496 t500) (join (p := cell) (o := 504) (a := 4) (b := 4)
    t504 t508))))

end DeletionCapacity.Upper.SmallDSharp10
