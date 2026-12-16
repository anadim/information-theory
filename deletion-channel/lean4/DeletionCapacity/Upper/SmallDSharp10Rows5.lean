import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t320 : ∀ j : Fin 4, cell (320+j.val) :=
  tile sound 320 4 (by decide +kernel)
private theorem t324 : ∀ j : Fin 4, cell (324+j.val) :=
  tile sound 324 4 (by decide +kernel)
private theorem t328 : ∀ j : Fin 4, cell (328+j.val) :=
  tile sound 328 4 (by decide +kernel)
private theorem t332 : ∀ j : Fin 4, cell (332+j.val) :=
  tile sound 332 4 (by decide +kernel)
private theorem t336 : ∀ j : Fin 4, cell (336+j.val) :=
  tile sound 336 4 (by decide +kernel)
private theorem t340 : ∀ j : Fin 4, cell (340+j.val) :=
  tile sound 340 4 (by decide +kernel)
private theorem t344 : ∀ j : Fin 4, cell (344+j.val) :=
  tile sound 344 4 (by decide +kernel)
private theorem t348 : ∀ j : Fin 4, cell (348+j.val) :=
  tile sound 348 4 (by decide +kernel)
private theorem t352 : ∀ j : Fin 4, cell (352+j.val) :=
  tile sound 352 4 (by decide +kernel)
private theorem t356 : ∀ j : Fin 4, cell (356+j.val) :=
  tile sound 356 4 (by decide +kernel)
private theorem t360 : ∀ j : Fin 4, cell (360+j.val) :=
  tile sound 360 4 (by decide +kernel)
private theorem t364 : ∀ j : Fin 4, cell (364+j.val) :=
  tile sound 364 4 (by decide +kernel)
private theorem t368 : ∀ j : Fin 4, cell (368+j.val) :=
  tile sound 368 4 (by decide +kernel)
private theorem t372 : ∀ j : Fin 4, cell (372+j.val) :=
  tile sound 372 4 (by decide +kernel)
private theorem t376 : ∀ j : Fin 4, cell (376+j.val) :=
  tile sound 376 4 (by decide +kernel)
private theorem t380 : ∀ j : Fin 4, cell (380+j.val) :=
  tile sound 380 4 (by decide +kernel)

theorem rows320 : ∀ j : Fin 64, cell (320+j.val) :=
  (join (p := cell) (o := 320) (a := 32) (b := 32)
    (join (p := cell) (o := 320) (a := 16) (b := 16)
    (join (p := cell) (o := 320) (a := 8) (b := 8)
    (join (p := cell) (o := 320) (a := 4) (b := 4)
    t320 t324) (join (p := cell) (o := 328) (a := 4) (b := 4)
    t328 t332)) (join (p := cell) (o := 336) (a := 8) (b := 8)
    (join (p := cell) (o := 336) (a := 4) (b := 4)
    t336 t340) (join (p := cell) (o := 344) (a := 4) (b := 4)
    t344 t348))) (join (p := cell) (o := 352) (a := 16) (b := 16)
    (join (p := cell) (o := 352) (a := 8) (b := 8)
    (join (p := cell) (o := 352) (a := 4) (b := 4)
    t352 t356) (join (p := cell) (o := 360) (a := 4) (b := 4)
    t360 t364)) (join (p := cell) (o := 368) (a := 8) (b := 8)
    (join (p := cell) (o := 368) (a := 4) (b := 4)
    t368 t372) (join (p := cell) (o := 376) (a := 4) (b := 4)
    t376 t380))))

end DeletionCapacity.Upper.SmallDSharp10
