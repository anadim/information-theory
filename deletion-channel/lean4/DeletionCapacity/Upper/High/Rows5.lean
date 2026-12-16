import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile320 : ∀ j : Fin 4, cell (320 + j.val) :=
  tile sound 320 4 (by decide +kernel)
private theorem tile324 : ∀ j : Fin 4, cell (324 + j.val) :=
  tile sound 324 4 (by decide +kernel)
private theorem tile328 : ∀ j : Fin 4, cell (328 + j.val) :=
  tile sound 328 4 (by decide +kernel)
private theorem tile332 : ∀ j : Fin 4, cell (332 + j.val) :=
  tile sound 332 4 (by decide +kernel)
private theorem tile336 : ∀ j : Fin 4, cell (336 + j.val) :=
  tile sound 336 4 (by decide +kernel)
private theorem tile340 : ∀ j : Fin 4, cell (340 + j.val) :=
  tile sound 340 4 (by decide +kernel)
private theorem tile344 : ∀ j : Fin 4, cell (344 + j.val) :=
  tile sound 344 4 (by decide +kernel)
private theorem tile348 : ∀ j : Fin 4, cell (348 + j.val) :=
  tile sound 348 4 (by decide +kernel)
private theorem tile352 : ∀ j : Fin 4, cell (352 + j.val) :=
  tile sound 352 4 (by decide +kernel)
private theorem tile356 : ∀ j : Fin 4, cell (356 + j.val) :=
  tile sound 356 4 (by decide +kernel)
private theorem tile360 : ∀ j : Fin 4, cell (360 + j.val) :=
  tile sound 360 4 (by decide +kernel)
private theorem tile364 : ∀ j : Fin 4, cell (364 + j.val) :=
  tile sound 364 4 (by decide +kernel)
private theorem tile368 : ∀ j : Fin 4, cell (368 + j.val) :=
  tile sound 368 4 (by decide +kernel)
private theorem tile372 : ∀ j : Fin 4, cell (372 + j.val) :=
  tile sound 372 4 (by decide +kernel)
private theorem tile376 : ∀ j : Fin 4, cell (376 + j.val) :=
  tile sound 376 4 (by decide +kernel)
private theorem tile380 : ∀ j : Fin 4, cell (380 + j.val) :=
  tile sound 380 4 (by decide +kernel)

theorem block320 : ∀ j : Fin 64, cell (320 + j.val) :=
  (join (p := cell) (o := 320) (a := 32) (b := 32)
    (join (p := cell) (o := 320) (a := 16) (b := 16)
    (join (p := cell) (o := 320) (a := 8) (b := 8)
    (join (p := cell) (o := 320) (a := 4) (b := 4)
    tile320 tile324) (join (p := cell) (o := 328) (a := 4) (b := 4)
    tile328 tile332)) (join (p := cell) (o := 336) (a := 8) (b := 8)
    (join (p := cell) (o := 336) (a := 4) (b := 4)
    tile336 tile340) (join (p := cell) (o := 344) (a := 4) (b := 4)
    tile344 tile348))) (join (p := cell) (o := 352) (a := 16) (b := 16)
    (join (p := cell) (o := 352) (a := 8) (b := 8)
    (join (p := cell) (o := 352) (a := 4) (b := 4)
    tile352 tile356) (join (p := cell) (o := 360) (a := 4) (b := 4)
    tile360 tile364)) (join (p := cell) (o := 368) (a := 8) (b := 8)
    (join (p := cell) (o := 368) (a := 4) (b := 4)
    tile368 tile372) (join (p := cell) (o := 376) (a := 4) (b := 4)
    tile376 tile380))))

end DeletionCapacity.Upper.High
