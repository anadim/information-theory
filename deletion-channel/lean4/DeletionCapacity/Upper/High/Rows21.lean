import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1344 : ∀ j : Fin 4, cell (1344 + j.val) :=
  tile sound 1344 4 (by decide +kernel)
private theorem tile1348 : ∀ j : Fin 4, cell (1348 + j.val) :=
  tile sound 1348 4 (by decide +kernel)
private theorem tile1352 : ∀ j : Fin 4, cell (1352 + j.val) :=
  tile sound 1352 4 (by decide +kernel)
private theorem tile1356 : ∀ j : Fin 4, cell (1356 + j.val) :=
  tile sound 1356 4 (by decide +kernel)
private theorem tile1360 : ∀ j : Fin 4, cell (1360 + j.val) :=
  tile sound 1360 4 (by decide +kernel)
private theorem tile1364 : ∀ j : Fin 4, cell (1364 + j.val) :=
  tile sound 1364 4 (by decide +kernel)
private theorem tile1368 : ∀ j : Fin 4, cell (1368 + j.val) :=
  tile sound 1368 4 (by decide +kernel)
private theorem tile1372 : ∀ j : Fin 4, cell (1372 + j.val) :=
  tile sound 1372 4 (by decide +kernel)
private theorem tile1376 : ∀ j : Fin 4, cell (1376 + j.val) :=
  tile sound 1376 4 (by decide +kernel)
private theorem tile1380 : ∀ j : Fin 4, cell (1380 + j.val) :=
  tile sound 1380 4 (by decide +kernel)
private theorem tile1384 : ∀ j : Fin 4, cell (1384 + j.val) :=
  tile sound 1384 4 (by decide +kernel)
private theorem tile1388 : ∀ j : Fin 4, cell (1388 + j.val) :=
  tile sound 1388 4 (by decide +kernel)
private theorem tile1392 : ∀ j : Fin 4, cell (1392 + j.val) :=
  tile sound 1392 4 (by decide +kernel)
private theorem tile1396 : ∀ j : Fin 4, cell (1396 + j.val) :=
  tile sound 1396 4 (by decide +kernel)
private theorem tile1400 : ∀ j : Fin 4, cell (1400 + j.val) :=
  tile sound 1400 4 (by decide +kernel)
private theorem tile1404 : ∀ j : Fin 4, cell (1404 + j.val) :=
  tile sound 1404 4 (by decide +kernel)

theorem block1344 : ∀ j : Fin 64, cell (1344 + j.val) :=
  (join (p := cell) (o := 1344) (a := 32) (b := 32)
    (join (p := cell) (o := 1344) (a := 16) (b := 16)
    (join (p := cell) (o := 1344) (a := 8) (b := 8)
    (join (p := cell) (o := 1344) (a := 4) (b := 4)
    tile1344 tile1348) (join (p := cell) (o := 1352) (a := 4) (b := 4)
    tile1352 tile1356)) (join (p := cell) (o := 1360) (a := 8) (b := 8)
    (join (p := cell) (o := 1360) (a := 4) (b := 4)
    tile1360 tile1364) (join (p := cell) (o := 1368) (a := 4) (b := 4)
    tile1368 tile1372))) (join (p := cell) (o := 1376) (a := 16) (b := 16)
    (join (p := cell) (o := 1376) (a := 8) (b := 8)
    (join (p := cell) (o := 1376) (a := 4) (b := 4)
    tile1376 tile1380) (join (p := cell) (o := 1384) (a := 4) (b := 4)
    tile1384 tile1388)) (join (p := cell) (o := 1392) (a := 8) (b := 8)
    (join (p := cell) (o := 1392) (a := 4) (b := 4)
    tile1392 tile1396) (join (p := cell) (o := 1400) (a := 4) (b := 4)
    tile1400 tile1404))))

end DeletionCapacity.Upper.High
