import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1280 : ∀ j : Fin 4, cell (1280 + j.val) :=
  tile sound 1280 4 (by decide +kernel)
private theorem tile1284 : ∀ j : Fin 4, cell (1284 + j.val) :=
  tile sound 1284 4 (by decide +kernel)
private theorem tile1288 : ∀ j : Fin 4, cell (1288 + j.val) :=
  tile sound 1288 4 (by decide +kernel)
private theorem tile1292 : ∀ j : Fin 4, cell (1292 + j.val) :=
  tile sound 1292 4 (by decide +kernel)
private theorem tile1296 : ∀ j : Fin 4, cell (1296 + j.val) :=
  tile sound 1296 4 (by decide +kernel)
private theorem tile1300 : ∀ j : Fin 4, cell (1300 + j.val) :=
  tile sound 1300 4 (by decide +kernel)
private theorem tile1304 : ∀ j : Fin 4, cell (1304 + j.val) :=
  tile sound 1304 4 (by decide +kernel)
private theorem tile1308 : ∀ j : Fin 4, cell (1308 + j.val) :=
  tile sound 1308 4 (by decide +kernel)
private theorem tile1312 : ∀ j : Fin 4, cell (1312 + j.val) :=
  tile sound 1312 4 (by decide +kernel)
private theorem tile1316 : ∀ j : Fin 4, cell (1316 + j.val) :=
  tile sound 1316 4 (by decide +kernel)
private theorem tile1320 : ∀ j : Fin 4, cell (1320 + j.val) :=
  tile sound 1320 4 (by decide +kernel)
private theorem tile1324 : ∀ j : Fin 4, cell (1324 + j.val) :=
  tile sound 1324 4 (by decide +kernel)
private theorem tile1328 : ∀ j : Fin 4, cell (1328 + j.val) :=
  tile sound 1328 4 (by decide +kernel)
private theorem tile1332 : ∀ j : Fin 4, cell (1332 + j.val) :=
  tile sound 1332 4 (by decide +kernel)
private theorem tile1336 : ∀ j : Fin 4, cell (1336 + j.val) :=
  tile sound 1336 4 (by decide +kernel)
private theorem tile1340 : ∀ j : Fin 4, cell (1340 + j.val) :=
  tile sound 1340 4 (by decide +kernel)

theorem block1280 : ∀ j : Fin 64, cell (1280 + j.val) :=
  (join (p := cell) (o := 1280) (a := 32) (b := 32)
    (join (p := cell) (o := 1280) (a := 16) (b := 16)
    (join (p := cell) (o := 1280) (a := 8) (b := 8)
    (join (p := cell) (o := 1280) (a := 4) (b := 4)
    tile1280 tile1284) (join (p := cell) (o := 1288) (a := 4) (b := 4)
    tile1288 tile1292)) (join (p := cell) (o := 1296) (a := 8) (b := 8)
    (join (p := cell) (o := 1296) (a := 4) (b := 4)
    tile1296 tile1300) (join (p := cell) (o := 1304) (a := 4) (b := 4)
    tile1304 tile1308))) (join (p := cell) (o := 1312) (a := 16) (b := 16)
    (join (p := cell) (o := 1312) (a := 8) (b := 8)
    (join (p := cell) (o := 1312) (a := 4) (b := 4)
    tile1312 tile1316) (join (p := cell) (o := 1320) (a := 4) (b := 4)
    tile1320 tile1324)) (join (p := cell) (o := 1328) (a := 8) (b := 8)
    (join (p := cell) (o := 1328) (a := 4) (b := 4)
    tile1328 tile1332) (join (p := cell) (o := 1336) (a := 4) (b := 4)
    tile1336 tile1340))))

end DeletionCapacity.Upper.High
