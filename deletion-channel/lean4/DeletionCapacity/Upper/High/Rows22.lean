import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1408 : ∀ j : Fin 4, cell (1408 + j.val) :=
  tile sound 1408 4 (by decide +kernel)
private theorem tile1412 : ∀ j : Fin 4, cell (1412 + j.val) :=
  tile sound 1412 4 (by decide +kernel)
private theorem tile1416 : ∀ j : Fin 4, cell (1416 + j.val) :=
  tile sound 1416 4 (by decide +kernel)
private theorem tile1420 : ∀ j : Fin 4, cell (1420 + j.val) :=
  tile sound 1420 4 (by decide +kernel)
private theorem tile1424 : ∀ j : Fin 4, cell (1424 + j.val) :=
  tile sound 1424 4 (by decide +kernel)
private theorem tile1428 : ∀ j : Fin 4, cell (1428 + j.val) :=
  tile sound 1428 4 (by decide +kernel)
private theorem tile1432 : ∀ j : Fin 4, cell (1432 + j.val) :=
  tile sound 1432 4 (by decide +kernel)
private theorem tile1436 : ∀ j : Fin 4, cell (1436 + j.val) :=
  tile sound 1436 4 (by decide +kernel)
private theorem tile1440 : ∀ j : Fin 4, cell (1440 + j.val) :=
  tile sound 1440 4 (by decide +kernel)
private theorem tile1444 : ∀ j : Fin 4, cell (1444 + j.val) :=
  tile sound 1444 4 (by decide +kernel)
private theorem tile1448 : ∀ j : Fin 4, cell (1448 + j.val) :=
  tile sound 1448 4 (by decide +kernel)
private theorem tile1452 : ∀ j : Fin 4, cell (1452 + j.val) :=
  tile sound 1452 4 (by decide +kernel)
private theorem tile1456 : ∀ j : Fin 4, cell (1456 + j.val) :=
  tile sound 1456 4 (by decide +kernel)
private theorem tile1460 : ∀ j : Fin 4, cell (1460 + j.val) :=
  tile sound 1460 4 (by decide +kernel)
private theorem tile1464 : ∀ j : Fin 4, cell (1464 + j.val) :=
  tile sound 1464 4 (by decide +kernel)
private theorem tile1468 : ∀ j : Fin 4, cell (1468 + j.val) :=
  tile sound 1468 4 (by decide +kernel)

theorem block1408 : ∀ j : Fin 64, cell (1408 + j.val) :=
  (join (p := cell) (o := 1408) (a := 32) (b := 32)
    (join (p := cell) (o := 1408) (a := 16) (b := 16)
    (join (p := cell) (o := 1408) (a := 8) (b := 8)
    (join (p := cell) (o := 1408) (a := 4) (b := 4)
    tile1408 tile1412) (join (p := cell) (o := 1416) (a := 4) (b := 4)
    tile1416 tile1420)) (join (p := cell) (o := 1424) (a := 8) (b := 8)
    (join (p := cell) (o := 1424) (a := 4) (b := 4)
    tile1424 tile1428) (join (p := cell) (o := 1432) (a := 4) (b := 4)
    tile1432 tile1436))) (join (p := cell) (o := 1440) (a := 16) (b := 16)
    (join (p := cell) (o := 1440) (a := 8) (b := 8)
    (join (p := cell) (o := 1440) (a := 4) (b := 4)
    tile1440 tile1444) (join (p := cell) (o := 1448) (a := 4) (b := 4)
    tile1448 tile1452)) (join (p := cell) (o := 1456) (a := 8) (b := 8)
    (join (p := cell) (o := 1456) (a := 4) (b := 4)
    tile1456 tile1460) (join (p := cell) (o := 1464) (a := 4) (b := 4)
    tile1464 tile1468))))

end DeletionCapacity.Upper.High
