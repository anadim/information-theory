import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1472 : ∀ j : Fin 4, cell (1472 + j.val) :=
  tile sound 1472 4 (by decide +kernel)
private theorem tile1476 : ∀ j : Fin 4, cell (1476 + j.val) :=
  tile sound 1476 4 (by decide +kernel)
private theorem tile1480 : ∀ j : Fin 4, cell (1480 + j.val) :=
  tile sound 1480 4 (by decide +kernel)
private theorem tile1484 : ∀ j : Fin 4, cell (1484 + j.val) :=
  tile sound 1484 4 (by decide +kernel)
private theorem tile1488 : ∀ j : Fin 4, cell (1488 + j.val) :=
  tile sound 1488 4 (by decide +kernel)
private theorem tile1492 : ∀ j : Fin 4, cell (1492 + j.val) :=
  tile sound 1492 4 (by decide +kernel)
private theorem tile1496 : ∀ j : Fin 4, cell (1496 + j.val) :=
  tile sound 1496 4 (by decide +kernel)
private theorem tile1500 : ∀ j : Fin 4, cell (1500 + j.val) :=
  tile sound 1500 4 (by decide +kernel)
private theorem tile1504 : ∀ j : Fin 4, cell (1504 + j.val) :=
  tile sound 1504 4 (by decide +kernel)
private theorem tile1508 : ∀ j : Fin 4, cell (1508 + j.val) :=
  tile sound 1508 4 (by decide +kernel)
private theorem tile1512 : ∀ j : Fin 4, cell (1512 + j.val) :=
  tile sound 1512 4 (by decide +kernel)
private theorem tile1516 : ∀ j : Fin 4, cell (1516 + j.val) :=
  tile sound 1516 4 (by decide +kernel)
private theorem tile1520 : ∀ j : Fin 4, cell (1520 + j.val) :=
  tile sound 1520 4 (by decide +kernel)
private theorem tile1524 : ∀ j : Fin 4, cell (1524 + j.val) :=
  tile sound 1524 4 (by decide +kernel)
private theorem tile1528 : ∀ j : Fin 4, cell (1528 + j.val) :=
  tile sound 1528 4 (by decide +kernel)
private theorem tile1532 : ∀ j : Fin 4, cell (1532 + j.val) :=
  tile sound 1532 4 (by decide +kernel)

theorem block1472 : ∀ j : Fin 64, cell (1472 + j.val) :=
  (join (p := cell) (o := 1472) (a := 32) (b := 32)
    (join (p := cell) (o := 1472) (a := 16) (b := 16)
    (join (p := cell) (o := 1472) (a := 8) (b := 8)
    (join (p := cell) (o := 1472) (a := 4) (b := 4)
    tile1472 tile1476) (join (p := cell) (o := 1480) (a := 4) (b := 4)
    tile1480 tile1484)) (join (p := cell) (o := 1488) (a := 8) (b := 8)
    (join (p := cell) (o := 1488) (a := 4) (b := 4)
    tile1488 tile1492) (join (p := cell) (o := 1496) (a := 4) (b := 4)
    tile1496 tile1500))) (join (p := cell) (o := 1504) (a := 16) (b := 16)
    (join (p := cell) (o := 1504) (a := 8) (b := 8)
    (join (p := cell) (o := 1504) (a := 4) (b := 4)
    tile1504 tile1508) (join (p := cell) (o := 1512) (a := 4) (b := 4)
    tile1512 tile1516)) (join (p := cell) (o := 1520) (a := 8) (b := 8)
    (join (p := cell) (o := 1520) (a := 4) (b := 4)
    tile1520 tile1524) (join (p := cell) (o := 1528) (a := 4) (b := 4)
    tile1528 tile1532))))

end DeletionCapacity.Upper.High
