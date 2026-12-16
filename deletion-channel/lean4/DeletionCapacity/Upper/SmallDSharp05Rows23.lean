import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1472 : ∀ j : Fin 4, cell (1472+j.val) :=
  tile sound 1472 4 (by decide +kernel)
private theorem t1476 : ∀ j : Fin 4, cell (1476+j.val) :=
  tile sound 1476 4 (by decide +kernel)
private theorem t1480 : ∀ j : Fin 4, cell (1480+j.val) :=
  tile sound 1480 4 (by decide +kernel)
private theorem t1484 : ∀ j : Fin 4, cell (1484+j.val) :=
  tile sound 1484 4 (by decide +kernel)
private theorem t1488 : ∀ j : Fin 4, cell (1488+j.val) :=
  tile sound 1488 4 (by decide +kernel)
private theorem t1492 : ∀ j : Fin 4, cell (1492+j.val) :=
  tile sound 1492 4 (by decide +kernel)
private theorem t1496 : ∀ j : Fin 4, cell (1496+j.val) :=
  tile sound 1496 4 (by decide +kernel)
private theorem t1500 : ∀ j : Fin 4, cell (1500+j.val) :=
  tile sound 1500 4 (by decide +kernel)
private theorem t1504 : ∀ j : Fin 4, cell (1504+j.val) :=
  tile sound 1504 4 (by decide +kernel)
private theorem t1508 : ∀ j : Fin 4, cell (1508+j.val) :=
  tile sound 1508 4 (by decide +kernel)
private theorem t1512 : ∀ j : Fin 4, cell (1512+j.val) :=
  tile sound 1512 4 (by decide +kernel)
private theorem t1516 : ∀ j : Fin 4, cell (1516+j.val) :=
  tile sound 1516 4 (by decide +kernel)
private theorem t1520 : ∀ j : Fin 4, cell (1520+j.val) :=
  tile sound 1520 4 (by decide +kernel)
private theorem t1524 : ∀ j : Fin 4, cell (1524+j.val) :=
  tile sound 1524 4 (by decide +kernel)
private theorem t1528 : ∀ j : Fin 4, cell (1528+j.val) :=
  tile sound 1528 4 (by decide +kernel)
private theorem t1532 : ∀ j : Fin 4, cell (1532+j.val) :=
  tile sound 1532 4 (by decide +kernel)

theorem rows1472 : ∀ j : Fin 64, cell (1472+j.val) :=
  (join (p := cell) (o := 1472) (a := 32) (b := 32)
    (join (p := cell) (o := 1472) (a := 16) (b := 16)
    (join (p := cell) (o := 1472) (a := 8) (b := 8)
    (join (p := cell) (o := 1472) (a := 4) (b := 4)
    t1472 t1476) (join (p := cell) (o := 1480) (a := 4) (b := 4)
    t1480 t1484)) (join (p := cell) (o := 1488) (a := 8) (b := 8)
    (join (p := cell) (o := 1488) (a := 4) (b := 4)
    t1488 t1492) (join (p := cell) (o := 1496) (a := 4) (b := 4)
    t1496 t1500))) (join (p := cell) (o := 1504) (a := 16) (b := 16)
    (join (p := cell) (o := 1504) (a := 8) (b := 8)
    (join (p := cell) (o := 1504) (a := 4) (b := 4)
    t1504 t1508) (join (p := cell) (o := 1512) (a := 4) (b := 4)
    t1512 t1516)) (join (p := cell) (o := 1520) (a := 8) (b := 8)
    (join (p := cell) (o := 1520) (a := 4) (b := 4)
    t1520 t1524) (join (p := cell) (o := 1528) (a := 4) (b := 4)
    t1528 t1532))))

end DeletionCapacity.Upper.SmallDSharp05
