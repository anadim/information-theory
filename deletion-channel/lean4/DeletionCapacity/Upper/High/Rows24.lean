import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1536 : ∀ j : Fin 4, cell (1536 + j.val) :=
  tile sound 1536 4 (by decide +kernel)
private theorem tile1540 : ∀ j : Fin 4, cell (1540 + j.val) :=
  tile sound 1540 4 (by decide +kernel)
private theorem tile1544 : ∀ j : Fin 4, cell (1544 + j.val) :=
  tile sound 1544 4 (by decide +kernel)
private theorem tile1548 : ∀ j : Fin 4, cell (1548 + j.val) :=
  tile sound 1548 4 (by decide +kernel)
private theorem tile1552 : ∀ j : Fin 4, cell (1552 + j.val) :=
  tile sound 1552 4 (by decide +kernel)
private theorem tile1556 : ∀ j : Fin 4, cell (1556 + j.val) :=
  tile sound 1556 4 (by decide +kernel)
private theorem tile1560 : ∀ j : Fin 4, cell (1560 + j.val) :=
  tile sound 1560 4 (by decide +kernel)
private theorem tile1564 : ∀ j : Fin 4, cell (1564 + j.val) :=
  tile sound 1564 4 (by decide +kernel)
private theorem tile1568 : ∀ j : Fin 4, cell (1568 + j.val) :=
  tile sound 1568 4 (by decide +kernel)
private theorem tile1572 : ∀ j : Fin 4, cell (1572 + j.val) :=
  tile sound 1572 4 (by decide +kernel)
private theorem tile1576 : ∀ j : Fin 4, cell (1576 + j.val) :=
  tile sound 1576 4 (by decide +kernel)
private theorem tile1580 : ∀ j : Fin 4, cell (1580 + j.val) :=
  tile sound 1580 4 (by decide +kernel)
private theorem tile1584 : ∀ j : Fin 4, cell (1584 + j.val) :=
  tile sound 1584 4 (by decide +kernel)
private theorem tile1588 : ∀ j : Fin 4, cell (1588 + j.val) :=
  tile sound 1588 4 (by decide +kernel)
private theorem tile1592 : ∀ j : Fin 4, cell (1592 + j.val) :=
  tile sound 1592 4 (by decide +kernel)
private theorem tile1596 : ∀ j : Fin 4, cell (1596 + j.val) :=
  tile sound 1596 4 (by decide +kernel)

theorem block1536 : ∀ j : Fin 64, cell (1536 + j.val) :=
  (join (p := cell) (o := 1536) (a := 32) (b := 32)
    (join (p := cell) (o := 1536) (a := 16) (b := 16)
    (join (p := cell) (o := 1536) (a := 8) (b := 8)
    (join (p := cell) (o := 1536) (a := 4) (b := 4)
    tile1536 tile1540) (join (p := cell) (o := 1544) (a := 4) (b := 4)
    tile1544 tile1548)) (join (p := cell) (o := 1552) (a := 8) (b := 8)
    (join (p := cell) (o := 1552) (a := 4) (b := 4)
    tile1552 tile1556) (join (p := cell) (o := 1560) (a := 4) (b := 4)
    tile1560 tile1564))) (join (p := cell) (o := 1568) (a := 16) (b := 16)
    (join (p := cell) (o := 1568) (a := 8) (b := 8)
    (join (p := cell) (o := 1568) (a := 4) (b := 4)
    tile1568 tile1572) (join (p := cell) (o := 1576) (a := 4) (b := 4)
    tile1576 tile1580)) (join (p := cell) (o := 1584) (a := 8) (b := 8)
    (join (p := cell) (o := 1584) (a := 4) (b := 4)
    tile1584 tile1588) (join (p := cell) (o := 1592) (a := 4) (b := 4)
    tile1592 tile1596))))

end DeletionCapacity.Upper.High
