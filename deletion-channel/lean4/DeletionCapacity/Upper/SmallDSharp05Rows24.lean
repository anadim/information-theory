import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1536 : ∀ j : Fin 4, cell (1536+j.val) :=
  tile sound 1536 4 (by decide +kernel)
private theorem t1540 : ∀ j : Fin 4, cell (1540+j.val) :=
  tile sound 1540 4 (by decide +kernel)
private theorem t1544 : ∀ j : Fin 4, cell (1544+j.val) :=
  tile sound 1544 4 (by decide +kernel)
private theorem t1548 : ∀ j : Fin 4, cell (1548+j.val) :=
  tile sound 1548 4 (by decide +kernel)
private theorem t1552 : ∀ j : Fin 4, cell (1552+j.val) :=
  tile sound 1552 4 (by decide +kernel)
private theorem t1556 : ∀ j : Fin 4, cell (1556+j.val) :=
  tile sound 1556 4 (by decide +kernel)
private theorem t1560 : ∀ j : Fin 4, cell (1560+j.val) :=
  tile sound 1560 4 (by decide +kernel)
private theorem t1564 : ∀ j : Fin 4, cell (1564+j.val) :=
  tile sound 1564 4 (by decide +kernel)
private theorem t1568 : ∀ j : Fin 4, cell (1568+j.val) :=
  tile sound 1568 4 (by decide +kernel)
private theorem t1572 : ∀ j : Fin 4, cell (1572+j.val) :=
  tile sound 1572 4 (by decide +kernel)
private theorem t1576 : ∀ j : Fin 4, cell (1576+j.val) :=
  tile sound 1576 4 (by decide +kernel)
private theorem t1580 : ∀ j : Fin 4, cell (1580+j.val) :=
  tile sound 1580 4 (by decide +kernel)
private theorem t1584 : ∀ j : Fin 4, cell (1584+j.val) :=
  tile sound 1584 4 (by decide +kernel)
private theorem t1588 : ∀ j : Fin 4, cell (1588+j.val) :=
  tile sound 1588 4 (by decide +kernel)
private theorem t1592 : ∀ j : Fin 4, cell (1592+j.val) :=
  tile sound 1592 4 (by decide +kernel)
private theorem t1596 : ∀ j : Fin 4, cell (1596+j.val) :=
  tile sound 1596 4 (by decide +kernel)

theorem rows1536 : ∀ j : Fin 64, cell (1536+j.val) :=
  (join (p := cell) (o := 1536) (a := 32) (b := 32)
    (join (p := cell) (o := 1536) (a := 16) (b := 16)
    (join (p := cell) (o := 1536) (a := 8) (b := 8)
    (join (p := cell) (o := 1536) (a := 4) (b := 4)
    t1536 t1540) (join (p := cell) (o := 1544) (a := 4) (b := 4)
    t1544 t1548)) (join (p := cell) (o := 1552) (a := 8) (b := 8)
    (join (p := cell) (o := 1552) (a := 4) (b := 4)
    t1552 t1556) (join (p := cell) (o := 1560) (a := 4) (b := 4)
    t1560 t1564))) (join (p := cell) (o := 1568) (a := 16) (b := 16)
    (join (p := cell) (o := 1568) (a := 8) (b := 8)
    (join (p := cell) (o := 1568) (a := 4) (b := 4)
    t1568 t1572) (join (p := cell) (o := 1576) (a := 4) (b := 4)
    t1576 t1580)) (join (p := cell) (o := 1584) (a := 8) (b := 8)
    (join (p := cell) (o := 1584) (a := 4) (b := 4)
    t1584 t1588) (join (p := cell) (o := 1592) (a := 4) (b := 4)
    t1592 t1596))))

end DeletionCapacity.Upper.SmallDSharp05
