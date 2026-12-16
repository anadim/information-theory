import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1600 : ∀ j : Fin 4, cell (1600+j.val) :=
  tile sound 1600 4 (by decide +kernel)
private theorem t1604 : ∀ j : Fin 4, cell (1604+j.val) :=
  tile sound 1604 4 (by decide +kernel)
private theorem t1608 : ∀ j : Fin 4, cell (1608+j.val) :=
  tile sound 1608 4 (by decide +kernel)
private theorem t1612 : ∀ j : Fin 4, cell (1612+j.val) :=
  tile sound 1612 4 (by decide +kernel)
private theorem t1616 : ∀ j : Fin 4, cell (1616+j.val) :=
  tile sound 1616 4 (by decide +kernel)
private theorem t1620 : ∀ j : Fin 4, cell (1620+j.val) :=
  tile sound 1620 4 (by decide +kernel)
private theorem t1624 : ∀ j : Fin 4, cell (1624+j.val) :=
  tile sound 1624 4 (by decide +kernel)
private theorem t1628 : ∀ j : Fin 4, cell (1628+j.val) :=
  tile sound 1628 4 (by decide +kernel)
private theorem t1632 : ∀ j : Fin 4, cell (1632+j.val) :=
  tile sound 1632 4 (by decide +kernel)
private theorem t1636 : ∀ j : Fin 4, cell (1636+j.val) :=
  tile sound 1636 4 (by decide +kernel)
private theorem t1640 : ∀ j : Fin 4, cell (1640+j.val) :=
  tile sound 1640 4 (by decide +kernel)
private theorem t1644 : ∀ j : Fin 4, cell (1644+j.val) :=
  tile sound 1644 4 (by decide +kernel)
private theorem t1648 : ∀ j : Fin 4, cell (1648+j.val) :=
  tile sound 1648 4 (by decide +kernel)
private theorem t1652 : ∀ j : Fin 4, cell (1652+j.val) :=
  tile sound 1652 4 (by decide +kernel)
private theorem t1656 : ∀ j : Fin 4, cell (1656+j.val) :=
  tile sound 1656 4 (by decide +kernel)
private theorem t1660 : ∀ j : Fin 4, cell (1660+j.val) :=
  tile sound 1660 4 (by decide +kernel)

theorem rows1600 : ∀ j : Fin 64, cell (1600+j.val) :=
  (join (p := cell) (o := 1600) (a := 32) (b := 32)
    (join (p := cell) (o := 1600) (a := 16) (b := 16)
    (join (p := cell) (o := 1600) (a := 8) (b := 8)
    (join (p := cell) (o := 1600) (a := 4) (b := 4)
    t1600 t1604) (join (p := cell) (o := 1608) (a := 4) (b := 4)
    t1608 t1612)) (join (p := cell) (o := 1616) (a := 8) (b := 8)
    (join (p := cell) (o := 1616) (a := 4) (b := 4)
    t1616 t1620) (join (p := cell) (o := 1624) (a := 4) (b := 4)
    t1624 t1628))) (join (p := cell) (o := 1632) (a := 16) (b := 16)
    (join (p := cell) (o := 1632) (a := 8) (b := 8)
    (join (p := cell) (o := 1632) (a := 4) (b := 4)
    t1632 t1636) (join (p := cell) (o := 1640) (a := 4) (b := 4)
    t1640 t1644)) (join (p := cell) (o := 1648) (a := 8) (b := 8)
    (join (p := cell) (o := 1648) (a := 4) (b := 4)
    t1648 t1652) (join (p := cell) (o := 1656) (a := 4) (b := 4)
    t1656 t1660))))

end DeletionCapacity.Upper.SmallDSharp05
