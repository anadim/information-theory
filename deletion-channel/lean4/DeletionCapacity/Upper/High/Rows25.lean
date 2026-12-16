import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1600 : ∀ j : Fin 4, cell (1600 + j.val) :=
  tile sound 1600 4 (by decide +kernel)
private theorem tile1604 : ∀ j : Fin 4, cell (1604 + j.val) :=
  tile sound 1604 4 (by decide +kernel)
private theorem tile1608 : ∀ j : Fin 4, cell (1608 + j.val) :=
  tile sound 1608 4 (by decide +kernel)
private theorem tile1612 : ∀ j : Fin 4, cell (1612 + j.val) :=
  tile sound 1612 4 (by decide +kernel)
private theorem tile1616 : ∀ j : Fin 4, cell (1616 + j.val) :=
  tile sound 1616 4 (by decide +kernel)
private theorem tile1620 : ∀ j : Fin 4, cell (1620 + j.val) :=
  tile sound 1620 4 (by decide +kernel)
private theorem tile1624 : ∀ j : Fin 4, cell (1624 + j.val) :=
  tile sound 1624 4 (by decide +kernel)
private theorem tile1628 : ∀ j : Fin 4, cell (1628 + j.val) :=
  tile sound 1628 4 (by decide +kernel)
private theorem tile1632 : ∀ j : Fin 4, cell (1632 + j.val) :=
  tile sound 1632 4 (by decide +kernel)
private theorem tile1636 : ∀ j : Fin 4, cell (1636 + j.val) :=
  tile sound 1636 4 (by decide +kernel)
private theorem tile1640 : ∀ j : Fin 4, cell (1640 + j.val) :=
  tile sound 1640 4 (by decide +kernel)
private theorem tile1644 : ∀ j : Fin 4, cell (1644 + j.val) :=
  tile sound 1644 4 (by decide +kernel)
private theorem tile1648 : ∀ j : Fin 4, cell (1648 + j.val) :=
  tile sound 1648 4 (by decide +kernel)
private theorem tile1652 : ∀ j : Fin 4, cell (1652 + j.val) :=
  tile sound 1652 4 (by decide +kernel)
private theorem tile1656 : ∀ j : Fin 4, cell (1656 + j.val) :=
  tile sound 1656 4 (by decide +kernel)
private theorem tile1660 : ∀ j : Fin 4, cell (1660 + j.val) :=
  tile sound 1660 4 (by decide +kernel)

theorem block1600 : ∀ j : Fin 64, cell (1600 + j.val) :=
  (join (p := cell) (o := 1600) (a := 32) (b := 32)
    (join (p := cell) (o := 1600) (a := 16) (b := 16)
    (join (p := cell) (o := 1600) (a := 8) (b := 8)
    (join (p := cell) (o := 1600) (a := 4) (b := 4)
    tile1600 tile1604) (join (p := cell) (o := 1608) (a := 4) (b := 4)
    tile1608 tile1612)) (join (p := cell) (o := 1616) (a := 8) (b := 8)
    (join (p := cell) (o := 1616) (a := 4) (b := 4)
    tile1616 tile1620) (join (p := cell) (o := 1624) (a := 4) (b := 4)
    tile1624 tile1628))) (join (p := cell) (o := 1632) (a := 16) (b := 16)
    (join (p := cell) (o := 1632) (a := 8) (b := 8)
    (join (p := cell) (o := 1632) (a := 4) (b := 4)
    tile1632 tile1636) (join (p := cell) (o := 1640) (a := 4) (b := 4)
    tile1640 tile1644)) (join (p := cell) (o := 1648) (a := 8) (b := 8)
    (join (p := cell) (o := 1648) (a := 4) (b := 4)
    tile1648 tile1652) (join (p := cell) (o := 1656) (a := 4) (b := 4)
    tile1656 tile1660))))

end DeletionCapacity.Upper.High
