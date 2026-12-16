import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1664 : ∀ j : Fin 4, cell (1664 + j.val) :=
  tile sound 1664 4 (by decide +kernel)
private theorem tile1668 : ∀ j : Fin 4, cell (1668 + j.val) :=
  tile sound 1668 4 (by decide +kernel)
private theorem tile1672 : ∀ j : Fin 4, cell (1672 + j.val) :=
  tile sound 1672 4 (by decide +kernel)
private theorem tile1676 : ∀ j : Fin 4, cell (1676 + j.val) :=
  tile sound 1676 4 (by decide +kernel)
private theorem tile1680 : ∀ j : Fin 4, cell (1680 + j.val) :=
  tile sound 1680 4 (by decide +kernel)
private theorem tile1684 : ∀ j : Fin 4, cell (1684 + j.val) :=
  tile sound 1684 4 (by decide +kernel)
private theorem tile1688 : ∀ j : Fin 4, cell (1688 + j.val) :=
  tile sound 1688 4 (by decide +kernel)
private theorem tile1692 : ∀ j : Fin 4, cell (1692 + j.val) :=
  tile sound 1692 4 (by decide +kernel)
private theorem tile1696 : ∀ j : Fin 4, cell (1696 + j.val) :=
  tile sound 1696 4 (by decide +kernel)
private theorem tile1700 : ∀ j : Fin 4, cell (1700 + j.val) :=
  tile sound 1700 4 (by decide +kernel)
private theorem tile1704 : ∀ j : Fin 4, cell (1704 + j.val) :=
  tile sound 1704 4 (by decide +kernel)
private theorem tile1708 : ∀ j : Fin 4, cell (1708 + j.val) :=
  tile sound 1708 4 (by decide +kernel)
private theorem tile1712 : ∀ j : Fin 4, cell (1712 + j.val) :=
  tile sound 1712 4 (by decide +kernel)
private theorem tile1716 : ∀ j : Fin 4, cell (1716 + j.val) :=
  tile sound 1716 4 (by decide +kernel)
private theorem tile1720 : ∀ j : Fin 4, cell (1720 + j.val) :=
  tile sound 1720 4 (by decide +kernel)
private theorem tile1724 : ∀ j : Fin 4, cell (1724 + j.val) :=
  tile sound 1724 4 (by decide +kernel)

theorem block1664 : ∀ j : Fin 64, cell (1664 + j.val) :=
  (join (p := cell) (o := 1664) (a := 32) (b := 32)
    (join (p := cell) (o := 1664) (a := 16) (b := 16)
    (join (p := cell) (o := 1664) (a := 8) (b := 8)
    (join (p := cell) (o := 1664) (a := 4) (b := 4)
    tile1664 tile1668) (join (p := cell) (o := 1672) (a := 4) (b := 4)
    tile1672 tile1676)) (join (p := cell) (o := 1680) (a := 8) (b := 8)
    (join (p := cell) (o := 1680) (a := 4) (b := 4)
    tile1680 tile1684) (join (p := cell) (o := 1688) (a := 4) (b := 4)
    tile1688 tile1692))) (join (p := cell) (o := 1696) (a := 16) (b := 16)
    (join (p := cell) (o := 1696) (a := 8) (b := 8)
    (join (p := cell) (o := 1696) (a := 4) (b := 4)
    tile1696 tile1700) (join (p := cell) (o := 1704) (a := 4) (b := 4)
    tile1704 tile1708)) (join (p := cell) (o := 1712) (a := 8) (b := 8)
    (join (p := cell) (o := 1712) (a := 4) (b := 4)
    tile1712 tile1716) (join (p := cell) (o := 1720) (a := 4) (b := 4)
    tile1720 tile1724))))

end DeletionCapacity.Upper.High
