import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1728 : ∀ j : Fin 4, cell (1728 + j.val) :=
  tile sound 1728 4 (by decide +kernel)
private theorem tile1732 : ∀ j : Fin 4, cell (1732 + j.val) :=
  tile sound 1732 4 (by decide +kernel)
private theorem tile1736 : ∀ j : Fin 4, cell (1736 + j.val) :=
  tile sound 1736 4 (by decide +kernel)
private theorem tile1740 : ∀ j : Fin 4, cell (1740 + j.val) :=
  tile sound 1740 4 (by decide +kernel)
private theorem tile1744 : ∀ j : Fin 4, cell (1744 + j.val) :=
  tile sound 1744 4 (by decide +kernel)
private theorem tile1748 : ∀ j : Fin 4, cell (1748 + j.val) :=
  tile sound 1748 4 (by decide +kernel)
private theorem tile1752 : ∀ j : Fin 4, cell (1752 + j.val) :=
  tile sound 1752 4 (by decide +kernel)
private theorem tile1756 : ∀ j : Fin 4, cell (1756 + j.val) :=
  tile sound 1756 4 (by decide +kernel)
private theorem tile1760 : ∀ j : Fin 4, cell (1760 + j.val) :=
  tile sound 1760 4 (by decide +kernel)
private theorem tile1764 : ∀ j : Fin 4, cell (1764 + j.val) :=
  tile sound 1764 4 (by decide +kernel)
private theorem tile1768 : ∀ j : Fin 4, cell (1768 + j.val) :=
  tile sound 1768 4 (by decide +kernel)
private theorem tile1772 : ∀ j : Fin 4, cell (1772 + j.val) :=
  tile sound 1772 4 (by decide +kernel)
private theorem tile1776 : ∀ j : Fin 4, cell (1776 + j.val) :=
  tile sound 1776 4 (by decide +kernel)
private theorem tile1780 : ∀ j : Fin 4, cell (1780 + j.val) :=
  tile sound 1780 4 (by decide +kernel)
private theorem tile1784 : ∀ j : Fin 4, cell (1784 + j.val) :=
  tile sound 1784 4 (by decide +kernel)
private theorem tile1788 : ∀ j : Fin 4, cell (1788 + j.val) :=
  tile sound 1788 4 (by decide +kernel)

theorem block1728 : ∀ j : Fin 64, cell (1728 + j.val) :=
  (join (p := cell) (o := 1728) (a := 32) (b := 32)
    (join (p := cell) (o := 1728) (a := 16) (b := 16)
    (join (p := cell) (o := 1728) (a := 8) (b := 8)
    (join (p := cell) (o := 1728) (a := 4) (b := 4)
    tile1728 tile1732) (join (p := cell) (o := 1736) (a := 4) (b := 4)
    tile1736 tile1740)) (join (p := cell) (o := 1744) (a := 8) (b := 8)
    (join (p := cell) (o := 1744) (a := 4) (b := 4)
    tile1744 tile1748) (join (p := cell) (o := 1752) (a := 4) (b := 4)
    tile1752 tile1756))) (join (p := cell) (o := 1760) (a := 16) (b := 16)
    (join (p := cell) (o := 1760) (a := 8) (b := 8)
    (join (p := cell) (o := 1760) (a := 4) (b := 4)
    tile1760 tile1764) (join (p := cell) (o := 1768) (a := 4) (b := 4)
    tile1768 tile1772)) (join (p := cell) (o := 1776) (a := 8) (b := 8)
    (join (p := cell) (o := 1776) (a := 4) (b := 4)
    tile1776 tile1780) (join (p := cell) (o := 1784) (a := 4) (b := 4)
    tile1784 tile1788))))

end DeletionCapacity.Upper.High
