import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t1728 : ∀ j : Fin 4, cell (1728+j.val) :=
  tile sound 1728 4 (by decide +kernel)
private theorem t1732 : ∀ j : Fin 4, cell (1732+j.val) :=
  tile sound 1732 4 (by decide +kernel)
private theorem t1736 : ∀ j : Fin 4, cell (1736+j.val) :=
  tile sound 1736 4 (by decide +kernel)
private theorem t1740 : ∀ j : Fin 4, cell (1740+j.val) :=
  tile sound 1740 4 (by decide +kernel)
private theorem t1744 : ∀ j : Fin 4, cell (1744+j.val) :=
  tile sound 1744 4 (by decide +kernel)
private theorem t1748 : ∀ j : Fin 4, cell (1748+j.val) :=
  tile sound 1748 4 (by decide +kernel)
private theorem t1752 : ∀ j : Fin 4, cell (1752+j.val) :=
  tile sound 1752 4 (by decide +kernel)
private theorem t1756 : ∀ j : Fin 4, cell (1756+j.val) :=
  tile sound 1756 4 (by decide +kernel)
private theorem t1760 : ∀ j : Fin 4, cell (1760+j.val) :=
  tile sound 1760 4 (by decide +kernel)
private theorem t1764 : ∀ j : Fin 4, cell (1764+j.val) :=
  tile sound 1764 4 (by decide +kernel)
private theorem t1768 : ∀ j : Fin 4, cell (1768+j.val) :=
  tile sound 1768 4 (by decide +kernel)
private theorem t1772 : ∀ j : Fin 4, cell (1772+j.val) :=
  tile sound 1772 4 (by decide +kernel)
private theorem t1776 : ∀ j : Fin 4, cell (1776+j.val) :=
  tile sound 1776 4 (by decide +kernel)
private theorem t1780 : ∀ j : Fin 4, cell (1780+j.val) :=
  tile sound 1780 4 (by decide +kernel)
private theorem t1784 : ∀ j : Fin 4, cell (1784+j.val) :=
  tile sound 1784 4 (by decide +kernel)
private theorem t1788 : ∀ j : Fin 4, cell (1788+j.val) :=
  tile sound 1788 4 (by decide +kernel)

theorem rows1728 : ∀ j : Fin 64, cell (1728+j.val) :=
  (join (p := cell) (o := 1728) (a := 32) (b := 32)
    (join (p := cell) (o := 1728) (a := 16) (b := 16)
    (join (p := cell) (o := 1728) (a := 8) (b := 8)
    (join (p := cell) (o := 1728) (a := 4) (b := 4)
    t1728 t1732) (join (p := cell) (o := 1736) (a := 4) (b := 4)
    t1736 t1740)) (join (p := cell) (o := 1744) (a := 8) (b := 8)
    (join (p := cell) (o := 1744) (a := 4) (b := 4)
    t1744 t1748) (join (p := cell) (o := 1752) (a := 4) (b := 4)
    t1752 t1756))) (join (p := cell) (o := 1760) (a := 16) (b := 16)
    (join (p := cell) (o := 1760) (a := 8) (b := 8)
    (join (p := cell) (o := 1760) (a := 4) (b := 4)
    t1760 t1764) (join (p := cell) (o := 1768) (a := 4) (b := 4)
    t1768 t1772)) (join (p := cell) (o := 1776) (a := 8) (b := 8)
    (join (p := cell) (o := 1776) (a := 4) (b := 4)
    t1776 t1780) (join (p := cell) (o := 1784) (a := 4) (b := 4)
    t1784 t1788))))

end DeletionCapacity.Upper.SmallDSharp10
