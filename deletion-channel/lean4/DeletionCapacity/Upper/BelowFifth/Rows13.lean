import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1664 : ∀ j : Fin 8, cell (1664+j.val) :=
  tile packed_sound 1664 8 (by decide +kernel)
private theorem t1672 : ∀ j : Fin 8, cell (1672+j.val) :=
  tile packed_sound 1672 8 (by decide +kernel)
private theorem t1680 : ∀ j : Fin 8, cell (1680+j.val) :=
  tile packed_sound 1680 8 (by decide +kernel)
private theorem t1688 : ∀ j : Fin 8, cell (1688+j.val) :=
  tile packed_sound 1688 8 (by decide +kernel)
private theorem t1696 : ∀ j : Fin 8, cell (1696+j.val) :=
  tile packed_sound 1696 8 (by decide +kernel)
private theorem t1704 : ∀ j : Fin 8, cell (1704+j.val) :=
  tile packed_sound 1704 8 (by decide +kernel)
private theorem t1712 : ∀ j : Fin 8, cell (1712+j.val) :=
  tile packed_sound 1712 8 (by decide +kernel)
private theorem t1720 : ∀ j : Fin 8, cell (1720+j.val) :=
  tile packed_sound 1720 8 (by decide +kernel)
private theorem t1728 : ∀ j : Fin 8, cell (1728+j.val) :=
  tile packed_sound 1728 8 (by decide +kernel)
private theorem t1736 : ∀ j : Fin 8, cell (1736+j.val) :=
  tile packed_sound 1736 8 (by decide +kernel)
private theorem t1744 : ∀ j : Fin 8, cell (1744+j.val) :=
  tile packed_sound 1744 8 (by decide +kernel)
private theorem t1752 : ∀ j : Fin 8, cell (1752+j.val) :=
  tile packed_sound 1752 8 (by decide +kernel)
private theorem t1760 : ∀ j : Fin 8, cell (1760+j.val) :=
  tile packed_sound 1760 8 (by decide +kernel)
private theorem t1768 : ∀ j : Fin 8, cell (1768+j.val) :=
  tile packed_sound 1768 8 (by decide +kernel)
private theorem t1776 : ∀ j : Fin 8, cell (1776+j.val) :=
  tile packed_sound 1776 8 (by decide +kernel)
private theorem t1784 : ∀ j : Fin 8, cell (1784+j.val) :=
  tile packed_sound 1784 8 (by decide +kernel)

theorem rows1664 : ∀ j : Fin 128, cell (1664+j.val) :=
  (join (p := cell) (o := 1664) (a := 64) (b := 64)
    (join (p := cell) (o := 1664) (a := 32) (b := 32)
    (join (p := cell) (o := 1664) (a := 16) (b := 16)
    (join (p := cell) (o := 1664) (a := 8) (b := 8)
    t1664 t1672) (join (p := cell) (o := 1680) (a := 8) (b := 8)
    t1680 t1688)) (join (p := cell) (o := 1696) (a := 16) (b := 16)
    (join (p := cell) (o := 1696) (a := 8) (b := 8)
    t1696 t1704) (join (p := cell) (o := 1712) (a := 8) (b := 8)
    t1712 t1720))) (join (p := cell) (o := 1728) (a := 32) (b := 32)
    (join (p := cell) (o := 1728) (a := 16) (b := 16)
    (join (p := cell) (o := 1728) (a := 8) (b := 8)
    t1728 t1736) (join (p := cell) (o := 1744) (a := 8) (b := 8)
    t1744 t1752)) (join (p := cell) (o := 1760) (a := 16) (b := 16)
    (join (p := cell) (o := 1760) (a := 8) (b := 8)
    t1760 t1768) (join (p := cell) (o := 1776) (a := 8) (b := 8)
    t1776 t1784))))

end DeletionCapacity.Upper.BelowFifth
