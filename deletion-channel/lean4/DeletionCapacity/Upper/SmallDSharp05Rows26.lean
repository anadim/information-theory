import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1664 : ∀ j : Fin 4, cell (1664+j.val) :=
  tile sound 1664 4 (by decide +kernel)
private theorem t1668 : ∀ j : Fin 4, cell (1668+j.val) :=
  tile sound 1668 4 (by decide +kernel)
private theorem t1672 : ∀ j : Fin 4, cell (1672+j.val) :=
  tile sound 1672 4 (by decide +kernel)
private theorem t1676 : ∀ j : Fin 4, cell (1676+j.val) :=
  tile sound 1676 4 (by decide +kernel)
private theorem t1680 : ∀ j : Fin 4, cell (1680+j.val) :=
  tile sound 1680 4 (by decide +kernel)
private theorem t1684 : ∀ j : Fin 4, cell (1684+j.val) :=
  tile sound 1684 4 (by decide +kernel)
private theorem t1688 : ∀ j : Fin 4, cell (1688+j.val) :=
  tile sound 1688 4 (by decide +kernel)
private theorem t1692 : ∀ j : Fin 4, cell (1692+j.val) :=
  tile sound 1692 4 (by decide +kernel)
private theorem t1696 : ∀ j : Fin 4, cell (1696+j.val) :=
  tile sound 1696 4 (by decide +kernel)
private theorem t1700 : ∀ j : Fin 4, cell (1700+j.val) :=
  tile sound 1700 4 (by decide +kernel)
private theorem t1704 : ∀ j : Fin 4, cell (1704+j.val) :=
  tile sound 1704 4 (by decide +kernel)
private theorem t1708 : ∀ j : Fin 4, cell (1708+j.val) :=
  tile sound 1708 4 (by decide +kernel)
private theorem t1712 : ∀ j : Fin 4, cell (1712+j.val) :=
  tile sound 1712 4 (by decide +kernel)
private theorem t1716 : ∀ j : Fin 4, cell (1716+j.val) :=
  tile sound 1716 4 (by decide +kernel)
private theorem t1720 : ∀ j : Fin 4, cell (1720+j.val) :=
  tile sound 1720 4 (by decide +kernel)
private theorem t1724 : ∀ j : Fin 4, cell (1724+j.val) :=
  tile sound 1724 4 (by decide +kernel)

theorem rows1664 : ∀ j : Fin 64, cell (1664+j.val) :=
  (join (p := cell) (o := 1664) (a := 32) (b := 32)
    (join (p := cell) (o := 1664) (a := 16) (b := 16)
    (join (p := cell) (o := 1664) (a := 8) (b := 8)
    (join (p := cell) (o := 1664) (a := 4) (b := 4)
    t1664 t1668) (join (p := cell) (o := 1672) (a := 4) (b := 4)
    t1672 t1676)) (join (p := cell) (o := 1680) (a := 8) (b := 8)
    (join (p := cell) (o := 1680) (a := 4) (b := 4)
    t1680 t1684) (join (p := cell) (o := 1688) (a := 4) (b := 4)
    t1688 t1692))) (join (p := cell) (o := 1696) (a := 16) (b := 16)
    (join (p := cell) (o := 1696) (a := 8) (b := 8)
    (join (p := cell) (o := 1696) (a := 4) (b := 4)
    t1696 t1700) (join (p := cell) (o := 1704) (a := 4) (b := 4)
    t1704 t1708)) (join (p := cell) (o := 1712) (a := 8) (b := 8)
    (join (p := cell) (o := 1712) (a := 4) (b := 4)
    t1712 t1716) (join (p := cell) (o := 1720) (a := 4) (b := 4)
    t1720 t1724))))

end DeletionCapacity.Upper.SmallDSharp05
