import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1984 : ∀ j : Fin 4, cell (1984 + j.val) :=
  tile sound 1984 4 (by decide +kernel)
private theorem tile1988 : ∀ j : Fin 4, cell (1988 + j.val) :=
  tile sound 1988 4 (by decide +kernel)
private theorem tile1992 : ∀ j : Fin 4, cell (1992 + j.val) :=
  tile sound 1992 4 (by decide +kernel)
private theorem tile1996 : ∀ j : Fin 4, cell (1996 + j.val) :=
  tile sound 1996 4 (by decide +kernel)
private theorem tile2000 : ∀ j : Fin 4, cell (2000 + j.val) :=
  tile sound 2000 4 (by decide +kernel)
private theorem tile2004 : ∀ j : Fin 4, cell (2004 + j.val) :=
  tile sound 2004 4 (by decide +kernel)
private theorem tile2008 : ∀ j : Fin 4, cell (2008 + j.val) :=
  tile sound 2008 4 (by decide +kernel)
private theorem tile2012 : ∀ j : Fin 4, cell (2012 + j.val) :=
  tile sound 2012 4 (by decide +kernel)
private theorem tile2016 : ∀ j : Fin 4, cell (2016 + j.val) :=
  tile sound 2016 4 (by decide +kernel)
private theorem tile2020 : ∀ j : Fin 4, cell (2020 + j.val) :=
  tile sound 2020 4 (by decide +kernel)
private theorem tile2024 : ∀ j : Fin 4, cell (2024 + j.val) :=
  tile sound 2024 4 (by decide +kernel)
private theorem tile2028 : ∀ j : Fin 4, cell (2028 + j.val) :=
  tile sound 2028 4 (by decide +kernel)
private theorem tile2032 : ∀ j : Fin 4, cell (2032 + j.val) :=
  tile sound 2032 4 (by decide +kernel)
private theorem tile2036 : ∀ j : Fin 4, cell (2036 + j.val) :=
  tile sound 2036 4 (by decide +kernel)
private theorem tile2040 : ∀ j : Fin 4, cell (2040 + j.val) :=
  tile sound 2040 4 (by decide +kernel)
private theorem tile2044 : ∀ j : Fin 4, cell (2044 + j.val) :=
  tile sound 2044 4 (by decide +kernel)

theorem block1984 : ∀ j : Fin 64, cell (1984 + j.val) :=
  (join (p := cell) (o := 1984) (a := 32) (b := 32)
    (join (p := cell) (o := 1984) (a := 16) (b := 16)
    (join (p := cell) (o := 1984) (a := 8) (b := 8)
    (join (p := cell) (o := 1984) (a := 4) (b := 4)
    tile1984 tile1988) (join (p := cell) (o := 1992) (a := 4) (b := 4)
    tile1992 tile1996)) (join (p := cell) (o := 2000) (a := 8) (b := 8)
    (join (p := cell) (o := 2000) (a := 4) (b := 4)
    tile2000 tile2004) (join (p := cell) (o := 2008) (a := 4) (b := 4)
    tile2008 tile2012))) (join (p := cell) (o := 2016) (a := 16) (b := 16)
    (join (p := cell) (o := 2016) (a := 8) (b := 8)
    (join (p := cell) (o := 2016) (a := 4) (b := 4)
    tile2016 tile2020) (join (p := cell) (o := 2024) (a := 4) (b := 4)
    tile2024 tile2028)) (join (p := cell) (o := 2032) (a := 8) (b := 8)
    (join (p := cell) (o := 2032) (a := 4) (b := 4)
    tile2032 tile2036) (join (p := cell) (o := 2040) (a := 4) (b := 4)
    tile2040 tile2044))))

end DeletionCapacity.Upper.High
