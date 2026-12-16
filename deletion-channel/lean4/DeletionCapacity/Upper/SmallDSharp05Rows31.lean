import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1984 : ∀ j : Fin 4, cell (1984+j.val) :=
  tile sound 1984 4 (by decide +kernel)
private theorem t1988 : ∀ j : Fin 4, cell (1988+j.val) :=
  tile sound 1988 4 (by decide +kernel)
private theorem t1992 : ∀ j : Fin 4, cell (1992+j.val) :=
  tile sound 1992 4 (by decide +kernel)
private theorem t1996 : ∀ j : Fin 4, cell (1996+j.val) :=
  tile sound 1996 4 (by decide +kernel)
private theorem t2000 : ∀ j : Fin 4, cell (2000+j.val) :=
  tile sound 2000 4 (by decide +kernel)
private theorem t2004 : ∀ j : Fin 4, cell (2004+j.val) :=
  tile sound 2004 4 (by decide +kernel)
private theorem t2008 : ∀ j : Fin 4, cell (2008+j.val) :=
  tile sound 2008 4 (by decide +kernel)
private theorem t2012 : ∀ j : Fin 4, cell (2012+j.val) :=
  tile sound 2012 4 (by decide +kernel)
private theorem t2016 : ∀ j : Fin 4, cell (2016+j.val) :=
  tile sound 2016 4 (by decide +kernel)
private theorem t2020 : ∀ j : Fin 4, cell (2020+j.val) :=
  tile sound 2020 4 (by decide +kernel)
private theorem t2024 : ∀ j : Fin 4, cell (2024+j.val) :=
  tile sound 2024 4 (by decide +kernel)
private theorem t2028 : ∀ j : Fin 4, cell (2028+j.val) :=
  tile sound 2028 4 (by decide +kernel)
private theorem t2032 : ∀ j : Fin 4, cell (2032+j.val) :=
  tile sound 2032 4 (by decide +kernel)
private theorem t2036 : ∀ j : Fin 4, cell (2036+j.val) :=
  tile sound 2036 4 (by decide +kernel)
private theorem t2040 : ∀ j : Fin 4, cell (2040+j.val) :=
  tile sound 2040 4 (by decide +kernel)
private theorem t2044 : ∀ j : Fin 4, cell (2044+j.val) :=
  tile sound 2044 4 (by decide +kernel)

theorem rows1984 : ∀ j : Fin 64, cell (1984+j.val) :=
  (join (p := cell) (o := 1984) (a := 32) (b := 32)
    (join (p := cell) (o := 1984) (a := 16) (b := 16)
    (join (p := cell) (o := 1984) (a := 8) (b := 8)
    (join (p := cell) (o := 1984) (a := 4) (b := 4)
    t1984 t1988) (join (p := cell) (o := 1992) (a := 4) (b := 4)
    t1992 t1996)) (join (p := cell) (o := 2000) (a := 8) (b := 8)
    (join (p := cell) (o := 2000) (a := 4) (b := 4)
    t2000 t2004) (join (p := cell) (o := 2008) (a := 4) (b := 4)
    t2008 t2012))) (join (p := cell) (o := 2016) (a := 16) (b := 16)
    (join (p := cell) (o := 2016) (a := 8) (b := 8)
    (join (p := cell) (o := 2016) (a := 4) (b := 4)
    t2016 t2020) (join (p := cell) (o := 2024) (a := 4) (b := 4)
    t2024 t2028)) (join (p := cell) (o := 2032) (a := 8) (b := 8)
    (join (p := cell) (o := 2032) (a := 4) (b := 4)
    t2032 t2036) (join (p := cell) (o := 2040) (a := 4) (b := 4)
    t2040 t2044))))

end DeletionCapacity.Upper.SmallDSharp05
