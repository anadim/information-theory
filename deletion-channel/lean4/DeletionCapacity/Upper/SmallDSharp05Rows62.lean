import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3968 : ∀ j : Fin 4, cell (3968+j.val) :=
  tile sound 3968 4 (by decide +kernel)
private theorem t3972 : ∀ j : Fin 4, cell (3972+j.val) :=
  tile sound 3972 4 (by decide +kernel)
private theorem t3976 : ∀ j : Fin 4, cell (3976+j.val) :=
  tile sound 3976 4 (by decide +kernel)
private theorem t3980 : ∀ j : Fin 4, cell (3980+j.val) :=
  tile sound 3980 4 (by decide +kernel)
private theorem t3984 : ∀ j : Fin 4, cell (3984+j.val) :=
  tile sound 3984 4 (by decide +kernel)
private theorem t3988 : ∀ j : Fin 4, cell (3988+j.val) :=
  tile sound 3988 4 (by decide +kernel)
private theorem t3992 : ∀ j : Fin 4, cell (3992+j.val) :=
  tile sound 3992 4 (by decide +kernel)
private theorem t3996 : ∀ j : Fin 4, cell (3996+j.val) :=
  tile sound 3996 4 (by decide +kernel)
private theorem t4000 : ∀ j : Fin 4, cell (4000+j.val) :=
  tile sound 4000 4 (by decide +kernel)
private theorem t4004 : ∀ j : Fin 4, cell (4004+j.val) :=
  tile sound 4004 4 (by decide +kernel)
private theorem t4008 : ∀ j : Fin 4, cell (4008+j.val) :=
  tile sound 4008 4 (by decide +kernel)
private theorem t4012 : ∀ j : Fin 4, cell (4012+j.val) :=
  tile sound 4012 4 (by decide +kernel)
private theorem t4016 : ∀ j : Fin 4, cell (4016+j.val) :=
  tile sound 4016 4 (by decide +kernel)
private theorem t4020 : ∀ j : Fin 4, cell (4020+j.val) :=
  tile sound 4020 4 (by decide +kernel)
private theorem t4024 : ∀ j : Fin 4, cell (4024+j.val) :=
  tile sound 4024 4 (by decide +kernel)
private theorem t4028 : ∀ j : Fin 4, cell (4028+j.val) :=
  tile sound 4028 4 (by decide +kernel)

theorem rows3968 : ∀ j : Fin 64, cell (3968+j.val) :=
  (join (p := cell) (o := 3968) (a := 32) (b := 32)
    (join (p := cell) (o := 3968) (a := 16) (b := 16)
    (join (p := cell) (o := 3968) (a := 8) (b := 8)
    (join (p := cell) (o := 3968) (a := 4) (b := 4)
    t3968 t3972) (join (p := cell) (o := 3976) (a := 4) (b := 4)
    t3976 t3980)) (join (p := cell) (o := 3984) (a := 8) (b := 8)
    (join (p := cell) (o := 3984) (a := 4) (b := 4)
    t3984 t3988) (join (p := cell) (o := 3992) (a := 4) (b := 4)
    t3992 t3996))) (join (p := cell) (o := 4000) (a := 16) (b := 16)
    (join (p := cell) (o := 4000) (a := 8) (b := 8)
    (join (p := cell) (o := 4000) (a := 4) (b := 4)
    t4000 t4004) (join (p := cell) (o := 4008) (a := 4) (b := 4)
    t4008 t4012)) (join (p := cell) (o := 4016) (a := 8) (b := 8)
    (join (p := cell) (o := 4016) (a := 4) (b := 4)
    t4016 t4020) (join (p := cell) (o := 4024) (a := 4) (b := 4)
    t4024 t4028))))

end DeletionCapacity.Upper.SmallDSharp05
