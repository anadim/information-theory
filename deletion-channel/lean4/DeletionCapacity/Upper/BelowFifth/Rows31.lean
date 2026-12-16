import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3968 : ∀ j : Fin 8, cell (3968+j.val) :=
  tile wide_sound 3968 8 (by decide +kernel)
private theorem t3976 : ∀ j : Fin 8, cell (3976+j.val) :=
  tile wide_sound 3976 8 (by decide +kernel)
private theorem t3984 : ∀ j : Fin 8, cell (3984+j.val) :=
  tile wide_sound 3984 8 (by decide +kernel)
private theorem t3992 : ∀ j : Fin 8, cell (3992+j.val) :=
  tile wide_sound 3992 8 (by decide +kernel)
private theorem t4000 : ∀ j : Fin 8, cell (4000+j.val) :=
  tile wide_sound 4000 8 (by decide +kernel)
private theorem t4008 : ∀ j : Fin 8, cell (4008+j.val) :=
  tile wide_sound 4008 8 (by decide +kernel)
private theorem t4016 : ∀ j : Fin 8, cell (4016+j.val) :=
  tile wide_sound 4016 8 (by decide +kernel)
private theorem t4024 : ∀ j : Fin 8, cell (4024+j.val) :=
  tile wide_sound 4024 8 (by decide +kernel)
private theorem t4032 : ∀ j : Fin 8, cell (4032+j.val) :=
  tile wide_sound 4032 8 (by decide +kernel)
private theorem t4040 : ∀ j : Fin 8, cell (4040+j.val) :=
  tile wide_sound 4040 8 (by decide +kernel)
private theorem t4048 : ∀ j : Fin 8, cell (4048+j.val) :=
  tile wide_sound 4048 8 (by decide +kernel)
private theorem t4056 : ∀ j : Fin 8, cell (4056+j.val) :=
  tile wide_sound 4056 8 (by decide +kernel)
private theorem t4064 : ∀ j : Fin 8, cell (4064+j.val) :=
  tile wide_sound 4064 8 (by decide +kernel)
private theorem t4072 : ∀ j : Fin 8, cell (4072+j.val) :=
  tile wide_sound 4072 8 (by decide +kernel)
private theorem t4080 : ∀ j : Fin 8, cell (4080+j.val) :=
  tile wide_sound 4080 8 (by decide +kernel)
private theorem t4088 : ∀ j : Fin 8, cell (4088+j.val) :=
  tile wide_sound 4088 8 (by decide +kernel)

theorem rows3968 : ∀ j : Fin 128, cell (3968+j.val) :=
  (join (p := cell) (o := 3968) (a := 64) (b := 64)
    (join (p := cell) (o := 3968) (a := 32) (b := 32)
    (join (p := cell) (o := 3968) (a := 16) (b := 16)
    (join (p := cell) (o := 3968) (a := 8) (b := 8)
    t3968 t3976) (join (p := cell) (o := 3984) (a := 8) (b := 8)
    t3984 t3992)) (join (p := cell) (o := 4000) (a := 16) (b := 16)
    (join (p := cell) (o := 4000) (a := 8) (b := 8)
    t4000 t4008) (join (p := cell) (o := 4016) (a := 8) (b := 8)
    t4016 t4024))) (join (p := cell) (o := 4032) (a := 32) (b := 32)
    (join (p := cell) (o := 4032) (a := 16) (b := 16)
    (join (p := cell) (o := 4032) (a := 8) (b := 8)
    t4032 t4040) (join (p := cell) (o := 4048) (a := 8) (b := 8)
    t4048 t4056)) (join (p := cell) (o := 4064) (a := 16) (b := 16)
    (join (p := cell) (o := 4064) (a := 8) (b := 8)
    t4064 t4072) (join (p := cell) (o := 4080) (a := 8) (b := 8)
    t4080 t4088))))

end DeletionCapacity.Upper.BelowFifth
