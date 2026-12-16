import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t6016 : ∀ j : Fin 8, cell (6016+j.val) :=
  tile wide_sound 6016 8 (by decide +kernel)
private theorem t6024 : ∀ j : Fin 8, cell (6024+j.val) :=
  tile wide_sound 6024 8 (by decide +kernel)
private theorem t6032 : ∀ j : Fin 8, cell (6032+j.val) :=
  tile wide_sound 6032 8 (by decide +kernel)
private theorem t6040 : ∀ j : Fin 8, cell (6040+j.val) :=
  tile wide_sound 6040 8 (by decide +kernel)
private theorem t6048 : ∀ j : Fin 8, cell (6048+j.val) :=
  tile wide_sound 6048 8 (by decide +kernel)
private theorem t6056 : ∀ j : Fin 8, cell (6056+j.val) :=
  tile wide_sound 6056 8 (by decide +kernel)
private theorem t6064 : ∀ j : Fin 8, cell (6064+j.val) :=
  tile wide_sound 6064 8 (by decide +kernel)
private theorem t6072 : ∀ j : Fin 8, cell (6072+j.val) :=
  tile wide_sound 6072 8 (by decide +kernel)
private theorem t6080 : ∀ j : Fin 8, cell (6080+j.val) :=
  tile wide_sound 6080 8 (by decide +kernel)
private theorem t6088 : ∀ j : Fin 8, cell (6088+j.val) :=
  tile wide_sound 6088 8 (by decide +kernel)
private theorem t6096 : ∀ j : Fin 8, cell (6096+j.val) :=
  tile wide_sound 6096 8 (by decide +kernel)
private theorem t6104 : ∀ j : Fin 8, cell (6104+j.val) :=
  tile wide_sound 6104 8 (by decide +kernel)
private theorem t6112 : ∀ j : Fin 8, cell (6112+j.val) :=
  tile wide_sound 6112 8 (by decide +kernel)
private theorem t6120 : ∀ j : Fin 8, cell (6120+j.val) :=
  tile wide_sound 6120 8 (by decide +kernel)
private theorem t6128 : ∀ j : Fin 8, cell (6128+j.val) :=
  tile wide_sound 6128 8 (by decide +kernel)
private theorem t6136 : ∀ j : Fin 8, cell (6136+j.val) :=
  tile wide_sound 6136 8 (by decide +kernel)

theorem rows6016 : ∀ j : Fin 128, cell (6016+j.val) :=
  (join (p := cell) (o := 6016) (a := 64) (b := 64)
    (join (p := cell) (o := 6016) (a := 32) (b := 32)
    (join (p := cell) (o := 6016) (a := 16) (b := 16)
    (join (p := cell) (o := 6016) (a := 8) (b := 8)
    t6016 t6024) (join (p := cell) (o := 6032) (a := 8) (b := 8)
    t6032 t6040)) (join (p := cell) (o := 6048) (a := 16) (b := 16)
    (join (p := cell) (o := 6048) (a := 8) (b := 8)
    t6048 t6056) (join (p := cell) (o := 6064) (a := 8) (b := 8)
    t6064 t6072))) (join (p := cell) (o := 6080) (a := 32) (b := 32)
    (join (p := cell) (o := 6080) (a := 16) (b := 16)
    (join (p := cell) (o := 6080) (a := 8) (b := 8)
    t6080 t6088) (join (p := cell) (o := 6096) (a := 8) (b := 8)
    t6096 t6104)) (join (p := cell) (o := 6112) (a := 16) (b := 16)
    (join (p := cell) (o := 6112) (a := 8) (b := 8)
    t6112 t6120) (join (p := cell) (o := 6128) (a := 8) (b := 8)
    t6128 t6136))))

end DeletionCapacity.Upper.BelowFifth
