import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3200 : ∀ j : Fin 8, cell (3200+j.val) :=
  tile wide_sound 3200 8 (by decide +kernel)
private theorem t3208 : ∀ j : Fin 8, cell (3208+j.val) :=
  tile wide_sound 3208 8 (by decide +kernel)
private theorem t3216 : ∀ j : Fin 8, cell (3216+j.val) :=
  tile wide_sound 3216 8 (by decide +kernel)
private theorem t3224 : ∀ j : Fin 8, cell (3224+j.val) :=
  tile wide_sound 3224 8 (by decide +kernel)
private theorem t3232 : ∀ j : Fin 8, cell (3232+j.val) :=
  tile wide_sound 3232 8 (by decide +kernel)
private theorem t3240 : ∀ j : Fin 8, cell (3240+j.val) :=
  tile wide_sound 3240 8 (by decide +kernel)
private theorem t3248 : ∀ j : Fin 8, cell (3248+j.val) :=
  tile wide_sound 3248 8 (by decide +kernel)
private theorem t3256 : ∀ j : Fin 8, cell (3256+j.val) :=
  tile wide_sound 3256 8 (by decide +kernel)
private theorem t3264 : ∀ j : Fin 8, cell (3264+j.val) :=
  tile wide_sound 3264 8 (by decide +kernel)
private theorem t3272 : ∀ j : Fin 8, cell (3272+j.val) :=
  tile wide_sound 3272 8 (by decide +kernel)
private theorem t3280 : ∀ j : Fin 8, cell (3280+j.val) :=
  tile wide_sound 3280 8 (by decide +kernel)
private theorem t3288 : ∀ j : Fin 8, cell (3288+j.val) :=
  tile wide_sound 3288 8 (by decide +kernel)
private theorem t3296 : ∀ j : Fin 8, cell (3296+j.val) :=
  tile wide_sound 3296 8 (by decide +kernel)
private theorem t3304 : ∀ j : Fin 8, cell (3304+j.val) :=
  tile wide_sound 3304 8 (by decide +kernel)
private theorem t3312 : ∀ j : Fin 8, cell (3312+j.val) :=
  tile wide_sound 3312 8 (by decide +kernel)
private theorem t3320 : ∀ j : Fin 8, cell (3320+j.val) :=
  tile wide_sound 3320 8 (by decide +kernel)

theorem rows3200 : ∀ j : Fin 128, cell (3200+j.val) :=
  (join (p := cell) (o := 3200) (a := 64) (b := 64)
    (join (p := cell) (o := 3200) (a := 32) (b := 32)
    (join (p := cell) (o := 3200) (a := 16) (b := 16)
    (join (p := cell) (o := 3200) (a := 8) (b := 8)
    t3200 t3208) (join (p := cell) (o := 3216) (a := 8) (b := 8)
    t3216 t3224)) (join (p := cell) (o := 3232) (a := 16) (b := 16)
    (join (p := cell) (o := 3232) (a := 8) (b := 8)
    t3232 t3240) (join (p := cell) (o := 3248) (a := 8) (b := 8)
    t3248 t3256))) (join (p := cell) (o := 3264) (a := 32) (b := 32)
    (join (p := cell) (o := 3264) (a := 16) (b := 16)
    (join (p := cell) (o := 3264) (a := 8) (b := 8)
    t3264 t3272) (join (p := cell) (o := 3280) (a := 8) (b := 8)
    t3280 t3288)) (join (p := cell) (o := 3296) (a := 16) (b := 16)
    (join (p := cell) (o := 3296) (a := 8) (b := 8)
    t3296 t3304) (join (p := cell) (o := 3312) (a := 8) (b := 8)
    t3312 t3320))))

end DeletionCapacity.Upper.BelowFifth
