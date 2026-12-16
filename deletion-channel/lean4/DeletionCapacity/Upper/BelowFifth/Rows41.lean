import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5248 : ∀ j : Fin 8, cell (5248+j.val) :=
  tile wide_sound 5248 8 (by decide +kernel)
private theorem t5256 : ∀ j : Fin 8, cell (5256+j.val) :=
  tile wide_sound 5256 8 (by decide +kernel)
private theorem t5264 : ∀ j : Fin 8, cell (5264+j.val) :=
  tile wide_sound 5264 8 (by decide +kernel)
private theorem t5272 : ∀ j : Fin 8, cell (5272+j.val) :=
  tile wide_sound 5272 8 (by decide +kernel)
private theorem t5280 : ∀ j : Fin 8, cell (5280+j.val) :=
  tile wide_sound 5280 8 (by decide +kernel)
private theorem t5288 : ∀ j : Fin 8, cell (5288+j.val) :=
  tile wide_sound 5288 8 (by decide +kernel)
private theorem t5296 : ∀ j : Fin 8, cell (5296+j.val) :=
  tile wide_sound 5296 8 (by decide +kernel)
private theorem t5304 : ∀ j : Fin 8, cell (5304+j.val) :=
  tile wide_sound 5304 8 (by decide +kernel)
private theorem t5312 : ∀ j : Fin 8, cell (5312+j.val) :=
  tile wide_sound 5312 8 (by decide +kernel)
private theorem t5320 : ∀ j : Fin 8, cell (5320+j.val) :=
  tile wide_sound 5320 8 (by decide +kernel)
private theorem t5328 : ∀ j : Fin 8, cell (5328+j.val) :=
  tile wide_sound 5328 8 (by decide +kernel)
private theorem t5336 : ∀ j : Fin 8, cell (5336+j.val) :=
  tile wide_sound 5336 8 (by decide +kernel)
private theorem t5344 : ∀ j : Fin 8, cell (5344+j.val) :=
  tile wide_sound 5344 8 (by decide +kernel)
private theorem t5352 : ∀ j : Fin 8, cell (5352+j.val) :=
  tile wide_sound 5352 8 (by decide +kernel)
private theorem t5360 : ∀ j : Fin 8, cell (5360+j.val) :=
  tile wide_sound 5360 8 (by decide +kernel)
private theorem t5368 : ∀ j : Fin 8, cell (5368+j.val) :=
  tile wide_sound 5368 8 (by decide +kernel)

theorem rows5248 : ∀ j : Fin 128, cell (5248+j.val) :=
  (join (p := cell) (o := 5248) (a := 64) (b := 64)
    (join (p := cell) (o := 5248) (a := 32) (b := 32)
    (join (p := cell) (o := 5248) (a := 16) (b := 16)
    (join (p := cell) (o := 5248) (a := 8) (b := 8)
    t5248 t5256) (join (p := cell) (o := 5264) (a := 8) (b := 8)
    t5264 t5272)) (join (p := cell) (o := 5280) (a := 16) (b := 16)
    (join (p := cell) (o := 5280) (a := 8) (b := 8)
    t5280 t5288) (join (p := cell) (o := 5296) (a := 8) (b := 8)
    t5296 t5304))) (join (p := cell) (o := 5312) (a := 32) (b := 32)
    (join (p := cell) (o := 5312) (a := 16) (b := 16)
    (join (p := cell) (o := 5312) (a := 8) (b := 8)
    t5312 t5320) (join (p := cell) (o := 5328) (a := 8) (b := 8)
    t5328 t5336)) (join (p := cell) (o := 5344) (a := 16) (b := 16)
    (join (p := cell) (o := 5344) (a := 8) (b := 8)
    t5344 t5352) (join (p := cell) (o := 5360) (a := 8) (b := 8)
    t5360 t5368))))

end DeletionCapacity.Upper.BelowFifth
