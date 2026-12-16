import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4224 : ∀ j : Fin 8, cell (4224+j.val) :=
  tile wide_sound 4224 8 (by decide +kernel)
private theorem t4232 : ∀ j : Fin 8, cell (4232+j.val) :=
  tile wide_sound 4232 8 (by decide +kernel)
private theorem t4240 : ∀ j : Fin 8, cell (4240+j.val) :=
  tile wide_sound 4240 8 (by decide +kernel)
private theorem t4248 : ∀ j : Fin 8, cell (4248+j.val) :=
  tile wide_sound 4248 8 (by decide +kernel)
private theorem t4256 : ∀ j : Fin 8, cell (4256+j.val) :=
  tile wide_sound 4256 8 (by decide +kernel)
private theorem t4264 : ∀ j : Fin 8, cell (4264+j.val) :=
  tile wide_sound 4264 8 (by decide +kernel)
private theorem t4272 : ∀ j : Fin 8, cell (4272+j.val) :=
  tile wide_sound 4272 8 (by decide +kernel)
private theorem t4280 : ∀ j : Fin 8, cell (4280+j.val) :=
  tile wide_sound 4280 8 (by decide +kernel)
private theorem t4288 : ∀ j : Fin 8, cell (4288+j.val) :=
  tile wide_sound 4288 8 (by decide +kernel)
private theorem t4296 : ∀ j : Fin 8, cell (4296+j.val) :=
  tile wide_sound 4296 8 (by decide +kernel)
private theorem t4304 : ∀ j : Fin 8, cell (4304+j.val) :=
  tile wide_sound 4304 8 (by decide +kernel)
private theorem t4312 : ∀ j : Fin 8, cell (4312+j.val) :=
  tile wide_sound 4312 8 (by decide +kernel)
private theorem t4320 : ∀ j : Fin 8, cell (4320+j.val) :=
  tile wide_sound 4320 8 (by decide +kernel)
private theorem t4328 : ∀ j : Fin 8, cell (4328+j.val) :=
  tile wide_sound 4328 8 (by decide +kernel)
private theorem t4336 : ∀ j : Fin 8, cell (4336+j.val) :=
  tile wide_sound 4336 8 (by decide +kernel)
private theorem t4344 : ∀ j : Fin 8, cell (4344+j.val) :=
  tile wide_sound 4344 8 (by decide +kernel)

theorem rows4224 : ∀ j : Fin 128, cell (4224+j.val) :=
  (join (p := cell) (o := 4224) (a := 64) (b := 64)
    (join (p := cell) (o := 4224) (a := 32) (b := 32)
    (join (p := cell) (o := 4224) (a := 16) (b := 16)
    (join (p := cell) (o := 4224) (a := 8) (b := 8)
    t4224 t4232) (join (p := cell) (o := 4240) (a := 8) (b := 8)
    t4240 t4248)) (join (p := cell) (o := 4256) (a := 16) (b := 16)
    (join (p := cell) (o := 4256) (a := 8) (b := 8)
    t4256 t4264) (join (p := cell) (o := 4272) (a := 8) (b := 8)
    t4272 t4280))) (join (p := cell) (o := 4288) (a := 32) (b := 32)
    (join (p := cell) (o := 4288) (a := 16) (b := 16)
    (join (p := cell) (o := 4288) (a := 8) (b := 8)
    t4288 t4296) (join (p := cell) (o := 4304) (a := 8) (b := 8)
    t4304 t4312)) (join (p := cell) (o := 4320) (a := 16) (b := 16)
    (join (p := cell) (o := 4320) (a := 8) (b := 8)
    t4320 t4328) (join (p := cell) (o := 4336) (a := 8) (b := 8)
    t4336 t4344))))

end DeletionCapacity.Upper.BelowFifth
