import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t6272 : ∀ j : Fin 8, cell (6272+j.val) :=
  tile wide_sound 6272 8 (by decide +kernel)
private theorem t6280 : ∀ j : Fin 8, cell (6280+j.val) :=
  tile wide_sound 6280 8 (by decide +kernel)
private theorem t6288 : ∀ j : Fin 8, cell (6288+j.val) :=
  tile wide_sound 6288 8 (by decide +kernel)
private theorem t6296 : ∀ j : Fin 8, cell (6296+j.val) :=
  tile wide_sound 6296 8 (by decide +kernel)
private theorem t6304 : ∀ j : Fin 8, cell (6304+j.val) :=
  tile wide_sound 6304 8 (by decide +kernel)
private theorem t6312 : ∀ j : Fin 8, cell (6312+j.val) :=
  tile wide_sound 6312 8 (by decide +kernel)
private theorem t6320 : ∀ j : Fin 8, cell (6320+j.val) :=
  tile wide_sound 6320 8 (by decide +kernel)
private theorem t6328 : ∀ j : Fin 8, cell (6328+j.val) :=
  tile wide_sound 6328 8 (by decide +kernel)
private theorem t6336 : ∀ j : Fin 8, cell (6336+j.val) :=
  tile wide_sound 6336 8 (by decide +kernel)
private theorem t6344 : ∀ j : Fin 8, cell (6344+j.val) :=
  tile wide_sound 6344 8 (by decide +kernel)
private theorem t6352 : ∀ j : Fin 8, cell (6352+j.val) :=
  tile wide_sound 6352 8 (by decide +kernel)
private theorem t6360 : ∀ j : Fin 8, cell (6360+j.val) :=
  tile wide_sound 6360 8 (by decide +kernel)
private theorem t6368 : ∀ j : Fin 8, cell (6368+j.val) :=
  tile wide_sound 6368 8 (by decide +kernel)
private theorem t6376 : ∀ j : Fin 8, cell (6376+j.val) :=
  tile wide_sound 6376 8 (by decide +kernel)
private theorem t6384 : ∀ j : Fin 8, cell (6384+j.val) :=
  tile wide_sound 6384 8 (by decide +kernel)
private theorem t6392 : ∀ j : Fin 8, cell (6392+j.val) :=
  tile wide_sound 6392 8 (by decide +kernel)

theorem rows6272 : ∀ j : Fin 128, cell (6272+j.val) :=
  (join (p := cell) (o := 6272) (a := 64) (b := 64)
    (join (p := cell) (o := 6272) (a := 32) (b := 32)
    (join (p := cell) (o := 6272) (a := 16) (b := 16)
    (join (p := cell) (o := 6272) (a := 8) (b := 8)
    t6272 t6280) (join (p := cell) (o := 6288) (a := 8) (b := 8)
    t6288 t6296)) (join (p := cell) (o := 6304) (a := 16) (b := 16)
    (join (p := cell) (o := 6304) (a := 8) (b := 8)
    t6304 t6312) (join (p := cell) (o := 6320) (a := 8) (b := 8)
    t6320 t6328))) (join (p := cell) (o := 6336) (a := 32) (b := 32)
    (join (p := cell) (o := 6336) (a := 16) (b := 16)
    (join (p := cell) (o := 6336) (a := 8) (b := 8)
    t6336 t6344) (join (p := cell) (o := 6352) (a := 8) (b := 8)
    t6352 t6360)) (join (p := cell) (o := 6368) (a := 16) (b := 16)
    (join (p := cell) (o := 6368) (a := 8) (b := 8)
    t6368 t6376) (join (p := cell) (o := 6384) (a := 8) (b := 8)
    t6384 t6392))))

end DeletionCapacity.Upper.BelowFifth
