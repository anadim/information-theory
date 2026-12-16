import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3328 : ∀ j : Fin 8, cell (3328+j.val) :=
  tile wide_sound 3328 8 (by decide +kernel)
private theorem t3336 : ∀ j : Fin 8, cell (3336+j.val) :=
  tile wide_sound 3336 8 (by decide +kernel)
private theorem t3344 : ∀ j : Fin 8, cell (3344+j.val) :=
  tile wide_sound 3344 8 (by decide +kernel)
private theorem t3352 : ∀ j : Fin 8, cell (3352+j.val) :=
  tile wide_sound 3352 8 (by decide +kernel)
private theorem t3360 : ∀ j : Fin 8, cell (3360+j.val) :=
  tile wide_sound 3360 8 (by decide +kernel)
private theorem t3368 : ∀ j : Fin 8, cell (3368+j.val) :=
  tile wide_sound 3368 8 (by decide +kernel)
private theorem t3376 : ∀ j : Fin 8, cell (3376+j.val) :=
  tile wide_sound 3376 8 (by decide +kernel)
private theorem t3384 : ∀ j : Fin 8, cell (3384+j.val) :=
  tile wide_sound 3384 8 (by decide +kernel)
private theorem t3392 : ∀ j : Fin 8, cell (3392+j.val) :=
  tile wide_sound 3392 8 (by decide +kernel)
private theorem t3400 : ∀ j : Fin 8, cell (3400+j.val) :=
  tile wide_sound 3400 8 (by decide +kernel)
private theorem t3408 : ∀ j : Fin 8, cell (3408+j.val) :=
  tile wide_sound 3408 8 (by decide +kernel)
private theorem t3416 : ∀ j : Fin 8, cell (3416+j.val) :=
  tile wide_sound 3416 8 (by decide +kernel)
private theorem t3424 : ∀ j : Fin 8, cell (3424+j.val) :=
  tile wide_sound 3424 8 (by decide +kernel)
private theorem t3432 : ∀ j : Fin 8, cell (3432+j.val) :=
  tile wide_sound 3432 8 (by decide +kernel)
private theorem t3440 : ∀ j : Fin 8, cell (3440+j.val) :=
  tile wide_sound 3440 8 (by decide +kernel)
private theorem t3448 : ∀ j : Fin 8, cell (3448+j.val) :=
  tile wide_sound 3448 8 (by decide +kernel)

theorem rows3328 : ∀ j : Fin 128, cell (3328+j.val) :=
  (join (p := cell) (o := 3328) (a := 64) (b := 64)
    (join (p := cell) (o := 3328) (a := 32) (b := 32)
    (join (p := cell) (o := 3328) (a := 16) (b := 16)
    (join (p := cell) (o := 3328) (a := 8) (b := 8)
    t3328 t3336) (join (p := cell) (o := 3344) (a := 8) (b := 8)
    t3344 t3352)) (join (p := cell) (o := 3360) (a := 16) (b := 16)
    (join (p := cell) (o := 3360) (a := 8) (b := 8)
    t3360 t3368) (join (p := cell) (o := 3376) (a := 8) (b := 8)
    t3376 t3384))) (join (p := cell) (o := 3392) (a := 32) (b := 32)
    (join (p := cell) (o := 3392) (a := 16) (b := 16)
    (join (p := cell) (o := 3392) (a := 8) (b := 8)
    t3392 t3400) (join (p := cell) (o := 3408) (a := 8) (b := 8)
    t3408 t3416)) (join (p := cell) (o := 3424) (a := 16) (b := 16)
    (join (p := cell) (o := 3424) (a := 8) (b := 8)
    t3424 t3432) (join (p := cell) (o := 3440) (a := 8) (b := 8)
    t3440 t3448))))

end DeletionCapacity.Upper.BelowFifth
