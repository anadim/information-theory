import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3328 : ∀ j : Fin 4, cell (3328+j.val) :=
  tile sound 3328 4 (by decide +kernel)
private theorem t3332 : ∀ j : Fin 4, cell (3332+j.val) :=
  tile sound 3332 4 (by decide +kernel)
private theorem t3336 : ∀ j : Fin 4, cell (3336+j.val) :=
  tile sound 3336 4 (by decide +kernel)
private theorem t3340 : ∀ j : Fin 4, cell (3340+j.val) :=
  tile sound 3340 4 (by decide +kernel)
private theorem t3344 : ∀ j : Fin 4, cell (3344+j.val) :=
  tile sound 3344 4 (by decide +kernel)
private theorem t3348 : ∀ j : Fin 4, cell (3348+j.val) :=
  tile sound 3348 4 (by decide +kernel)
private theorem t3352 : ∀ j : Fin 4, cell (3352+j.val) :=
  tile sound 3352 4 (by decide +kernel)
private theorem t3356 : ∀ j : Fin 4, cell (3356+j.val) :=
  tile sound 3356 4 (by decide +kernel)
private theorem t3360 : ∀ j : Fin 4, cell (3360+j.val) :=
  tile sound 3360 4 (by decide +kernel)
private theorem t3364 : ∀ j : Fin 4, cell (3364+j.val) :=
  tile sound 3364 4 (by decide +kernel)
private theorem t3368 : ∀ j : Fin 4, cell (3368+j.val) :=
  tile sound 3368 4 (by decide +kernel)
private theorem t3372 : ∀ j : Fin 4, cell (3372+j.val) :=
  tile sound 3372 4 (by decide +kernel)
private theorem t3376 : ∀ j : Fin 4, cell (3376+j.val) :=
  tile sound 3376 4 (by decide +kernel)
private theorem t3380 : ∀ j : Fin 4, cell (3380+j.val) :=
  tile sound 3380 4 (by decide +kernel)
private theorem t3384 : ∀ j : Fin 4, cell (3384+j.val) :=
  tile sound 3384 4 (by decide +kernel)
private theorem t3388 : ∀ j : Fin 4, cell (3388+j.val) :=
  tile sound 3388 4 (by decide +kernel)

theorem rows3328 : ∀ j : Fin 64, cell (3328+j.val) :=
  (join (p := cell) (o := 3328) (a := 32) (b := 32)
    (join (p := cell) (o := 3328) (a := 16) (b := 16)
    (join (p := cell) (o := 3328) (a := 8) (b := 8)
    (join (p := cell) (o := 3328) (a := 4) (b := 4)
    t3328 t3332) (join (p := cell) (o := 3336) (a := 4) (b := 4)
    t3336 t3340)) (join (p := cell) (o := 3344) (a := 8) (b := 8)
    (join (p := cell) (o := 3344) (a := 4) (b := 4)
    t3344 t3348) (join (p := cell) (o := 3352) (a := 4) (b := 4)
    t3352 t3356))) (join (p := cell) (o := 3360) (a := 16) (b := 16)
    (join (p := cell) (o := 3360) (a := 8) (b := 8)
    (join (p := cell) (o := 3360) (a := 4) (b := 4)
    t3360 t3364) (join (p := cell) (o := 3368) (a := 4) (b := 4)
    t3368 t3372)) (join (p := cell) (o := 3376) (a := 8) (b := 8)
    (join (p := cell) (o := 3376) (a := 4) (b := 4)
    t3376 t3380) (join (p := cell) (o := 3384) (a := 4) (b := 4)
    t3384 t3388))))

end DeletionCapacity.Upper.SmallDSharp10
