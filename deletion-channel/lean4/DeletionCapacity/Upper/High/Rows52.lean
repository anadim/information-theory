import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3328 : ∀ j : Fin 4, cell (3328 + j.val) :=
  tile sound 3328 4 (by decide +kernel)
private theorem tile3332 : ∀ j : Fin 4, cell (3332 + j.val) :=
  tile sound 3332 4 (by decide +kernel)
private theorem tile3336 : ∀ j : Fin 4, cell (3336 + j.val) :=
  tile sound 3336 4 (by decide +kernel)
private theorem tile3340 : ∀ j : Fin 4, cell (3340 + j.val) :=
  tile sound 3340 4 (by decide +kernel)
private theorem tile3344 : ∀ j : Fin 4, cell (3344 + j.val) :=
  tile sound 3344 4 (by decide +kernel)
private theorem tile3348 : ∀ j : Fin 4, cell (3348 + j.val) :=
  tile sound 3348 4 (by decide +kernel)
private theorem tile3352 : ∀ j : Fin 4, cell (3352 + j.val) :=
  tile sound 3352 4 (by decide +kernel)
private theorem tile3356 : ∀ j : Fin 4, cell (3356 + j.val) :=
  tile sound 3356 4 (by decide +kernel)
private theorem tile3360 : ∀ j : Fin 4, cell (3360 + j.val) :=
  tile sound 3360 4 (by decide +kernel)
private theorem tile3364 : ∀ j : Fin 4, cell (3364 + j.val) :=
  tile sound 3364 4 (by decide +kernel)
private theorem tile3368 : ∀ j : Fin 4, cell (3368 + j.val) :=
  tile sound 3368 4 (by decide +kernel)
private theorem tile3372 : ∀ j : Fin 4, cell (3372 + j.val) :=
  tile sound 3372 4 (by decide +kernel)
private theorem tile3376 : ∀ j : Fin 4, cell (3376 + j.val) :=
  tile sound 3376 4 (by decide +kernel)
private theorem tile3380 : ∀ j : Fin 4, cell (3380 + j.val) :=
  tile sound 3380 4 (by decide +kernel)
private theorem tile3384 : ∀ j : Fin 4, cell (3384 + j.val) :=
  tile sound 3384 4 (by decide +kernel)
private theorem tile3388 : ∀ j : Fin 4, cell (3388 + j.val) :=
  tile sound 3388 4 (by decide +kernel)

theorem block3328 : ∀ j : Fin 64, cell (3328 + j.val) :=
  (join (p := cell) (o := 3328) (a := 32) (b := 32)
    (join (p := cell) (o := 3328) (a := 16) (b := 16)
    (join (p := cell) (o := 3328) (a := 8) (b := 8)
    (join (p := cell) (o := 3328) (a := 4) (b := 4)
    tile3328 tile3332) (join (p := cell) (o := 3336) (a := 4) (b := 4)
    tile3336 tile3340)) (join (p := cell) (o := 3344) (a := 8) (b := 8)
    (join (p := cell) (o := 3344) (a := 4) (b := 4)
    tile3344 tile3348) (join (p := cell) (o := 3352) (a := 4) (b := 4)
    tile3352 tile3356))) (join (p := cell) (o := 3360) (a := 16) (b := 16)
    (join (p := cell) (o := 3360) (a := 8) (b := 8)
    (join (p := cell) (o := 3360) (a := 4) (b := 4)
    tile3360 tile3364) (join (p := cell) (o := 3368) (a := 4) (b := 4)
    tile3368 tile3372)) (join (p := cell) (o := 3376) (a := 8) (b := 8)
    (join (p := cell) (o := 3376) (a := 4) (b := 4)
    tile3376 tile3380) (join (p := cell) (o := 3384) (a := 4) (b := 4)
    tile3384 tile3388))))

end DeletionCapacity.Upper.High
