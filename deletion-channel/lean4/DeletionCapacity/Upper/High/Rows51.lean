import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3264 : ∀ j : Fin 4, cell (3264 + j.val) :=
  tile sound 3264 4 (by decide +kernel)
private theorem tile3268 : ∀ j : Fin 4, cell (3268 + j.val) :=
  tile sound 3268 4 (by decide +kernel)
private theorem tile3272 : ∀ j : Fin 4, cell (3272 + j.val) :=
  tile sound 3272 4 (by decide +kernel)
private theorem tile3276 : ∀ j : Fin 4, cell (3276 + j.val) :=
  tile sound 3276 4 (by decide +kernel)
private theorem tile3280 : ∀ j : Fin 4, cell (3280 + j.val) :=
  tile sound 3280 4 (by decide +kernel)
private theorem tile3284 : ∀ j : Fin 4, cell (3284 + j.val) :=
  tile sound 3284 4 (by decide +kernel)
private theorem tile3288 : ∀ j : Fin 4, cell (3288 + j.val) :=
  tile sound 3288 4 (by decide +kernel)
private theorem tile3292 : ∀ j : Fin 4, cell (3292 + j.val) :=
  tile sound 3292 4 (by decide +kernel)
private theorem tile3296 : ∀ j : Fin 4, cell (3296 + j.val) :=
  tile sound 3296 4 (by decide +kernel)
private theorem tile3300 : ∀ j : Fin 4, cell (3300 + j.val) :=
  tile sound 3300 4 (by decide +kernel)
private theorem tile3304 : ∀ j : Fin 4, cell (3304 + j.val) :=
  tile sound 3304 4 (by decide +kernel)
private theorem tile3308 : ∀ j : Fin 4, cell (3308 + j.val) :=
  tile sound 3308 4 (by decide +kernel)
private theorem tile3312 : ∀ j : Fin 4, cell (3312 + j.val) :=
  tile sound 3312 4 (by decide +kernel)
private theorem tile3316 : ∀ j : Fin 4, cell (3316 + j.val) :=
  tile sound 3316 4 (by decide +kernel)
private theorem tile3320 : ∀ j : Fin 4, cell (3320 + j.val) :=
  tile sound 3320 4 (by decide +kernel)
private theorem tile3324 : ∀ j : Fin 4, cell (3324 + j.val) :=
  tile sound 3324 4 (by decide +kernel)

theorem block3264 : ∀ j : Fin 64, cell (3264 + j.val) :=
  (join (p := cell) (o := 3264) (a := 32) (b := 32)
    (join (p := cell) (o := 3264) (a := 16) (b := 16)
    (join (p := cell) (o := 3264) (a := 8) (b := 8)
    (join (p := cell) (o := 3264) (a := 4) (b := 4)
    tile3264 tile3268) (join (p := cell) (o := 3272) (a := 4) (b := 4)
    tile3272 tile3276)) (join (p := cell) (o := 3280) (a := 8) (b := 8)
    (join (p := cell) (o := 3280) (a := 4) (b := 4)
    tile3280 tile3284) (join (p := cell) (o := 3288) (a := 4) (b := 4)
    tile3288 tile3292))) (join (p := cell) (o := 3296) (a := 16) (b := 16)
    (join (p := cell) (o := 3296) (a := 8) (b := 8)
    (join (p := cell) (o := 3296) (a := 4) (b := 4)
    tile3296 tile3300) (join (p := cell) (o := 3304) (a := 4) (b := 4)
    tile3304 tile3308)) (join (p := cell) (o := 3312) (a := 8) (b := 8)
    (join (p := cell) (o := 3312) (a := 4) (b := 4)
    tile3312 tile3316) (join (p := cell) (o := 3320) (a := 4) (b := 4)
    tile3320 tile3324))))

end DeletionCapacity.Upper.High
