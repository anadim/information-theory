import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3264 : ∀ j : Fin 4, cell (3264+j.val) :=
  tile sound 3264 4 (by decide +kernel)
private theorem t3268 : ∀ j : Fin 4, cell (3268+j.val) :=
  tile sound 3268 4 (by decide +kernel)
private theorem t3272 : ∀ j : Fin 4, cell (3272+j.val) :=
  tile sound 3272 4 (by decide +kernel)
private theorem t3276 : ∀ j : Fin 4, cell (3276+j.val) :=
  tile sound 3276 4 (by decide +kernel)
private theorem t3280 : ∀ j : Fin 4, cell (3280+j.val) :=
  tile sound 3280 4 (by decide +kernel)
private theorem t3284 : ∀ j : Fin 4, cell (3284+j.val) :=
  tile sound 3284 4 (by decide +kernel)
private theorem t3288 : ∀ j : Fin 4, cell (3288+j.val) :=
  tile sound 3288 4 (by decide +kernel)
private theorem t3292 : ∀ j : Fin 4, cell (3292+j.val) :=
  tile sound 3292 4 (by decide +kernel)
private theorem t3296 : ∀ j : Fin 4, cell (3296+j.val) :=
  tile sound 3296 4 (by decide +kernel)
private theorem t3300 : ∀ j : Fin 4, cell (3300+j.val) :=
  tile sound 3300 4 (by decide +kernel)
private theorem t3304 : ∀ j : Fin 4, cell (3304+j.val) :=
  tile sound 3304 4 (by decide +kernel)
private theorem t3308 : ∀ j : Fin 4, cell (3308+j.val) :=
  tile sound 3308 4 (by decide +kernel)
private theorem t3312 : ∀ j : Fin 4, cell (3312+j.val) :=
  tile sound 3312 4 (by decide +kernel)
private theorem t3316 : ∀ j : Fin 4, cell (3316+j.val) :=
  tile sound 3316 4 (by decide +kernel)
private theorem t3320 : ∀ j : Fin 4, cell (3320+j.val) :=
  tile sound 3320 4 (by decide +kernel)
private theorem t3324 : ∀ j : Fin 4, cell (3324+j.val) :=
  tile sound 3324 4 (by decide +kernel)

theorem rows3264 : ∀ j : Fin 64, cell (3264+j.val) :=
  (join (p := cell) (o := 3264) (a := 32) (b := 32)
    (join (p := cell) (o := 3264) (a := 16) (b := 16)
    (join (p := cell) (o := 3264) (a := 8) (b := 8)
    (join (p := cell) (o := 3264) (a := 4) (b := 4)
    t3264 t3268) (join (p := cell) (o := 3272) (a := 4) (b := 4)
    t3272 t3276)) (join (p := cell) (o := 3280) (a := 8) (b := 8)
    (join (p := cell) (o := 3280) (a := 4) (b := 4)
    t3280 t3284) (join (p := cell) (o := 3288) (a := 4) (b := 4)
    t3288 t3292))) (join (p := cell) (o := 3296) (a := 16) (b := 16)
    (join (p := cell) (o := 3296) (a := 8) (b := 8)
    (join (p := cell) (o := 3296) (a := 4) (b := 4)
    t3296 t3300) (join (p := cell) (o := 3304) (a := 4) (b := 4)
    t3304 t3308)) (join (p := cell) (o := 3312) (a := 8) (b := 8)
    (join (p := cell) (o := 3312) (a := 4) (b := 4)
    t3312 t3316) (join (p := cell) (o := 3320) (a := 4) (b := 4)
    t3320 t3324))))

end DeletionCapacity.Upper.SmallDSharp05
