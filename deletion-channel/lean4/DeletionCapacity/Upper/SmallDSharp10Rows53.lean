import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3392 : ∀ j : Fin 4, cell (3392+j.val) :=
  tile sound 3392 4 (by decide +kernel)
private theorem t3396 : ∀ j : Fin 4, cell (3396+j.val) :=
  tile sound 3396 4 (by decide +kernel)
private theorem t3400 : ∀ j : Fin 4, cell (3400+j.val) :=
  tile sound 3400 4 (by decide +kernel)
private theorem t3404 : ∀ j : Fin 4, cell (3404+j.val) :=
  tile sound 3404 4 (by decide +kernel)
private theorem t3408 : ∀ j : Fin 4, cell (3408+j.val) :=
  tile sound 3408 4 (by decide +kernel)
private theorem t3412 : ∀ j : Fin 4, cell (3412+j.val) :=
  tile sound 3412 4 (by decide +kernel)
private theorem t3416 : ∀ j : Fin 4, cell (3416+j.val) :=
  tile sound 3416 4 (by decide +kernel)
private theorem t3420 : ∀ j : Fin 4, cell (3420+j.val) :=
  tile sound 3420 4 (by decide +kernel)
private theorem t3424 : ∀ j : Fin 4, cell (3424+j.val) :=
  tile sound 3424 4 (by decide +kernel)
private theorem t3428 : ∀ j : Fin 4, cell (3428+j.val) :=
  tile sound 3428 4 (by decide +kernel)
private theorem t3432 : ∀ j : Fin 4, cell (3432+j.val) :=
  tile sound 3432 4 (by decide +kernel)
private theorem t3436 : ∀ j : Fin 4, cell (3436+j.val) :=
  tile sound 3436 4 (by decide +kernel)
private theorem t3440 : ∀ j : Fin 4, cell (3440+j.val) :=
  tile sound 3440 4 (by decide +kernel)
private theorem t3444 : ∀ j : Fin 4, cell (3444+j.val) :=
  tile sound 3444 4 (by decide +kernel)
private theorem t3448 : ∀ j : Fin 4, cell (3448+j.val) :=
  tile sound 3448 4 (by decide +kernel)
private theorem t3452 : ∀ j : Fin 4, cell (3452+j.val) :=
  tile sound 3452 4 (by decide +kernel)

theorem rows3392 : ∀ j : Fin 64, cell (3392+j.val) :=
  (join (p := cell) (o := 3392) (a := 32) (b := 32)
    (join (p := cell) (o := 3392) (a := 16) (b := 16)
    (join (p := cell) (o := 3392) (a := 8) (b := 8)
    (join (p := cell) (o := 3392) (a := 4) (b := 4)
    t3392 t3396) (join (p := cell) (o := 3400) (a := 4) (b := 4)
    t3400 t3404)) (join (p := cell) (o := 3408) (a := 8) (b := 8)
    (join (p := cell) (o := 3408) (a := 4) (b := 4)
    t3408 t3412) (join (p := cell) (o := 3416) (a := 4) (b := 4)
    t3416 t3420))) (join (p := cell) (o := 3424) (a := 16) (b := 16)
    (join (p := cell) (o := 3424) (a := 8) (b := 8)
    (join (p := cell) (o := 3424) (a := 4) (b := 4)
    t3424 t3428) (join (p := cell) (o := 3432) (a := 4) (b := 4)
    t3432 t3436)) (join (p := cell) (o := 3440) (a := 8) (b := 8)
    (join (p := cell) (o := 3440) (a := 4) (b := 4)
    t3440 t3444) (join (p := cell) (o := 3448) (a := 4) (b := 4)
    t3448 t3452))))

end DeletionCapacity.Upper.SmallDSharp10
