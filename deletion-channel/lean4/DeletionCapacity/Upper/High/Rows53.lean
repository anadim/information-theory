import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3392 : ∀ j : Fin 4, cell (3392 + j.val) :=
  tile sound 3392 4 (by decide +kernel)
private theorem tile3396 : ∀ j : Fin 4, cell (3396 + j.val) :=
  tile sound 3396 4 (by decide +kernel)
private theorem tile3400 : ∀ j : Fin 4, cell (3400 + j.val) :=
  tile sound 3400 4 (by decide +kernel)
private theorem tile3404 : ∀ j : Fin 4, cell (3404 + j.val) :=
  tile sound 3404 4 (by decide +kernel)
private theorem tile3408 : ∀ j : Fin 4, cell (3408 + j.val) :=
  tile sound 3408 4 (by decide +kernel)
private theorem tile3412 : ∀ j : Fin 4, cell (3412 + j.val) :=
  tile sound 3412 4 (by decide +kernel)
private theorem tile3416 : ∀ j : Fin 4, cell (3416 + j.val) :=
  tile sound 3416 4 (by decide +kernel)
private theorem tile3420 : ∀ j : Fin 4, cell (3420 + j.val) :=
  tile sound 3420 4 (by decide +kernel)
private theorem tile3424 : ∀ j : Fin 4, cell (3424 + j.val) :=
  tile sound 3424 4 (by decide +kernel)
private theorem tile3428 : ∀ j : Fin 4, cell (3428 + j.val) :=
  tile sound 3428 4 (by decide +kernel)
private theorem tile3432 : ∀ j : Fin 4, cell (3432 + j.val) :=
  tile sound 3432 4 (by decide +kernel)
private theorem tile3436 : ∀ j : Fin 4, cell (3436 + j.val) :=
  tile sound 3436 4 (by decide +kernel)
private theorem tile3440 : ∀ j : Fin 4, cell (3440 + j.val) :=
  tile sound 3440 4 (by decide +kernel)
private theorem tile3444 : ∀ j : Fin 4, cell (3444 + j.val) :=
  tile sound 3444 4 (by decide +kernel)
private theorem tile3448 : ∀ j : Fin 4, cell (3448 + j.val) :=
  tile sound 3448 4 (by decide +kernel)
private theorem tile3452 : ∀ j : Fin 4, cell (3452 + j.val) :=
  tile sound 3452 4 (by decide +kernel)

theorem block3392 : ∀ j : Fin 64, cell (3392 + j.val) :=
  (join (p := cell) (o := 3392) (a := 32) (b := 32)
    (join (p := cell) (o := 3392) (a := 16) (b := 16)
    (join (p := cell) (o := 3392) (a := 8) (b := 8)
    (join (p := cell) (o := 3392) (a := 4) (b := 4)
    tile3392 tile3396) (join (p := cell) (o := 3400) (a := 4) (b := 4)
    tile3400 tile3404)) (join (p := cell) (o := 3408) (a := 8) (b := 8)
    (join (p := cell) (o := 3408) (a := 4) (b := 4)
    tile3408 tile3412) (join (p := cell) (o := 3416) (a := 4) (b := 4)
    tile3416 tile3420))) (join (p := cell) (o := 3424) (a := 16) (b := 16)
    (join (p := cell) (o := 3424) (a := 8) (b := 8)
    (join (p := cell) (o := 3424) (a := 4) (b := 4)
    tile3424 tile3428) (join (p := cell) (o := 3432) (a := 4) (b := 4)
    tile3432 tile3436)) (join (p := cell) (o := 3440) (a := 8) (b := 8)
    (join (p := cell) (o := 3440) (a := 4) (b := 4)
    tile3440 tile3444) (join (p := cell) (o := 3448) (a := 4) (b := 4)
    tile3448 tile3452))))

end DeletionCapacity.Upper.High
