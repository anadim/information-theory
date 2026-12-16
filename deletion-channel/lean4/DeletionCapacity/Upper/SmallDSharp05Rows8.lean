import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t512 : ∀ j : Fin 4, cell (512+j.val) :=
  tile sound 512 4 (by decide +kernel)
private theorem t516 : ∀ j : Fin 4, cell (516+j.val) :=
  tile sound 516 4 (by decide +kernel)
private theorem t520 : ∀ j : Fin 4, cell (520+j.val) :=
  tile sound 520 4 (by decide +kernel)
private theorem t524 : ∀ j : Fin 4, cell (524+j.val) :=
  tile sound 524 4 (by decide +kernel)
private theorem t528 : ∀ j : Fin 4, cell (528+j.val) :=
  tile sound 528 4 (by decide +kernel)
private theorem t532 : ∀ j : Fin 4, cell (532+j.val) :=
  tile sound 532 4 (by decide +kernel)
private theorem t536 : ∀ j : Fin 4, cell (536+j.val) :=
  tile sound 536 4 (by decide +kernel)
private theorem t540 : ∀ j : Fin 4, cell (540+j.val) :=
  tile sound 540 4 (by decide +kernel)
private theorem t544 : ∀ j : Fin 4, cell (544+j.val) :=
  tile sound 544 4 (by decide +kernel)
private theorem t548 : ∀ j : Fin 4, cell (548+j.val) :=
  tile sound 548 4 (by decide +kernel)
private theorem t552 : ∀ j : Fin 4, cell (552+j.val) :=
  tile sound 552 4 (by decide +kernel)
private theorem t556 : ∀ j : Fin 4, cell (556+j.val) :=
  tile sound 556 4 (by decide +kernel)
private theorem t560 : ∀ j : Fin 4, cell (560+j.val) :=
  tile sound 560 4 (by decide +kernel)
private theorem t564 : ∀ j : Fin 4, cell (564+j.val) :=
  tile sound 564 4 (by decide +kernel)
private theorem t568 : ∀ j : Fin 4, cell (568+j.val) :=
  tile sound 568 4 (by decide +kernel)
private theorem t572 : ∀ j : Fin 4, cell (572+j.val) :=
  tile sound 572 4 (by decide +kernel)

theorem rows512 : ∀ j : Fin 64, cell (512+j.val) :=
  (join (p := cell) (o := 512) (a := 32) (b := 32)
    (join (p := cell) (o := 512) (a := 16) (b := 16)
    (join (p := cell) (o := 512) (a := 8) (b := 8)
    (join (p := cell) (o := 512) (a := 4) (b := 4)
    t512 t516) (join (p := cell) (o := 520) (a := 4) (b := 4)
    t520 t524)) (join (p := cell) (o := 528) (a := 8) (b := 8)
    (join (p := cell) (o := 528) (a := 4) (b := 4)
    t528 t532) (join (p := cell) (o := 536) (a := 4) (b := 4)
    t536 t540))) (join (p := cell) (o := 544) (a := 16) (b := 16)
    (join (p := cell) (o := 544) (a := 8) (b := 8)
    (join (p := cell) (o := 544) (a := 4) (b := 4)
    t544 t548) (join (p := cell) (o := 552) (a := 4) (b := 4)
    t552 t556)) (join (p := cell) (o := 560) (a := 8) (b := 8)
    (join (p := cell) (o := 560) (a := 4) (b := 4)
    t560 t564) (join (p := cell) (o := 568) (a := 4) (b := 4)
    t568 t572))))

end DeletionCapacity.Upper.SmallDSharp05
