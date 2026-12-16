import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2496 : ∀ j : Fin 4, cell (2496+j.val) :=
  tile sound 2496 4 (by decide +kernel)
private theorem t2500 : ∀ j : Fin 4, cell (2500+j.val) :=
  tile sound 2500 4 (by decide +kernel)
private theorem t2504 : ∀ j : Fin 4, cell (2504+j.val) :=
  tile sound 2504 4 (by decide +kernel)
private theorem t2508 : ∀ j : Fin 4, cell (2508+j.val) :=
  tile sound 2508 4 (by decide +kernel)
private theorem t2512 : ∀ j : Fin 4, cell (2512+j.val) :=
  tile sound 2512 4 (by decide +kernel)
private theorem t2516 : ∀ j : Fin 4, cell (2516+j.val) :=
  tile sound 2516 4 (by decide +kernel)
private theorem t2520 : ∀ j : Fin 4, cell (2520+j.val) :=
  tile sound 2520 4 (by decide +kernel)
private theorem t2524 : ∀ j : Fin 4, cell (2524+j.val) :=
  tile sound 2524 4 (by decide +kernel)
private theorem t2528 : ∀ j : Fin 4, cell (2528+j.val) :=
  tile sound 2528 4 (by decide +kernel)
private theorem t2532 : ∀ j : Fin 4, cell (2532+j.val) :=
  tile sound 2532 4 (by decide +kernel)
private theorem t2536 : ∀ j : Fin 4, cell (2536+j.val) :=
  tile sound 2536 4 (by decide +kernel)
private theorem t2540 : ∀ j : Fin 4, cell (2540+j.val) :=
  tile sound 2540 4 (by decide +kernel)
private theorem t2544 : ∀ j : Fin 4, cell (2544+j.val) :=
  tile sound 2544 4 (by decide +kernel)
private theorem t2548 : ∀ j : Fin 4, cell (2548+j.val) :=
  tile sound 2548 4 (by decide +kernel)
private theorem t2552 : ∀ j : Fin 4, cell (2552+j.val) :=
  tile sound 2552 4 (by decide +kernel)
private theorem t2556 : ∀ j : Fin 4, cell (2556+j.val) :=
  tile sound 2556 4 (by decide +kernel)

theorem rows2496 : ∀ j : Fin 64, cell (2496+j.val) :=
  (join (p := cell) (o := 2496) (a := 32) (b := 32)
    (join (p := cell) (o := 2496) (a := 16) (b := 16)
    (join (p := cell) (o := 2496) (a := 8) (b := 8)
    (join (p := cell) (o := 2496) (a := 4) (b := 4)
    t2496 t2500) (join (p := cell) (o := 2504) (a := 4) (b := 4)
    t2504 t2508)) (join (p := cell) (o := 2512) (a := 8) (b := 8)
    (join (p := cell) (o := 2512) (a := 4) (b := 4)
    t2512 t2516) (join (p := cell) (o := 2520) (a := 4) (b := 4)
    t2520 t2524))) (join (p := cell) (o := 2528) (a := 16) (b := 16)
    (join (p := cell) (o := 2528) (a := 8) (b := 8)
    (join (p := cell) (o := 2528) (a := 4) (b := 4)
    t2528 t2532) (join (p := cell) (o := 2536) (a := 4) (b := 4)
    t2536 t2540)) (join (p := cell) (o := 2544) (a := 8) (b := 8)
    (join (p := cell) (o := 2544) (a := 4) (b := 4)
    t2544 t2548) (join (p := cell) (o := 2552) (a := 4) (b := 4)
    t2552 t2556))))

end DeletionCapacity.Upper.SmallDSharp05
