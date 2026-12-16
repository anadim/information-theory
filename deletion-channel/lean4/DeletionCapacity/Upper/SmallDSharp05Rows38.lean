import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2432 : ∀ j : Fin 4, cell (2432+j.val) :=
  tile sound 2432 4 (by decide +kernel)
private theorem t2436 : ∀ j : Fin 4, cell (2436+j.val) :=
  tile sound 2436 4 (by decide +kernel)
private theorem t2440 : ∀ j : Fin 4, cell (2440+j.val) :=
  tile sound 2440 4 (by decide +kernel)
private theorem t2444 : ∀ j : Fin 4, cell (2444+j.val) :=
  tile sound 2444 4 (by decide +kernel)
private theorem t2448 : ∀ j : Fin 4, cell (2448+j.val) :=
  tile sound 2448 4 (by decide +kernel)
private theorem t2452 : ∀ j : Fin 4, cell (2452+j.val) :=
  tile sound 2452 4 (by decide +kernel)
private theorem t2456 : ∀ j : Fin 4, cell (2456+j.val) :=
  tile sound 2456 4 (by decide +kernel)
private theorem t2460 : ∀ j : Fin 4, cell (2460+j.val) :=
  tile sound 2460 4 (by decide +kernel)
private theorem t2464 : ∀ j : Fin 4, cell (2464+j.val) :=
  tile sound 2464 4 (by decide +kernel)
private theorem t2468 : ∀ j : Fin 4, cell (2468+j.val) :=
  tile sound 2468 4 (by decide +kernel)
private theorem t2472 : ∀ j : Fin 4, cell (2472+j.val) :=
  tile sound 2472 4 (by decide +kernel)
private theorem t2476 : ∀ j : Fin 4, cell (2476+j.val) :=
  tile sound 2476 4 (by decide +kernel)
private theorem t2480 : ∀ j : Fin 4, cell (2480+j.val) :=
  tile sound 2480 4 (by decide +kernel)
private theorem t2484 : ∀ j : Fin 4, cell (2484+j.val) :=
  tile sound 2484 4 (by decide +kernel)
private theorem t2488 : ∀ j : Fin 4, cell (2488+j.val) :=
  tile sound 2488 4 (by decide +kernel)
private theorem t2492 : ∀ j : Fin 4, cell (2492+j.val) :=
  tile sound 2492 4 (by decide +kernel)

theorem rows2432 : ∀ j : Fin 64, cell (2432+j.val) :=
  (join (p := cell) (o := 2432) (a := 32) (b := 32)
    (join (p := cell) (o := 2432) (a := 16) (b := 16)
    (join (p := cell) (o := 2432) (a := 8) (b := 8)
    (join (p := cell) (o := 2432) (a := 4) (b := 4)
    t2432 t2436) (join (p := cell) (o := 2440) (a := 4) (b := 4)
    t2440 t2444)) (join (p := cell) (o := 2448) (a := 8) (b := 8)
    (join (p := cell) (o := 2448) (a := 4) (b := 4)
    t2448 t2452) (join (p := cell) (o := 2456) (a := 4) (b := 4)
    t2456 t2460))) (join (p := cell) (o := 2464) (a := 16) (b := 16)
    (join (p := cell) (o := 2464) (a := 8) (b := 8)
    (join (p := cell) (o := 2464) (a := 4) (b := 4)
    t2464 t2468) (join (p := cell) (o := 2472) (a := 4) (b := 4)
    t2472 t2476)) (join (p := cell) (o := 2480) (a := 8) (b := 8)
    (join (p := cell) (o := 2480) (a := 4) (b := 4)
    t2480 t2484) (join (p := cell) (o := 2488) (a := 4) (b := 4)
    t2488 t2492))))

end DeletionCapacity.Upper.SmallDSharp05
