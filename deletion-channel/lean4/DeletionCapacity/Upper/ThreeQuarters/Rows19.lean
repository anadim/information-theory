import DeletionCapacity.Upper.ThreeQuarters.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2432 : ∀ j : Fin 8, cell (2432+j.val) :=
  tile quick_sound 2432 8 (by decide +kernel)
private theorem t2440 : ∀ j : Fin 8, cell (2440+j.val) :=
  tile quick_sound 2440 8 (by decide +kernel)
private theorem t2448 : ∀ j : Fin 8, cell (2448+j.val) :=
  tile quick_sound 2448 8 (by decide +kernel)
private theorem t2456 : ∀ j : Fin 8, cell (2456+j.val) :=
  tile quick_sound 2456 8 (by decide +kernel)
private theorem t2464 : ∀ j : Fin 8, cell (2464+j.val) :=
  tile quick_sound 2464 8 (by decide +kernel)
private theorem t2472 : ∀ j : Fin 8, cell (2472+j.val) :=
  tile quick_sound 2472 8 (by decide +kernel)
private theorem t2480 : ∀ j : Fin 8, cell (2480+j.val) :=
  tile quick_sound 2480 8 (by decide +kernel)
private theorem t2488 : ∀ j : Fin 8, cell (2488+j.val) :=
  tile quick_sound 2488 8 (by decide +kernel)
private theorem t2496 : ∀ j : Fin 8, cell (2496+j.val) :=
  tile quick_sound 2496 8 (by decide +kernel)
private theorem t2504 : ∀ j : Fin 8, cell (2504+j.val) :=
  tile quick_sound 2504 8 (by decide +kernel)
private theorem t2512 : ∀ j : Fin 8, cell (2512+j.val) :=
  tile quick_sound 2512 8 (by decide +kernel)
private theorem t2520 : ∀ j : Fin 8, cell (2520+j.val) :=
  tile quick_sound 2520 8 (by decide +kernel)
private theorem t2528 : ∀ j : Fin 8, cell (2528+j.val) :=
  tile quick_sound 2528 8 (by decide +kernel)
private theorem t2536 : ∀ j : Fin 8, cell (2536+j.val) :=
  tile quick_sound 2536 8 (by decide +kernel)
private theorem t2544 : ∀ j : Fin 8, cell (2544+j.val) :=
  tile quick_sound 2544 8 (by decide +kernel)
private theorem t2552 : ∀ j : Fin 8, cell (2552+j.val) :=
  tile quick_sound 2552 8 (by decide +kernel)

theorem rows2432 : ∀ j : Fin 128, cell (2432+j.val) :=
  (join (p := cell) (o := 2432) (a := 64) (b := 64)
    (join (p := cell) (o := 2432) (a := 32) (b := 32)
    (join (p := cell) (o := 2432) (a := 16) (b := 16)
    (join (p := cell) (o := 2432) (a := 8) (b := 8)
    t2432 t2440) (join (p := cell) (o := 2448) (a := 8) (b := 8)
    t2448 t2456)) (join (p := cell) (o := 2464) (a := 16) (b := 16)
    (join (p := cell) (o := 2464) (a := 8) (b := 8)
    t2464 t2472) (join (p := cell) (o := 2480) (a := 8) (b := 8)
    t2480 t2488))) (join (p := cell) (o := 2496) (a := 32) (b := 32)
    (join (p := cell) (o := 2496) (a := 16) (b := 16)
    (join (p := cell) (o := 2496) (a := 8) (b := 8)
    t2496 t2504) (join (p := cell) (o := 2512) (a := 8) (b := 8)
    t2512 t2520)) (join (p := cell) (o := 2528) (a := 16) (b := 16)
    (join (p := cell) (o := 2528) (a := 8) (b := 8)
    t2528 t2536) (join (p := cell) (o := 2544) (a := 8) (b := 8)
    t2544 t2552))))

end DeletionCapacity.Upper.ThreeQuarters
