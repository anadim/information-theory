import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1408 : ∀ j : Fin 8, cell (1408+j.val) :=
  tile packed_sound 1408 8 (by decide +kernel)
private theorem t1416 : ∀ j : Fin 8, cell (1416+j.val) :=
  tile packed_sound 1416 8 (by decide +kernel)
private theorem t1424 : ∀ j : Fin 8, cell (1424+j.val) :=
  tile packed_sound 1424 8 (by decide +kernel)
private theorem t1432 : ∀ j : Fin 8, cell (1432+j.val) :=
  tile packed_sound 1432 8 (by decide +kernel)
private theorem t1440 : ∀ j : Fin 8, cell (1440+j.val) :=
  tile packed_sound 1440 8 (by decide +kernel)
private theorem t1448 : ∀ j : Fin 8, cell (1448+j.val) :=
  tile packed_sound 1448 8 (by decide +kernel)
private theorem t1456 : ∀ j : Fin 8, cell (1456+j.val) :=
  tile packed_sound 1456 8 (by decide +kernel)
private theorem t1464 : ∀ j : Fin 8, cell (1464+j.val) :=
  tile packed_sound 1464 8 (by decide +kernel)
private theorem t1472 : ∀ j : Fin 8, cell (1472+j.val) :=
  tile packed_sound 1472 8 (by decide +kernel)
private theorem t1480 : ∀ j : Fin 8, cell (1480+j.val) :=
  tile packed_sound 1480 8 (by decide +kernel)
private theorem t1488 : ∀ j : Fin 8, cell (1488+j.val) :=
  tile packed_sound 1488 8 (by decide +kernel)
private theorem t1496 : ∀ j : Fin 8, cell (1496+j.val) :=
  tile packed_sound 1496 8 (by decide +kernel)
private theorem t1504 : ∀ j : Fin 8, cell (1504+j.val) :=
  tile packed_sound 1504 8 (by decide +kernel)
private theorem t1512 : ∀ j : Fin 8, cell (1512+j.val) :=
  tile packed_sound 1512 8 (by decide +kernel)
private theorem t1520 : ∀ j : Fin 8, cell (1520+j.val) :=
  tile packed_sound 1520 8 (by decide +kernel)
private theorem t1528 : ∀ j : Fin 8, cell (1528+j.val) :=
  tile packed_sound 1528 8 (by decide +kernel)

theorem rows1408 : ∀ j : Fin 128, cell (1408+j.val) :=
  (join (p := cell) (o := 1408) (a := 64) (b := 64)
    (join (p := cell) (o := 1408) (a := 32) (b := 32)
    (join (p := cell) (o := 1408) (a := 16) (b := 16)
    (join (p := cell) (o := 1408) (a := 8) (b := 8)
    t1408 t1416) (join (p := cell) (o := 1424) (a := 8) (b := 8)
    t1424 t1432)) (join (p := cell) (o := 1440) (a := 16) (b := 16)
    (join (p := cell) (o := 1440) (a := 8) (b := 8)
    t1440 t1448) (join (p := cell) (o := 1456) (a := 8) (b := 8)
    t1456 t1464))) (join (p := cell) (o := 1472) (a := 32) (b := 32)
    (join (p := cell) (o := 1472) (a := 16) (b := 16)
    (join (p := cell) (o := 1472) (a := 8) (b := 8)
    t1472 t1480) (join (p := cell) (o := 1488) (a := 8) (b := 8)
    t1488 t1496)) (join (p := cell) (o := 1504) (a := 16) (b := 16)
    (join (p := cell) (o := 1504) (a := 8) (b := 8)
    t1504 t1512) (join (p := cell) (o := 1520) (a := 8) (b := 8)
    t1520 t1528))))

end DeletionCapacity.Upper.BelowFifth
