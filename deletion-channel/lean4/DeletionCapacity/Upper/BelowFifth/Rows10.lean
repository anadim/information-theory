import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1280 : ∀ j : Fin 8, cell (1280+j.val) :=
  tile packed_sound 1280 8 (by decide +kernel)
private theorem t1288 : ∀ j : Fin 8, cell (1288+j.val) :=
  tile packed_sound 1288 8 (by decide +kernel)
private theorem t1296 : ∀ j : Fin 8, cell (1296+j.val) :=
  tile packed_sound 1296 8 (by decide +kernel)
private theorem t1304 : ∀ j : Fin 8, cell (1304+j.val) :=
  tile packed_sound 1304 8 (by decide +kernel)
private theorem t1312 : ∀ j : Fin 8, cell (1312+j.val) :=
  tile packed_sound 1312 8 (by decide +kernel)
private theorem t1320 : ∀ j : Fin 8, cell (1320+j.val) :=
  tile packed_sound 1320 8 (by decide +kernel)
private theorem t1328 : ∀ j : Fin 8, cell (1328+j.val) :=
  tile packed_sound 1328 8 (by decide +kernel)
private theorem t1336 : ∀ j : Fin 8, cell (1336+j.val) :=
  tile packed_sound 1336 8 (by decide +kernel)
private theorem t1344 : ∀ j : Fin 8, cell (1344+j.val) :=
  tile packed_sound 1344 8 (by decide +kernel)
private theorem t1352 : ∀ j : Fin 8, cell (1352+j.val) :=
  tile packed_sound 1352 8 (by decide +kernel)
private theorem t1360 : ∀ j : Fin 8, cell (1360+j.val) :=
  tile packed_sound 1360 8 (by decide +kernel)
private theorem t1368 : ∀ j : Fin 8, cell (1368+j.val) :=
  tile packed_sound 1368 8 (by decide +kernel)
private theorem t1376 : ∀ j : Fin 8, cell (1376+j.val) :=
  tile packed_sound 1376 8 (by decide +kernel)
private theorem t1384 : ∀ j : Fin 8, cell (1384+j.val) :=
  tile packed_sound 1384 8 (by decide +kernel)
private theorem t1392 : ∀ j : Fin 8, cell (1392+j.val) :=
  tile packed_sound 1392 8 (by decide +kernel)
private theorem t1400 : ∀ j : Fin 8, cell (1400+j.val) :=
  tile packed_sound 1400 8 (by decide +kernel)

theorem rows1280 : ∀ j : Fin 128, cell (1280+j.val) :=
  (join (p := cell) (o := 1280) (a := 64) (b := 64)
    (join (p := cell) (o := 1280) (a := 32) (b := 32)
    (join (p := cell) (o := 1280) (a := 16) (b := 16)
    (join (p := cell) (o := 1280) (a := 8) (b := 8)
    t1280 t1288) (join (p := cell) (o := 1296) (a := 8) (b := 8)
    t1296 t1304)) (join (p := cell) (o := 1312) (a := 16) (b := 16)
    (join (p := cell) (o := 1312) (a := 8) (b := 8)
    t1312 t1320) (join (p := cell) (o := 1328) (a := 8) (b := 8)
    t1328 t1336))) (join (p := cell) (o := 1344) (a := 32) (b := 32)
    (join (p := cell) (o := 1344) (a := 16) (b := 16)
    (join (p := cell) (o := 1344) (a := 8) (b := 8)
    t1344 t1352) (join (p := cell) (o := 1360) (a := 8) (b := 8)
    t1360 t1368)) (join (p := cell) (o := 1376) (a := 16) (b := 16)
    (join (p := cell) (o := 1376) (a := 8) (b := 8)
    t1376 t1384) (join (p := cell) (o := 1392) (a := 8) (b := 8)
    t1392 t1400))))

end DeletionCapacity.Upper.BelowFifth
