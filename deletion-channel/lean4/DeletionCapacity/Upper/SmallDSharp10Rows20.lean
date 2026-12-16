import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t1280 : ∀ j : Fin 4, cell (1280+j.val) :=
  tile sound 1280 4 (by decide +kernel)
private theorem t1284 : ∀ j : Fin 4, cell (1284+j.val) :=
  tile sound 1284 4 (by decide +kernel)
private theorem t1288 : ∀ j : Fin 4, cell (1288+j.val) :=
  tile sound 1288 4 (by decide +kernel)
private theorem t1292 : ∀ j : Fin 4, cell (1292+j.val) :=
  tile sound 1292 4 (by decide +kernel)
private theorem t1296 : ∀ j : Fin 4, cell (1296+j.val) :=
  tile sound 1296 4 (by decide +kernel)
private theorem t1300 : ∀ j : Fin 4, cell (1300+j.val) :=
  tile sound 1300 4 (by decide +kernel)
private theorem t1304 : ∀ j : Fin 4, cell (1304+j.val) :=
  tile sound 1304 4 (by decide +kernel)
private theorem t1308 : ∀ j : Fin 4, cell (1308+j.val) :=
  tile sound 1308 4 (by decide +kernel)
private theorem t1312 : ∀ j : Fin 4, cell (1312+j.val) :=
  tile sound 1312 4 (by decide +kernel)
private theorem t1316 : ∀ j : Fin 4, cell (1316+j.val) :=
  tile sound 1316 4 (by decide +kernel)
private theorem t1320 : ∀ j : Fin 4, cell (1320+j.val) :=
  tile sound 1320 4 (by decide +kernel)
private theorem t1324 : ∀ j : Fin 4, cell (1324+j.val) :=
  tile sound 1324 4 (by decide +kernel)
private theorem t1328 : ∀ j : Fin 4, cell (1328+j.val) :=
  tile sound 1328 4 (by decide +kernel)
private theorem t1332 : ∀ j : Fin 4, cell (1332+j.val) :=
  tile sound 1332 4 (by decide +kernel)
private theorem t1336 : ∀ j : Fin 4, cell (1336+j.val) :=
  tile sound 1336 4 (by decide +kernel)
private theorem t1340 : ∀ j : Fin 4, cell (1340+j.val) :=
  tile sound 1340 4 (by decide +kernel)

theorem rows1280 : ∀ j : Fin 64, cell (1280+j.val) :=
  (join (p := cell) (o := 1280) (a := 32) (b := 32)
    (join (p := cell) (o := 1280) (a := 16) (b := 16)
    (join (p := cell) (o := 1280) (a := 8) (b := 8)
    (join (p := cell) (o := 1280) (a := 4) (b := 4)
    t1280 t1284) (join (p := cell) (o := 1288) (a := 4) (b := 4)
    t1288 t1292)) (join (p := cell) (o := 1296) (a := 8) (b := 8)
    (join (p := cell) (o := 1296) (a := 4) (b := 4)
    t1296 t1300) (join (p := cell) (o := 1304) (a := 4) (b := 4)
    t1304 t1308))) (join (p := cell) (o := 1312) (a := 16) (b := 16)
    (join (p := cell) (o := 1312) (a := 8) (b := 8)
    (join (p := cell) (o := 1312) (a := 4) (b := 4)
    t1312 t1316) (join (p := cell) (o := 1320) (a := 4) (b := 4)
    t1320 t1324)) (join (p := cell) (o := 1328) (a := 8) (b := 8)
    (join (p := cell) (o := 1328) (a := 4) (b := 4)
    t1328 t1332) (join (p := cell) (o := 1336) (a := 4) (b := 4)
    t1336 t1340))))

end DeletionCapacity.Upper.SmallDSharp10
