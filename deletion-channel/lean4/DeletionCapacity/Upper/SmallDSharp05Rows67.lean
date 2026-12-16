import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t4288 : ∀ j : Fin 4, cell (4288+j.val) :=
  tile sound 4288 4 (by decide +kernel)
private theorem t4292 : ∀ j : Fin 4, cell (4292+j.val) :=
  tile sound 4292 4 (by decide +kernel)
private theorem t4296 : ∀ j : Fin 4, cell (4296+j.val) :=
  tile sound 4296 4 (by decide +kernel)
private theorem t4300 : ∀ j : Fin 4, cell (4300+j.val) :=
  tile sound 4300 4 (by decide +kernel)
private theorem t4304 : ∀ j : Fin 4, cell (4304+j.val) :=
  tile sound 4304 4 (by decide +kernel)
private theorem t4308 : ∀ j : Fin 4, cell (4308+j.val) :=
  tile sound 4308 4 (by decide +kernel)
private theorem t4312 : ∀ j : Fin 4, cell (4312+j.val) :=
  tile sound 4312 4 (by decide +kernel)
private theorem t4316 : ∀ j : Fin 4, cell (4316+j.val) :=
  tile sound 4316 4 (by decide +kernel)
private theorem t4320 : ∀ j : Fin 4, cell (4320+j.val) :=
  tile sound 4320 4 (by decide +kernel)
private theorem t4324 : ∀ j : Fin 4, cell (4324+j.val) :=
  tile sound 4324 4 (by decide +kernel)
private theorem t4328 : ∀ j : Fin 4, cell (4328+j.val) :=
  tile sound 4328 4 (by decide +kernel)
private theorem t4332 : ∀ j : Fin 4, cell (4332+j.val) :=
  tile sound 4332 4 (by decide +kernel)
private theorem t4336 : ∀ j : Fin 4, cell (4336+j.val) :=
  tile sound 4336 4 (by decide +kernel)
private theorem t4340 : ∀ j : Fin 4, cell (4340+j.val) :=
  tile sound 4340 4 (by decide +kernel)
private theorem t4344 : ∀ j : Fin 4, cell (4344+j.val) :=
  tile sound 4344 4 (by decide +kernel)
private theorem t4348 : ∀ j : Fin 4, cell (4348+j.val) :=
  tile sound 4348 4 (by decide +kernel)

theorem rows4288 : ∀ j : Fin 64, cell (4288+j.val) :=
  (join (p := cell) (o := 4288) (a := 32) (b := 32)
    (join (p := cell) (o := 4288) (a := 16) (b := 16)
    (join (p := cell) (o := 4288) (a := 8) (b := 8)
    (join (p := cell) (o := 4288) (a := 4) (b := 4)
    t4288 t4292) (join (p := cell) (o := 4296) (a := 4) (b := 4)
    t4296 t4300)) (join (p := cell) (o := 4304) (a := 8) (b := 8)
    (join (p := cell) (o := 4304) (a := 4) (b := 4)
    t4304 t4308) (join (p := cell) (o := 4312) (a := 4) (b := 4)
    t4312 t4316))) (join (p := cell) (o := 4320) (a := 16) (b := 16)
    (join (p := cell) (o := 4320) (a := 8) (b := 8)
    (join (p := cell) (o := 4320) (a := 4) (b := 4)
    t4320 t4324) (join (p := cell) (o := 4328) (a := 4) (b := 4)
    t4328 t4332)) (join (p := cell) (o := 4336) (a := 8) (b := 8)
    (join (p := cell) (o := 4336) (a := 4) (b := 4)
    t4336 t4340) (join (p := cell) (o := 4344) (a := 4) (b := 4)
    t4344 t4348))))

end DeletionCapacity.Upper.SmallDSharp05
