import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t4352 : ∀ j : Fin 4, cell (4352+j.val) :=
  tile sound 4352 4 (by decide +kernel)
private theorem t4356 : ∀ j : Fin 4, cell (4356+j.val) :=
  tile sound 4356 4 (by decide +kernel)
private theorem t4360 : ∀ j : Fin 4, cell (4360+j.val) :=
  tile sound 4360 4 (by decide +kernel)
private theorem t4364 : ∀ j : Fin 4, cell (4364+j.val) :=
  tile sound 4364 4 (by decide +kernel)
private theorem t4368 : ∀ j : Fin 4, cell (4368+j.val) :=
  tile sound 4368 4 (by decide +kernel)
private theorem t4372 : ∀ j : Fin 4, cell (4372+j.val) :=
  tile sound 4372 4 (by decide +kernel)
private theorem t4376 : ∀ j : Fin 4, cell (4376+j.val) :=
  tile sound 4376 4 (by decide +kernel)
private theorem t4380 : ∀ j : Fin 4, cell (4380+j.val) :=
  tile sound 4380 4 (by decide +kernel)
private theorem t4384 : ∀ j : Fin 4, cell (4384+j.val) :=
  tile sound 4384 4 (by decide +kernel)
private theorem t4388 : ∀ j : Fin 4, cell (4388+j.val) :=
  tile sound 4388 4 (by decide +kernel)
private theorem t4392 : ∀ j : Fin 4, cell (4392+j.val) :=
  tile sound 4392 4 (by decide +kernel)
private theorem t4396 : ∀ j : Fin 4, cell (4396+j.val) :=
  tile sound 4396 4 (by decide +kernel)
private theorem t4400 : ∀ j : Fin 4, cell (4400+j.val) :=
  tile sound 4400 4 (by decide +kernel)
private theorem t4404 : ∀ j : Fin 4, cell (4404+j.val) :=
  tile sound 4404 4 (by decide +kernel)
private theorem t4408 : ∀ j : Fin 4, cell (4408+j.val) :=
  tile sound 4408 4 (by decide +kernel)
private theorem t4412 : ∀ j : Fin 4, cell (4412+j.val) :=
  tile sound 4412 4 (by decide +kernel)

theorem rows4352 : ∀ j : Fin 64, cell (4352+j.val) :=
  (join (p := cell) (o := 4352) (a := 32) (b := 32)
    (join (p := cell) (o := 4352) (a := 16) (b := 16)
    (join (p := cell) (o := 4352) (a := 8) (b := 8)
    (join (p := cell) (o := 4352) (a := 4) (b := 4)
    t4352 t4356) (join (p := cell) (o := 4360) (a := 4) (b := 4)
    t4360 t4364)) (join (p := cell) (o := 4368) (a := 8) (b := 8)
    (join (p := cell) (o := 4368) (a := 4) (b := 4)
    t4368 t4372) (join (p := cell) (o := 4376) (a := 4) (b := 4)
    t4376 t4380))) (join (p := cell) (o := 4384) (a := 16) (b := 16)
    (join (p := cell) (o := 4384) (a := 8) (b := 8)
    (join (p := cell) (o := 4384) (a := 4) (b := 4)
    t4384 t4388) (join (p := cell) (o := 4392) (a := 4) (b := 4)
    t4392 t4396)) (join (p := cell) (o := 4400) (a := 8) (b := 8)
    (join (p := cell) (o := 4400) (a := 4) (b := 4)
    t4400 t4404) (join (p := cell) (o := 4408) (a := 4) (b := 4)
    t4408 t4412))))

end DeletionCapacity.Upper.SmallDSharp05
