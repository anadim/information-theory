import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t4416 : ∀ j : Fin 4, cell (4416+j.val) :=
  tile sound 4416 4 (by decide +kernel)
private theorem t4420 : ∀ j : Fin 4, cell (4420+j.val) :=
  tile sound 4420 4 (by decide +kernel)
private theorem t4424 : ∀ j : Fin 4, cell (4424+j.val) :=
  tile sound 4424 4 (by decide +kernel)
private theorem t4428 : ∀ j : Fin 4, cell (4428+j.val) :=
  tile sound 4428 4 (by decide +kernel)
private theorem t4432 : ∀ j : Fin 4, cell (4432+j.val) :=
  tile sound 4432 4 (by decide +kernel)
private theorem t4436 : ∀ j : Fin 4, cell (4436+j.val) :=
  tile sound 4436 4 (by decide +kernel)
private theorem t4440 : ∀ j : Fin 4, cell (4440+j.val) :=
  tile sound 4440 4 (by decide +kernel)
private theorem t4444 : ∀ j : Fin 4, cell (4444+j.val) :=
  tile sound 4444 4 (by decide +kernel)
private theorem t4448 : ∀ j : Fin 4, cell (4448+j.val) :=
  tile sound 4448 4 (by decide +kernel)
private theorem t4452 : ∀ j : Fin 1, cell (4452+j.val) :=
  tile sound 4452 1 (by decide +kernel)

theorem rows4416 : ∀ j : Fin 37, cell (4416+j.val) :=
  (join (p := cell) (o := 4416) (a := 20) (b := 17)
    (join (p := cell) (o := 4416) (a := 8) (b := 12)
    (join (p := cell) (o := 4416) (a := 4) (b := 4)
    t4416 t4420) (join (p := cell) (o := 4424) (a := 4) (b := 8)
    t4424 (join (p := cell) (o := 4428) (a := 4) (b := 4)
    t4428 t4432))) (join (p := cell) (o := 4436) (a := 8) (b := 9)
    (join (p := cell) (o := 4436) (a := 4) (b := 4)
    t4436 t4440) (join (p := cell) (o := 4444) (a := 4) (b := 5)
    t4444 (join (p := cell) (o := 4448) (a := 4) (b := 1)
    t4448 t4452))))

end DeletionCapacity.Upper.SmallDSharp10
