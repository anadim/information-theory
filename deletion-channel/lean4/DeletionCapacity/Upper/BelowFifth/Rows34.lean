import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4352 : ∀ j : Fin 8, cell (4352+j.val) :=
  tile wide_sound 4352 8 (by decide +kernel)
private theorem t4360 : ∀ j : Fin 8, cell (4360+j.val) :=
  tile wide_sound 4360 8 (by decide +kernel)
private theorem t4368 : ∀ j : Fin 8, cell (4368+j.val) :=
  tile wide_sound 4368 8 (by decide +kernel)
private theorem t4376 : ∀ j : Fin 8, cell (4376+j.val) :=
  tile wide_sound 4376 8 (by decide +kernel)
private theorem t4384 : ∀ j : Fin 8, cell (4384+j.val) :=
  tile wide_sound 4384 8 (by decide +kernel)
private theorem t4392 : ∀ j : Fin 8, cell (4392+j.val) :=
  tile wide_sound 4392 8 (by decide +kernel)
private theorem t4400 : ∀ j : Fin 8, cell (4400+j.val) :=
  tile wide_sound 4400 8 (by decide +kernel)
private theorem t4408 : ∀ j : Fin 8, cell (4408+j.val) :=
  tile wide_sound 4408 8 (by decide +kernel)
private theorem t4416 : ∀ j : Fin 8, cell (4416+j.val) :=
  tile wide_sound 4416 8 (by decide +kernel)
private theorem t4424 : ∀ j : Fin 8, cell (4424+j.val) :=
  tile wide_sound 4424 8 (by decide +kernel)
private theorem t4432 : ∀ j : Fin 8, cell (4432+j.val) :=
  tile wide_sound 4432 8 (by decide +kernel)
private theorem t4440 : ∀ j : Fin 8, cell (4440+j.val) :=
  tile wide_sound 4440 8 (by decide +kernel)
private theorem t4448 : ∀ j : Fin 8, cell (4448+j.val) :=
  tile wide_sound 4448 8 (by decide +kernel)
private theorem t4456 : ∀ j : Fin 8, cell (4456+j.val) :=
  tile wide_sound 4456 8 (by decide +kernel)
private theorem t4464 : ∀ j : Fin 8, cell (4464+j.val) :=
  tile wide_sound 4464 8 (by decide +kernel)
private theorem t4472 : ∀ j : Fin 8, cell (4472+j.val) :=
  tile wide_sound 4472 8 (by decide +kernel)

theorem rows4352 : ∀ j : Fin 128, cell (4352+j.val) :=
  (join (p := cell) (o := 4352) (a := 64) (b := 64)
    (join (p := cell) (o := 4352) (a := 32) (b := 32)
    (join (p := cell) (o := 4352) (a := 16) (b := 16)
    (join (p := cell) (o := 4352) (a := 8) (b := 8)
    t4352 t4360) (join (p := cell) (o := 4368) (a := 8) (b := 8)
    t4368 t4376)) (join (p := cell) (o := 4384) (a := 16) (b := 16)
    (join (p := cell) (o := 4384) (a := 8) (b := 8)
    t4384 t4392) (join (p := cell) (o := 4400) (a := 8) (b := 8)
    t4400 t4408))) (join (p := cell) (o := 4416) (a := 32) (b := 32)
    (join (p := cell) (o := 4416) (a := 16) (b := 16)
    (join (p := cell) (o := 4416) (a := 8) (b := 8)
    t4416 t4424) (join (p := cell) (o := 4432) (a := 8) (b := 8)
    t4432 t4440)) (join (p := cell) (o := 4448) (a := 16) (b := 16)
    (join (p := cell) (o := 4448) (a := 8) (b := 8)
    t4448 t4456) (join (p := cell) (o := 4464) (a := 8) (b := 8)
    t4464 t4472))))

end DeletionCapacity.Upper.BelowFifth
