import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t6400 : ∀ j : Fin 8, cell (6400+j.val) :=
  tile wide_sound 6400 8 (by decide +kernel)
private theorem t6408 : ∀ j : Fin 8, cell (6408+j.val) :=
  tile wide_sound 6408 8 (by decide +kernel)
private theorem t6416 : ∀ j : Fin 8, cell (6416+j.val) :=
  tile wide_sound 6416 8 (by decide +kernel)
private theorem t6424 : ∀ j : Fin 8, cell (6424+j.val) :=
  tile wide_sound 6424 8 (by decide +kernel)
private theorem t6432 : ∀ j : Fin 8, cell (6432+j.val) :=
  tile wide_sound 6432 8 (by decide +kernel)
private theorem t6440 : ∀ j : Fin 8, cell (6440+j.val) :=
  tile wide_sound 6440 8 (by decide +kernel)
private theorem t6448 : ∀ j : Fin 8, cell (6448+j.val) :=
  tile wide_sound 6448 8 (by decide +kernel)
private theorem t6456 : ∀ j : Fin 8, cell (6456+j.val) :=
  tile wide_sound 6456 8 (by decide +kernel)
private theorem t6464 : ∀ j : Fin 8, cell (6464+j.val) :=
  tile wide_sound 6464 8 (by decide +kernel)
private theorem t6472 : ∀ j : Fin 8, cell (6472+j.val) :=
  tile wide_sound 6472 8 (by decide +kernel)
private theorem t6480 : ∀ j : Fin 8, cell (6480+j.val) :=
  tile wide_sound 6480 8 (by decide +kernel)
private theorem t6488 : ∀ j : Fin 8, cell (6488+j.val) :=
  tile wide_sound 6488 8 (by decide +kernel)
private theorem t6496 : ∀ j : Fin 4, cell (6496+j.val) :=
  tile wide_sound 6496 4 (by decide +kernel)

theorem rows6400 : ∀ j : Fin 100, cell (6400+j.val) :=
  (join (p := cell) (o := 6400) (a := 48) (b := 52)
    (join (p := cell) (o := 6400) (a := 24) (b := 24)
    (join (p := cell) (o := 6400) (a := 8) (b := 16)
    t6400 (join (p := cell) (o := 6408) (a := 8) (b := 8)
    t6408 t6416)) (join (p := cell) (o := 6424) (a := 8) (b := 16)
    t6424 (join (p := cell) (o := 6432) (a := 8) (b := 8)
    t6432 t6440))) (join (p := cell) (o := 6448) (a := 24) (b := 28)
    (join (p := cell) (o := 6448) (a := 8) (b := 16)
    t6448 (join (p := cell) (o := 6456) (a := 8) (b := 8)
    t6456 t6464)) (join (p := cell) (o := 6472) (a := 16) (b := 12)
    (join (p := cell) (o := 6472) (a := 8) (b := 8)
    t6472 t6480) (join (p := cell) (o := 6488) (a := 8) (b := 4)
    t6488 t6496))))

end DeletionCapacity.Upper.BelowFifth
