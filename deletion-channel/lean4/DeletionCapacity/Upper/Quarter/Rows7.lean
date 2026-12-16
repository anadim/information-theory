import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile224 : ∀ j : Fin 4, cell (224 + j.val) :=
  tile sound 224 4 (by decide +kernel)
private theorem tile228 : ∀ j : Fin 4, cell (228 + j.val) :=
  tile sound 228 4 (by decide +kernel)
private theorem tile232 : ∀ j : Fin 4, cell (232 + j.val) :=
  tile sound 232 4 (by decide +kernel)
private theorem tile236 : ∀ j : Fin 4, cell (236 + j.val) :=
  tile sound 236 4 (by decide +kernel)
private theorem tile240 : ∀ j : Fin 4, cell (240 + j.val) :=
  tile sound 240 4 (by decide +kernel)
private theorem tile244 : ∀ j : Fin 4, cell (244 + j.val) :=
  tile sound 244 4 (by decide +kernel)
private theorem tile248 : ∀ j : Fin 4, cell (248 + j.val) :=
  tile sound 248 4 (by decide +kernel)
private theorem tile252 : ∀ j : Fin 4, cell (252 + j.val) :=
  tile sound 252 4 (by decide +kernel)

theorem block224 : ∀ j : Fin 32, cell (224 + j.val) :=
  (join (p := cell) (o := 224) (a := 16) (b := 16)
    (join (p := cell) (o := 224) (a := 8) (b := 8)
    (join (p := cell) (o := 224) (a := 4) (b := 4)
    tile224 tile228) (join (p := cell) (o := 232) (a := 4) (b := 4)
    tile232 tile236)) (join (p := cell) (o := 240) (a := 8) (b := 8)
    (join (p := cell) (o := 240) (a := 4) (b := 4)
    tile240 tile244) (join (p := cell) (o := 248) (a := 4) (b := 4)
    tile248 tile252)))

end DeletionCapacity.Upper.Quarter
