import DeletionCapacity.Upper.Quarter.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

private theorem tile160 : ∀ j : Fin 4, cell (160 + j.val) :=
  tile sound 160 4 (by decide +kernel)
private theorem tile164 : ∀ j : Fin 4, cell (164 + j.val) :=
  tile sound 164 4 (by decide +kernel)
private theorem tile168 : ∀ j : Fin 4, cell (168 + j.val) :=
  tile sound 168 4 (by decide +kernel)
private theorem tile172 : ∀ j : Fin 4, cell (172 + j.val) :=
  tile sound 172 4 (by decide +kernel)
private theorem tile176 : ∀ j : Fin 4, cell (176 + j.val) :=
  tile sound 176 4 (by decide +kernel)
private theorem tile180 : ∀ j : Fin 4, cell (180 + j.val) :=
  tile sound 180 4 (by decide +kernel)
private theorem tile184 : ∀ j : Fin 4, cell (184 + j.val) :=
  tile sound 184 4 (by decide +kernel)
private theorem tile188 : ∀ j : Fin 4, cell (188 + j.val) :=
  tile sound 188 4 (by decide +kernel)

theorem block160 : ∀ j : Fin 32, cell (160 + j.val) :=
  (join (p := cell) (o := 160) (a := 16) (b := 16)
    (join (p := cell) (o := 160) (a := 8) (b := 8)
    (join (p := cell) (o := 160) (a := 4) (b := 4)
    tile160 tile164) (join (p := cell) (o := 168) (a := 4) (b := 4)
    tile168 tile172)) (join (p := cell) (o := 176) (a := 8) (b := 8)
    (join (p := cell) (o := 176) (a := 4) (b := 4)
    tile176 tile180) (join (p := cell) (o := 184) (a := 4) (b := 4)
    tile184 tile188)))

end DeletionCapacity.Upper.Quarter
