import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile256 : ∀ j : Fin 4, cell (256 + j.val) :=
  tile sound 256 4 (by decide +kernel)
private theorem tile260 : ∀ j : Fin 4, cell (260 + j.val) :=
  tile sound 260 4 (by decide +kernel)
private theorem tile264 : ∀ j : Fin 4, cell (264 + j.val) :=
  tile sound 264 4 (by decide +kernel)
private theorem tile268 : ∀ j : Fin 4, cell (268 + j.val) :=
  tile sound 268 4 (by decide +kernel)
private theorem tile272 : ∀ j : Fin 4, cell (272 + j.val) :=
  tile sound 272 4 (by decide +kernel)
private theorem tile276 : ∀ j : Fin 4, cell (276 + j.val) :=
  tile sound 276 4 (by decide +kernel)
private theorem tile280 : ∀ j : Fin 4, cell (280 + j.val) :=
  tile sound 280 4 (by decide +kernel)
private theorem tile284 : ∀ j : Fin 4, cell (284 + j.val) :=
  tile sound 284 4 (by decide +kernel)
private theorem tile288 : ∀ j : Fin 4, cell (288 + j.val) :=
  tile sound 288 4 (by decide +kernel)
private theorem tile292 : ∀ j : Fin 4, cell (292 + j.val) :=
  tile sound 292 4 (by decide +kernel)
private theorem tile296 : ∀ j : Fin 4, cell (296 + j.val) :=
  tile sound 296 4 (by decide +kernel)
private theorem tile300 : ∀ j : Fin 4, cell (300 + j.val) :=
  tile sound 300 4 (by decide +kernel)
private theorem tile304 : ∀ j : Fin 4, cell (304 + j.val) :=
  tile sound 304 4 (by decide +kernel)
private theorem tile308 : ∀ j : Fin 4, cell (308 + j.val) :=
  tile sound 308 4 (by decide +kernel)
private theorem tile312 : ∀ j : Fin 4, cell (312 + j.val) :=
  tile sound 312 4 (by decide +kernel)
private theorem tile316 : ∀ j : Fin 4, cell (316 + j.val) :=
  tile sound 316 4 (by decide +kernel)

theorem block256 : ∀ j : Fin 64, cell (256 + j.val) :=
  (join (p := cell) (o := 256) (a := 32) (b := 32)
    (join (p := cell) (o := 256) (a := 16) (b := 16)
    (join (p := cell) (o := 256) (a := 8) (b := 8)
    (join (p := cell) (o := 256) (a := 4) (b := 4)
    tile256 tile260) (join (p := cell) (o := 264) (a := 4) (b := 4)
    tile264 tile268)) (join (p := cell) (o := 272) (a := 8) (b := 8)
    (join (p := cell) (o := 272) (a := 4) (b := 4)
    tile272 tile276) (join (p := cell) (o := 280) (a := 4) (b := 4)
    tile280 tile284))) (join (p := cell) (o := 288) (a := 16) (b := 16)
    (join (p := cell) (o := 288) (a := 8) (b := 8)
    (join (p := cell) (o := 288) (a := 4) (b := 4)
    tile288 tile292) (join (p := cell) (o := 296) (a := 4) (b := 4)
    tile296 tile300)) (join (p := cell) (o := 304) (a := 8) (b := 8)
    (join (p := cell) (o := 304) (a := 4) (b := 4)
    tile304 tile308) (join (p := cell) (o := 312) (a := 4) (b := 4)
    tile312 tile316))))

end DeletionCapacity.Upper.High
