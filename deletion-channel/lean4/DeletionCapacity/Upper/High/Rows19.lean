import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1216 : ∀ j : Fin 4, cell (1216 + j.val) :=
  tile sound 1216 4 (by decide +kernel)
private theorem tile1220 : ∀ j : Fin 4, cell (1220 + j.val) :=
  tile sound 1220 4 (by decide +kernel)
private theorem tile1224 : ∀ j : Fin 4, cell (1224 + j.val) :=
  tile sound 1224 4 (by decide +kernel)
private theorem tile1228 : ∀ j : Fin 4, cell (1228 + j.val) :=
  tile sound 1228 4 (by decide +kernel)
private theorem tile1232 : ∀ j : Fin 4, cell (1232 + j.val) :=
  tile sound 1232 4 (by decide +kernel)
private theorem tile1236 : ∀ j : Fin 4, cell (1236 + j.val) :=
  tile sound 1236 4 (by decide +kernel)
private theorem tile1240 : ∀ j : Fin 4, cell (1240 + j.val) :=
  tile sound 1240 4 (by decide +kernel)
private theorem tile1244 : ∀ j : Fin 4, cell (1244 + j.val) :=
  tile sound 1244 4 (by decide +kernel)
private theorem tile1248 : ∀ j : Fin 4, cell (1248 + j.val) :=
  tile sound 1248 4 (by decide +kernel)
private theorem tile1252 : ∀ j : Fin 4, cell (1252 + j.val) :=
  tile sound 1252 4 (by decide +kernel)
private theorem tile1256 : ∀ j : Fin 4, cell (1256 + j.val) :=
  tile sound 1256 4 (by decide +kernel)
private theorem tile1260 : ∀ j : Fin 4, cell (1260 + j.val) :=
  tile sound 1260 4 (by decide +kernel)
private theorem tile1264 : ∀ j : Fin 4, cell (1264 + j.val) :=
  tile sound 1264 4 (by decide +kernel)
private theorem tile1268 : ∀ j : Fin 4, cell (1268 + j.val) :=
  tile sound 1268 4 (by decide +kernel)
private theorem tile1272 : ∀ j : Fin 4, cell (1272 + j.val) :=
  tile sound 1272 4 (by decide +kernel)
private theorem tile1276 : ∀ j : Fin 4, cell (1276 + j.val) :=
  tile sound 1276 4 (by decide +kernel)

theorem block1216 : ∀ j : Fin 64, cell (1216 + j.val) :=
  (join (p := cell) (o := 1216) (a := 32) (b := 32)
    (join (p := cell) (o := 1216) (a := 16) (b := 16)
    (join (p := cell) (o := 1216) (a := 8) (b := 8)
    (join (p := cell) (o := 1216) (a := 4) (b := 4)
    tile1216 tile1220) (join (p := cell) (o := 1224) (a := 4) (b := 4)
    tile1224 tile1228)) (join (p := cell) (o := 1232) (a := 8) (b := 8)
    (join (p := cell) (o := 1232) (a := 4) (b := 4)
    tile1232 tile1236) (join (p := cell) (o := 1240) (a := 4) (b := 4)
    tile1240 tile1244))) (join (p := cell) (o := 1248) (a := 16) (b := 16)
    (join (p := cell) (o := 1248) (a := 8) (b := 8)
    (join (p := cell) (o := 1248) (a := 4) (b := 4)
    tile1248 tile1252) (join (p := cell) (o := 1256) (a := 4) (b := 4)
    tile1256 tile1260)) (join (p := cell) (o := 1264) (a := 8) (b := 8)
    (join (p := cell) (o := 1264) (a := 4) (b := 4)
    tile1264 tile1268) (join (p := cell) (o := 1272) (a := 4) (b := 4)
    tile1272 tile1276))))

end DeletionCapacity.Upper.High
