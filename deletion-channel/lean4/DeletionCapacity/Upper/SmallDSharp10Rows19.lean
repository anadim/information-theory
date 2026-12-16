import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t1216 : ∀ j : Fin 4, cell (1216+j.val) :=
  tile sound 1216 4 (by decide +kernel)
private theorem t1220 : ∀ j : Fin 4, cell (1220+j.val) :=
  tile sound 1220 4 (by decide +kernel)
private theorem t1224 : ∀ j : Fin 4, cell (1224+j.val) :=
  tile sound 1224 4 (by decide +kernel)
private theorem t1228 : ∀ j : Fin 4, cell (1228+j.val) :=
  tile sound 1228 4 (by decide +kernel)
private theorem t1232 : ∀ j : Fin 4, cell (1232+j.val) :=
  tile sound 1232 4 (by decide +kernel)
private theorem t1236 : ∀ j : Fin 4, cell (1236+j.val) :=
  tile sound 1236 4 (by decide +kernel)
private theorem t1240 : ∀ j : Fin 4, cell (1240+j.val) :=
  tile sound 1240 4 (by decide +kernel)
private theorem t1244 : ∀ j : Fin 4, cell (1244+j.val) :=
  tile sound 1244 4 (by decide +kernel)
private theorem t1248 : ∀ j : Fin 4, cell (1248+j.val) :=
  tile sound 1248 4 (by decide +kernel)
private theorem t1252 : ∀ j : Fin 4, cell (1252+j.val) :=
  tile sound 1252 4 (by decide +kernel)
private theorem t1256 : ∀ j : Fin 4, cell (1256+j.val) :=
  tile sound 1256 4 (by decide +kernel)
private theorem t1260 : ∀ j : Fin 4, cell (1260+j.val) :=
  tile sound 1260 4 (by decide +kernel)
private theorem t1264 : ∀ j : Fin 4, cell (1264+j.val) :=
  tile sound 1264 4 (by decide +kernel)
private theorem t1268 : ∀ j : Fin 4, cell (1268+j.val) :=
  tile sound 1268 4 (by decide +kernel)
private theorem t1272 : ∀ j : Fin 4, cell (1272+j.val) :=
  tile sound 1272 4 (by decide +kernel)
private theorem t1276 : ∀ j : Fin 4, cell (1276+j.val) :=
  tile sound 1276 4 (by decide +kernel)

theorem rows1216 : ∀ j : Fin 64, cell (1216+j.val) :=
  (join (p := cell) (o := 1216) (a := 32) (b := 32)
    (join (p := cell) (o := 1216) (a := 16) (b := 16)
    (join (p := cell) (o := 1216) (a := 8) (b := 8)
    (join (p := cell) (o := 1216) (a := 4) (b := 4)
    t1216 t1220) (join (p := cell) (o := 1224) (a := 4) (b := 4)
    t1224 t1228)) (join (p := cell) (o := 1232) (a := 8) (b := 8)
    (join (p := cell) (o := 1232) (a := 4) (b := 4)
    t1232 t1236) (join (p := cell) (o := 1240) (a := 4) (b := 4)
    t1240 t1244))) (join (p := cell) (o := 1248) (a := 16) (b := 16)
    (join (p := cell) (o := 1248) (a := 8) (b := 8)
    (join (p := cell) (o := 1248) (a := 4) (b := 4)
    t1248 t1252) (join (p := cell) (o := 1256) (a := 4) (b := 4)
    t1256 t1260)) (join (p := cell) (o := 1264) (a := 8) (b := 8)
    (join (p := cell) (o := 1264) (a := 4) (b := 4)
    t1264 t1268) (join (p := cell) (o := 1272) (a := 4) (b := 4)
    t1272 t1276))))

end DeletionCapacity.Upper.SmallDSharp10
