import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1152 : ∀ j : Fin 8, cell (1152+j.val) :=
  tile packed_sound 1152 8 (by decide +kernel)
private theorem t1160 : ∀ j : Fin 8, cell (1160+j.val) :=
  tile packed_sound 1160 8 (by decide +kernel)
private theorem t1168 : ∀ j : Fin 8, cell (1168+j.val) :=
  tile packed_sound 1168 8 (by decide +kernel)
private theorem t1176 : ∀ j : Fin 8, cell (1176+j.val) :=
  tile packed_sound 1176 8 (by decide +kernel)
private theorem t1184 : ∀ j : Fin 8, cell (1184+j.val) :=
  tile packed_sound 1184 8 (by decide +kernel)
private theorem t1192 : ∀ j : Fin 8, cell (1192+j.val) :=
  tile packed_sound 1192 8 (by decide +kernel)
private theorem t1200 : ∀ j : Fin 8, cell (1200+j.val) :=
  tile packed_sound 1200 8 (by decide +kernel)
private theorem t1208 : ∀ j : Fin 8, cell (1208+j.val) :=
  tile packed_sound 1208 8 (by decide +kernel)
private theorem t1216 : ∀ j : Fin 8, cell (1216+j.val) :=
  tile packed_sound 1216 8 (by decide +kernel)
private theorem t1224 : ∀ j : Fin 8, cell (1224+j.val) :=
  tile packed_sound 1224 8 (by decide +kernel)
private theorem t1232 : ∀ j : Fin 8, cell (1232+j.val) :=
  tile packed_sound 1232 8 (by decide +kernel)
private theorem t1240 : ∀ j : Fin 8, cell (1240+j.val) :=
  tile packed_sound 1240 8 (by decide +kernel)
private theorem t1248 : ∀ j : Fin 8, cell (1248+j.val) :=
  tile packed_sound 1248 8 (by decide +kernel)
private theorem t1256 : ∀ j : Fin 8, cell (1256+j.val) :=
  tile packed_sound 1256 8 (by decide +kernel)
private theorem t1264 : ∀ j : Fin 8, cell (1264+j.val) :=
  tile packed_sound 1264 8 (by decide +kernel)
private theorem t1272 : ∀ j : Fin 8, cell (1272+j.val) :=
  tile packed_sound 1272 8 (by decide +kernel)

theorem rows1152 : ∀ j : Fin 128, cell (1152+j.val) :=
  (join (p := cell) (o := 1152) (a := 64) (b := 64)
    (join (p := cell) (o := 1152) (a := 32) (b := 32)
    (join (p := cell) (o := 1152) (a := 16) (b := 16)
    (join (p := cell) (o := 1152) (a := 8) (b := 8)
    t1152 t1160) (join (p := cell) (o := 1168) (a := 8) (b := 8)
    t1168 t1176)) (join (p := cell) (o := 1184) (a := 16) (b := 16)
    (join (p := cell) (o := 1184) (a := 8) (b := 8)
    t1184 t1192) (join (p := cell) (o := 1200) (a := 8) (b := 8)
    t1200 t1208))) (join (p := cell) (o := 1216) (a := 32) (b := 32)
    (join (p := cell) (o := 1216) (a := 16) (b := 16)
    (join (p := cell) (o := 1216) (a := 8) (b := 8)
    t1216 t1224) (join (p := cell) (o := 1232) (a := 8) (b := 8)
    t1232 t1240)) (join (p := cell) (o := 1248) (a := 16) (b := 16)
    (join (p := cell) (o := 1248) (a := 8) (b := 8)
    t1248 t1256) (join (p := cell) (o := 1264) (a := 8) (b := 8)
    t1264 t1272))))

end DeletionCapacity.Upper.BelowFifth
