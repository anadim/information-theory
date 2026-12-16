import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t6144 : ∀ j : Fin 8, cell (6144+j.val) :=
  tile wide_sound 6144 8 (by decide +kernel)
private theorem t6152 : ∀ j : Fin 8, cell (6152+j.val) :=
  tile wide_sound 6152 8 (by decide +kernel)
private theorem t6160 : ∀ j : Fin 8, cell (6160+j.val) :=
  tile wide_sound 6160 8 (by decide +kernel)
private theorem t6168 : ∀ j : Fin 8, cell (6168+j.val) :=
  tile wide_sound 6168 8 (by decide +kernel)
private theorem t6176 : ∀ j : Fin 8, cell (6176+j.val) :=
  tile wide_sound 6176 8 (by decide +kernel)
private theorem t6184 : ∀ j : Fin 8, cell (6184+j.val) :=
  tile wide_sound 6184 8 (by decide +kernel)
private theorem t6192 : ∀ j : Fin 8, cell (6192+j.val) :=
  tile wide_sound 6192 8 (by decide +kernel)
private theorem t6200 : ∀ j : Fin 8, cell (6200+j.val) :=
  tile wide_sound 6200 8 (by decide +kernel)
private theorem t6208 : ∀ j : Fin 8, cell (6208+j.val) :=
  tile wide_sound 6208 8 (by decide +kernel)
private theorem t6216 : ∀ j : Fin 8, cell (6216+j.val) :=
  tile wide_sound 6216 8 (by decide +kernel)
private theorem t6224 : ∀ j : Fin 8, cell (6224+j.val) :=
  tile wide_sound 6224 8 (by decide +kernel)
private theorem t6232 : ∀ j : Fin 8, cell (6232+j.val) :=
  tile wide_sound 6232 8 (by decide +kernel)
private theorem t6240 : ∀ j : Fin 8, cell (6240+j.val) :=
  tile wide_sound 6240 8 (by decide +kernel)
private theorem t6248 : ∀ j : Fin 8, cell (6248+j.val) :=
  tile wide_sound 6248 8 (by decide +kernel)
private theorem t6256 : ∀ j : Fin 8, cell (6256+j.val) :=
  tile wide_sound 6256 8 (by decide +kernel)
private theorem t6264 : ∀ j : Fin 8, cell (6264+j.val) :=
  tile wide_sound 6264 8 (by decide +kernel)

theorem rows6144 : ∀ j : Fin 128, cell (6144+j.val) :=
  (join (p := cell) (o := 6144) (a := 64) (b := 64)
    (join (p := cell) (o := 6144) (a := 32) (b := 32)
    (join (p := cell) (o := 6144) (a := 16) (b := 16)
    (join (p := cell) (o := 6144) (a := 8) (b := 8)
    t6144 t6152) (join (p := cell) (o := 6160) (a := 8) (b := 8)
    t6160 t6168)) (join (p := cell) (o := 6176) (a := 16) (b := 16)
    (join (p := cell) (o := 6176) (a := 8) (b := 8)
    t6176 t6184) (join (p := cell) (o := 6192) (a := 8) (b := 8)
    t6192 t6200))) (join (p := cell) (o := 6208) (a := 32) (b := 32)
    (join (p := cell) (o := 6208) (a := 16) (b := 16)
    (join (p := cell) (o := 6208) (a := 8) (b := 8)
    t6208 t6216) (join (p := cell) (o := 6224) (a := 8) (b := 8)
    t6224 t6232)) (join (p := cell) (o := 6240) (a := 16) (b := 16)
    (join (p := cell) (o := 6240) (a := 8) (b := 8)
    t6240 t6248) (join (p := cell) (o := 6256) (a := 8) (b := 8)
    t6256 t6264))))

end DeletionCapacity.Upper.BelowFifth
