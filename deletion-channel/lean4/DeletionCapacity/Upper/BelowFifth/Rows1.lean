import DeletionCapacity.Upper.BelowFifth.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t128 : ∀ j : Fin 8, cell (128+j.val) :=
  tile quick_sound 128 8 (by decide +kernel)
private theorem t136 : ∀ j : Fin 8, cell (136+j.val) :=
  tile quick_sound 136 8 (by decide +kernel)
private theorem t144 : ∀ j : Fin 8, cell (144+j.val) :=
  tile quick_sound 144 8 (by decide +kernel)
private theorem t152 : ∀ j : Fin 8, cell (152+j.val) :=
  tile quick_sound 152 8 (by decide +kernel)
private theorem t160 : ∀ j : Fin 8, cell (160+j.val) :=
  tile quick_sound 160 8 (by decide +kernel)
private theorem t168 : ∀ j : Fin 8, cell (168+j.val) :=
  tile quick_sound 168 8 (by decide +kernel)
private theorem t176 : ∀ j : Fin 8, cell (176+j.val) :=
  tile quick_sound 176 8 (by decide +kernel)
private theorem t184 : ∀ j : Fin 8, cell (184+j.val) :=
  tile quick_sound 184 8 (by decide +kernel)
private theorem t192 : ∀ j : Fin 8, cell (192+j.val) :=
  tile quick_sound 192 8 (by decide +kernel)
private theorem t200 : ∀ j : Fin 8, cell (200+j.val) :=
  tile quick_sound 200 8 (by decide +kernel)
private theorem t208 : ∀ j : Fin 8, cell (208+j.val) :=
  tile quick_sound 208 8 (by decide +kernel)
private theorem t216 : ∀ j : Fin 8, cell (216+j.val) :=
  tile quick_sound 216 8 (by decide +kernel)
private theorem t224 : ∀ j : Fin 8, cell (224+j.val) :=
  tile quick_sound 224 8 (by decide +kernel)
private theorem t232 : ∀ j : Fin 8, cell (232+j.val) :=
  tile quick_sound 232 8 (by decide +kernel)
private theorem t240 : ∀ j : Fin 8, cell (240+j.val) :=
  tile quick_sound 240 8 (by decide +kernel)
private theorem t248 : ∀ j : Fin 8, cell (248+j.val) :=
  tile quick_sound 248 8 (by decide +kernel)

theorem rows128 : ∀ j : Fin 128, cell (128+j.val) :=
  (join (p := cell) (o := 128) (a := 64) (b := 64)
    (join (p := cell) (o := 128) (a := 32) (b := 32)
    (join (p := cell) (o := 128) (a := 16) (b := 16)
    (join (p := cell) (o := 128) (a := 8) (b := 8)
    t128 t136) (join (p := cell) (o := 144) (a := 8) (b := 8)
    t144 t152)) (join (p := cell) (o := 160) (a := 16) (b := 16)
    (join (p := cell) (o := 160) (a := 8) (b := 8)
    t160 t168) (join (p := cell) (o := 176) (a := 8) (b := 8)
    t176 t184))) (join (p := cell) (o := 192) (a := 32) (b := 32)
    (join (p := cell) (o := 192) (a := 16) (b := 16)
    (join (p := cell) (o := 192) (a := 8) (b := 8)
    t192 t200) (join (p := cell) (o := 208) (a := 8) (b := 8)
    t208 t216)) (join (p := cell) (o := 224) (a := 16) (b := 16)
    (join (p := cell) (o := 224) (a := 8) (b := 8)
    t224 t232) (join (p := cell) (o := 240) (a := 8) (b := 8)
    t240 t248))))

end DeletionCapacity.Upper.BelowFifth
