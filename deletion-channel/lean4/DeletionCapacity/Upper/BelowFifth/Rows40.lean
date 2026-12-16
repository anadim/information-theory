import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5120 : ∀ j : Fin 8, cell (5120+j.val) :=
  tile wide_sound 5120 8 (by decide +kernel)
private theorem t5128 : ∀ j : Fin 8, cell (5128+j.val) :=
  tile wide_sound 5128 8 (by decide +kernel)
private theorem t5136 : ∀ j : Fin 8, cell (5136+j.val) :=
  tile wide_sound 5136 8 (by decide +kernel)
private theorem t5144 : ∀ j : Fin 8, cell (5144+j.val) :=
  tile wide_sound 5144 8 (by decide +kernel)
private theorem t5152 : ∀ j : Fin 8, cell (5152+j.val) :=
  tile wide_sound 5152 8 (by decide +kernel)
private theorem t5160 : ∀ j : Fin 8, cell (5160+j.val) :=
  tile wide_sound 5160 8 (by decide +kernel)
private theorem t5168 : ∀ j : Fin 8, cell (5168+j.val) :=
  tile wide_sound 5168 8 (by decide +kernel)
private theorem t5176 : ∀ j : Fin 8, cell (5176+j.val) :=
  tile wide_sound 5176 8 (by decide +kernel)
private theorem t5184 : ∀ j : Fin 8, cell (5184+j.val) :=
  tile wide_sound 5184 8 (by decide +kernel)
private theorem t5192 : ∀ j : Fin 8, cell (5192+j.val) :=
  tile wide_sound 5192 8 (by decide +kernel)
private theorem t5200 : ∀ j : Fin 8, cell (5200+j.val) :=
  tile wide_sound 5200 8 (by decide +kernel)
private theorem t5208 : ∀ j : Fin 8, cell (5208+j.val) :=
  tile wide_sound 5208 8 (by decide +kernel)
private theorem t5216 : ∀ j : Fin 8, cell (5216+j.val) :=
  tile wide_sound 5216 8 (by decide +kernel)
private theorem t5224 : ∀ j : Fin 8, cell (5224+j.val) :=
  tile wide_sound 5224 8 (by decide +kernel)
private theorem t5232 : ∀ j : Fin 8, cell (5232+j.val) :=
  tile wide_sound 5232 8 (by decide +kernel)
private theorem t5240 : ∀ j : Fin 8, cell (5240+j.val) :=
  tile wide_sound 5240 8 (by decide +kernel)

theorem rows5120 : ∀ j : Fin 128, cell (5120+j.val) :=
  (join (p := cell) (o := 5120) (a := 64) (b := 64)
    (join (p := cell) (o := 5120) (a := 32) (b := 32)
    (join (p := cell) (o := 5120) (a := 16) (b := 16)
    (join (p := cell) (o := 5120) (a := 8) (b := 8)
    t5120 t5128) (join (p := cell) (o := 5136) (a := 8) (b := 8)
    t5136 t5144)) (join (p := cell) (o := 5152) (a := 16) (b := 16)
    (join (p := cell) (o := 5152) (a := 8) (b := 8)
    t5152 t5160) (join (p := cell) (o := 5168) (a := 8) (b := 8)
    t5168 t5176))) (join (p := cell) (o := 5184) (a := 32) (b := 32)
    (join (p := cell) (o := 5184) (a := 16) (b := 16)
    (join (p := cell) (o := 5184) (a := 8) (b := 8)
    t5184 t5192) (join (p := cell) (o := 5200) (a := 8) (b := 8)
    t5200 t5208)) (join (p := cell) (o := 5216) (a := 16) (b := 16)
    (join (p := cell) (o := 5216) (a := 8) (b := 8)
    t5216 t5224) (join (p := cell) (o := 5232) (a := 8) (b := 8)
    t5232 t5240))))

end DeletionCapacity.Upper.BelowFifth
