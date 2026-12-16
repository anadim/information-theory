import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4096 : ∀ j : Fin 8, cell (4096+j.val) :=
  tile wide_sound 4096 8 (by decide +kernel)
private theorem t4104 : ∀ j : Fin 8, cell (4104+j.val) :=
  tile wide_sound 4104 8 (by decide +kernel)
private theorem t4112 : ∀ j : Fin 8, cell (4112+j.val) :=
  tile wide_sound 4112 8 (by decide +kernel)
private theorem t4120 : ∀ j : Fin 8, cell (4120+j.val) :=
  tile wide_sound 4120 8 (by decide +kernel)
private theorem t4128 : ∀ j : Fin 8, cell (4128+j.val) :=
  tile wide_sound 4128 8 (by decide +kernel)
private theorem t4136 : ∀ j : Fin 8, cell (4136+j.val) :=
  tile wide_sound 4136 8 (by decide +kernel)
private theorem t4144 : ∀ j : Fin 8, cell (4144+j.val) :=
  tile wide_sound 4144 8 (by decide +kernel)
private theorem t4152 : ∀ j : Fin 8, cell (4152+j.val) :=
  tile wide_sound 4152 8 (by decide +kernel)
private theorem t4160 : ∀ j : Fin 8, cell (4160+j.val) :=
  tile wide_sound 4160 8 (by decide +kernel)
private theorem t4168 : ∀ j : Fin 8, cell (4168+j.val) :=
  tile wide_sound 4168 8 (by decide +kernel)
private theorem t4176 : ∀ j : Fin 8, cell (4176+j.val) :=
  tile wide_sound 4176 8 (by decide +kernel)
private theorem t4184 : ∀ j : Fin 8, cell (4184+j.val) :=
  tile wide_sound 4184 8 (by decide +kernel)
private theorem t4192 : ∀ j : Fin 8, cell (4192+j.val) :=
  tile wide_sound 4192 8 (by decide +kernel)
private theorem t4200 : ∀ j : Fin 8, cell (4200+j.val) :=
  tile wide_sound 4200 8 (by decide +kernel)
private theorem t4208 : ∀ j : Fin 8, cell (4208+j.val) :=
  tile wide_sound 4208 8 (by decide +kernel)
private theorem t4216 : ∀ j : Fin 8, cell (4216+j.val) :=
  tile wide_sound 4216 8 (by decide +kernel)

theorem rows4096 : ∀ j : Fin 128, cell (4096+j.val) :=
  (join (p := cell) (o := 4096) (a := 64) (b := 64)
    (join (p := cell) (o := 4096) (a := 32) (b := 32)
    (join (p := cell) (o := 4096) (a := 16) (b := 16)
    (join (p := cell) (o := 4096) (a := 8) (b := 8)
    t4096 t4104) (join (p := cell) (o := 4112) (a := 8) (b := 8)
    t4112 t4120)) (join (p := cell) (o := 4128) (a := 16) (b := 16)
    (join (p := cell) (o := 4128) (a := 8) (b := 8)
    t4128 t4136) (join (p := cell) (o := 4144) (a := 8) (b := 8)
    t4144 t4152))) (join (p := cell) (o := 4160) (a := 32) (b := 32)
    (join (p := cell) (o := 4160) (a := 16) (b := 16)
    (join (p := cell) (o := 4160) (a := 8) (b := 8)
    t4160 t4168) (join (p := cell) (o := 4176) (a := 8) (b := 8)
    t4176 t4184)) (join (p := cell) (o := 4192) (a := 16) (b := 16)
    (join (p := cell) (o := 4192) (a := 8) (b := 8)
    t4192 t4200) (join (p := cell) (o := 4208) (a := 8) (b := 8)
    t4208 t4216))))

end DeletionCapacity.Upper.BelowFifth
