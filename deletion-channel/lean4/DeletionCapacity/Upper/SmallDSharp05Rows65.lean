import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t4160 : ∀ j : Fin 4, cell (4160+j.val) :=
  tile sound 4160 4 (by decide +kernel)
private theorem t4164 : ∀ j : Fin 4, cell (4164+j.val) :=
  tile sound 4164 4 (by decide +kernel)
private theorem t4168 : ∀ j : Fin 4, cell (4168+j.val) :=
  tile sound 4168 4 (by decide +kernel)
private theorem t4172 : ∀ j : Fin 4, cell (4172+j.val) :=
  tile sound 4172 4 (by decide +kernel)
private theorem t4176 : ∀ j : Fin 4, cell (4176+j.val) :=
  tile sound 4176 4 (by decide +kernel)
private theorem t4180 : ∀ j : Fin 4, cell (4180+j.val) :=
  tile sound 4180 4 (by decide +kernel)
private theorem t4184 : ∀ j : Fin 4, cell (4184+j.val) :=
  tile sound 4184 4 (by decide +kernel)
private theorem t4188 : ∀ j : Fin 4, cell (4188+j.val) :=
  tile sound 4188 4 (by decide +kernel)
private theorem t4192 : ∀ j : Fin 4, cell (4192+j.val) :=
  tile sound 4192 4 (by decide +kernel)
private theorem t4196 : ∀ j : Fin 4, cell (4196+j.val) :=
  tile sound 4196 4 (by decide +kernel)
private theorem t4200 : ∀ j : Fin 4, cell (4200+j.val) :=
  tile sound 4200 4 (by decide +kernel)
private theorem t4204 : ∀ j : Fin 4, cell (4204+j.val) :=
  tile sound 4204 4 (by decide +kernel)
private theorem t4208 : ∀ j : Fin 4, cell (4208+j.val) :=
  tile sound 4208 4 (by decide +kernel)
private theorem t4212 : ∀ j : Fin 4, cell (4212+j.val) :=
  tile sound 4212 4 (by decide +kernel)
private theorem t4216 : ∀ j : Fin 4, cell (4216+j.val) :=
  tile sound 4216 4 (by decide +kernel)
private theorem t4220 : ∀ j : Fin 4, cell (4220+j.val) :=
  tile sound 4220 4 (by decide +kernel)

theorem rows4160 : ∀ j : Fin 64, cell (4160+j.val) :=
  (join (p := cell) (o := 4160) (a := 32) (b := 32)
    (join (p := cell) (o := 4160) (a := 16) (b := 16)
    (join (p := cell) (o := 4160) (a := 8) (b := 8)
    (join (p := cell) (o := 4160) (a := 4) (b := 4)
    t4160 t4164) (join (p := cell) (o := 4168) (a := 4) (b := 4)
    t4168 t4172)) (join (p := cell) (o := 4176) (a := 8) (b := 8)
    (join (p := cell) (o := 4176) (a := 4) (b := 4)
    t4176 t4180) (join (p := cell) (o := 4184) (a := 4) (b := 4)
    t4184 t4188))) (join (p := cell) (o := 4192) (a := 16) (b := 16)
    (join (p := cell) (o := 4192) (a := 8) (b := 8)
    (join (p := cell) (o := 4192) (a := 4) (b := 4)
    t4192 t4196) (join (p := cell) (o := 4200) (a := 4) (b := 4)
    t4200 t4204)) (join (p := cell) (o := 4208) (a := 8) (b := 8)
    (join (p := cell) (o := 4208) (a := 4) (b := 4)
    t4208 t4212) (join (p := cell) (o := 4216) (a := 4) (b := 4)
    t4216 t4220))))

end DeletionCapacity.Upper.SmallDSharp05
