import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3200 : ∀ j : Fin 4, cell (3200+j.val) :=
  tile sound 3200 4 (by decide +kernel)
private theorem t3204 : ∀ j : Fin 4, cell (3204+j.val) :=
  tile sound 3204 4 (by decide +kernel)
private theorem t3208 : ∀ j : Fin 4, cell (3208+j.val) :=
  tile sound 3208 4 (by decide +kernel)
private theorem t3212 : ∀ j : Fin 4, cell (3212+j.val) :=
  tile sound 3212 4 (by decide +kernel)
private theorem t3216 : ∀ j : Fin 4, cell (3216+j.val) :=
  tile sound 3216 4 (by decide +kernel)
private theorem t3220 : ∀ j : Fin 4, cell (3220+j.val) :=
  tile sound 3220 4 (by decide +kernel)
private theorem t3224 : ∀ j : Fin 4, cell (3224+j.val) :=
  tile sound 3224 4 (by decide +kernel)
private theorem t3228 : ∀ j : Fin 4, cell (3228+j.val) :=
  tile sound 3228 4 (by decide +kernel)
private theorem t3232 : ∀ j : Fin 4, cell (3232+j.val) :=
  tile sound 3232 4 (by decide +kernel)
private theorem t3236 : ∀ j : Fin 4, cell (3236+j.val) :=
  tile sound 3236 4 (by decide +kernel)
private theorem t3240 : ∀ j : Fin 4, cell (3240+j.val) :=
  tile sound 3240 4 (by decide +kernel)
private theorem t3244 : ∀ j : Fin 4, cell (3244+j.val) :=
  tile sound 3244 4 (by decide +kernel)
private theorem t3248 : ∀ j : Fin 4, cell (3248+j.val) :=
  tile sound 3248 4 (by decide +kernel)
private theorem t3252 : ∀ j : Fin 4, cell (3252+j.val) :=
  tile sound 3252 4 (by decide +kernel)
private theorem t3256 : ∀ j : Fin 4, cell (3256+j.val) :=
  tile sound 3256 4 (by decide +kernel)
private theorem t3260 : ∀ j : Fin 4, cell (3260+j.val) :=
  tile sound 3260 4 (by decide +kernel)

theorem rows3200 : ∀ j : Fin 64, cell (3200+j.val) :=
  (join (p := cell) (o := 3200) (a := 32) (b := 32)
    (join (p := cell) (o := 3200) (a := 16) (b := 16)
    (join (p := cell) (o := 3200) (a := 8) (b := 8)
    (join (p := cell) (o := 3200) (a := 4) (b := 4)
    t3200 t3204) (join (p := cell) (o := 3208) (a := 4) (b := 4)
    t3208 t3212)) (join (p := cell) (o := 3216) (a := 8) (b := 8)
    (join (p := cell) (o := 3216) (a := 4) (b := 4)
    t3216 t3220) (join (p := cell) (o := 3224) (a := 4) (b := 4)
    t3224 t3228))) (join (p := cell) (o := 3232) (a := 16) (b := 16)
    (join (p := cell) (o := 3232) (a := 8) (b := 8)
    (join (p := cell) (o := 3232) (a := 4) (b := 4)
    t3232 t3236) (join (p := cell) (o := 3240) (a := 4) (b := 4)
    t3240 t3244)) (join (p := cell) (o := 3248) (a := 8) (b := 8)
    (join (p := cell) (o := 3248) (a := 4) (b := 4)
    t3248 t3252) (join (p := cell) (o := 3256) (a := 4) (b := 4)
    t3256 t3260))))

end DeletionCapacity.Upper.SmallDSharp10
