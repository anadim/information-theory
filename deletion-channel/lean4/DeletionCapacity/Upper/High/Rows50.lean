import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3200 : ∀ j : Fin 4, cell (3200 + j.val) :=
  tile sound 3200 4 (by decide +kernel)
private theorem tile3204 : ∀ j : Fin 4, cell (3204 + j.val) :=
  tile sound 3204 4 (by decide +kernel)
private theorem tile3208 : ∀ j : Fin 4, cell (3208 + j.val) :=
  tile sound 3208 4 (by decide +kernel)
private theorem tile3212 : ∀ j : Fin 4, cell (3212 + j.val) :=
  tile sound 3212 4 (by decide +kernel)
private theorem tile3216 : ∀ j : Fin 4, cell (3216 + j.val) :=
  tile sound 3216 4 (by decide +kernel)
private theorem tile3220 : ∀ j : Fin 4, cell (3220 + j.val) :=
  tile sound 3220 4 (by decide +kernel)
private theorem tile3224 : ∀ j : Fin 4, cell (3224 + j.val) :=
  tile sound 3224 4 (by decide +kernel)
private theorem tile3228 : ∀ j : Fin 4, cell (3228 + j.val) :=
  tile sound 3228 4 (by decide +kernel)
private theorem tile3232 : ∀ j : Fin 4, cell (3232 + j.val) :=
  tile sound 3232 4 (by decide +kernel)
private theorem tile3236 : ∀ j : Fin 4, cell (3236 + j.val) :=
  tile sound 3236 4 (by decide +kernel)
private theorem tile3240 : ∀ j : Fin 4, cell (3240 + j.val) :=
  tile sound 3240 4 (by decide +kernel)
private theorem tile3244 : ∀ j : Fin 4, cell (3244 + j.val) :=
  tile sound 3244 4 (by decide +kernel)
private theorem tile3248 : ∀ j : Fin 4, cell (3248 + j.val) :=
  tile sound 3248 4 (by decide +kernel)
private theorem tile3252 : ∀ j : Fin 4, cell (3252 + j.val) :=
  tile sound 3252 4 (by decide +kernel)
private theorem tile3256 : ∀ j : Fin 4, cell (3256 + j.val) :=
  tile sound 3256 4 (by decide +kernel)
private theorem tile3260 : ∀ j : Fin 4, cell (3260 + j.val) :=
  tile sound 3260 4 (by decide +kernel)

theorem block3200 : ∀ j : Fin 64, cell (3200 + j.val) :=
  (join (p := cell) (o := 3200) (a := 32) (b := 32)
    (join (p := cell) (o := 3200) (a := 16) (b := 16)
    (join (p := cell) (o := 3200) (a := 8) (b := 8)
    (join (p := cell) (o := 3200) (a := 4) (b := 4)
    tile3200 tile3204) (join (p := cell) (o := 3208) (a := 4) (b := 4)
    tile3208 tile3212)) (join (p := cell) (o := 3216) (a := 8) (b := 8)
    (join (p := cell) (o := 3216) (a := 4) (b := 4)
    tile3216 tile3220) (join (p := cell) (o := 3224) (a := 4) (b := 4)
    tile3224 tile3228))) (join (p := cell) (o := 3232) (a := 16) (b := 16)
    (join (p := cell) (o := 3232) (a := 8) (b := 8)
    (join (p := cell) (o := 3232) (a := 4) (b := 4)
    tile3232 tile3236) (join (p := cell) (o := 3240) (a := 4) (b := 4)
    tile3240 tile3244)) (join (p := cell) (o := 3248) (a := 8) (b := 8)
    (join (p := cell) (o := 3248) (a := 4) (b := 4)
    tile3248 tile3252) (join (p := cell) (o := 3256) (a := 4) (b := 4)
    tile3256 tile3260))))

end DeletionCapacity.Upper.High
