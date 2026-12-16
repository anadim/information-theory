import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t192 : ∀ j : Fin 4, cell (192+j.val) :=
  tile sound 192 4 (by decide +kernel)
private theorem t196 : ∀ j : Fin 4, cell (196+j.val) :=
  tile sound 196 4 (by decide +kernel)
private theorem t200 : ∀ j : Fin 4, cell (200+j.val) :=
  tile sound 200 4 (by decide +kernel)
private theorem t204 : ∀ j : Fin 4, cell (204+j.val) :=
  tile sound 204 4 (by decide +kernel)
private theorem t208 : ∀ j : Fin 4, cell (208+j.val) :=
  tile sound 208 4 (by decide +kernel)
private theorem t212 : ∀ j : Fin 4, cell (212+j.val) :=
  tile sound 212 4 (by decide +kernel)
private theorem t216 : ∀ j : Fin 4, cell (216+j.val) :=
  tile sound 216 4 (by decide +kernel)
private theorem t220 : ∀ j : Fin 4, cell (220+j.val) :=
  tile sound 220 4 (by decide +kernel)
private theorem t224 : ∀ j : Fin 4, cell (224+j.val) :=
  tile sound 224 4 (by decide +kernel)
private theorem t228 : ∀ j : Fin 4, cell (228+j.val) :=
  tile sound 228 4 (by decide +kernel)
private theorem t232 : ∀ j : Fin 4, cell (232+j.val) :=
  tile sound 232 4 (by decide +kernel)
private theorem t236 : ∀ j : Fin 4, cell (236+j.val) :=
  tile sound 236 4 (by decide +kernel)
private theorem t240 : ∀ j : Fin 4, cell (240+j.val) :=
  tile sound 240 4 (by decide +kernel)
private theorem t244 : ∀ j : Fin 4, cell (244+j.val) :=
  tile sound 244 4 (by decide +kernel)
private theorem t248 : ∀ j : Fin 4, cell (248+j.val) :=
  tile sound 248 4 (by decide +kernel)
private theorem t252 : ∀ j : Fin 4, cell (252+j.val) :=
  tile sound 252 4 (by decide +kernel)

theorem rows192 : ∀ j : Fin 64, cell (192+j.val) :=
  (join (p := cell) (o := 192) (a := 32) (b := 32)
    (join (p := cell) (o := 192) (a := 16) (b := 16)
    (join (p := cell) (o := 192) (a := 8) (b := 8)
    (join (p := cell) (o := 192) (a := 4) (b := 4)
    t192 t196) (join (p := cell) (o := 200) (a := 4) (b := 4)
    t200 t204)) (join (p := cell) (o := 208) (a := 8) (b := 8)
    (join (p := cell) (o := 208) (a := 4) (b := 4)
    t208 t212) (join (p := cell) (o := 216) (a := 4) (b := 4)
    t216 t220))) (join (p := cell) (o := 224) (a := 16) (b := 16)
    (join (p := cell) (o := 224) (a := 8) (b := 8)
    (join (p := cell) (o := 224) (a := 4) (b := 4)
    t224 t228) (join (p := cell) (o := 232) (a := 4) (b := 4)
    t232 t236)) (join (p := cell) (o := 240) (a := 8) (b := 8)
    (join (p := cell) (o := 240) (a := 4) (b := 4)
    t240 t244) (join (p := cell) (o := 248) (a := 4) (b := 4)
    t248 t252))))

end DeletionCapacity.Upper.SmallDSharp10
