import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t2176 : ∀ j : Fin 8, cell (2176+j.val) :=
  tile packed_sound 2176 8 (by decide +kernel)
private theorem t2184 : ∀ j : Fin 8, cell (2184+j.val) :=
  tile packed_sound 2184 8 (by decide +kernel)
private theorem t2192 : ∀ j : Fin 8, cell (2192+j.val) :=
  tile packed_sound 2192 8 (by decide +kernel)
private theorem t2200 : ∀ j : Fin 8, cell (2200+j.val) :=
  tile packed_sound 2200 8 (by decide +kernel)
private theorem t2208 : ∀ j : Fin 8, cell (2208+j.val) :=
  tile packed_sound 2208 8 (by decide +kernel)
private theorem t2216 : ∀ j : Fin 8, cell (2216+j.val) :=
  tile packed_sound 2216 8 (by decide +kernel)
private theorem t2224 : ∀ j : Fin 8, cell (2224+j.val) :=
  tile packed_sound 2224 8 (by decide +kernel)
private theorem t2232 : ∀ j : Fin 8, cell (2232+j.val) :=
  tile packed_sound 2232 8 (by decide +kernel)
private theorem t2240 : ∀ j : Fin 8, cell (2240+j.val) :=
  tile packed_sound 2240 8 (by decide +kernel)
private theorem t2248 : ∀ j : Fin 8, cell (2248+j.val) :=
  tile packed_sound 2248 8 (by decide +kernel)
private theorem t2256 : ∀ j : Fin 8, cell (2256+j.val) :=
  tile packed_sound 2256 8 (by decide +kernel)
private theorem t2264 : ∀ j : Fin 8, cell (2264+j.val) :=
  tile packed_sound 2264 8 (by decide +kernel)
private theorem t2272 : ∀ j : Fin 8, cell (2272+j.val) :=
  tile packed_sound 2272 8 (by decide +kernel)
private theorem t2280 : ∀ j : Fin 8, cell (2280+j.val) :=
  tile packed_sound 2280 8 (by decide +kernel)
private theorem t2288 : ∀ j : Fin 8, cell (2288+j.val) :=
  tile packed_sound 2288 8 (by decide +kernel)
private theorem t2296 : ∀ j : Fin 8, cell (2296+j.val) :=
  tile packed_sound 2296 8 (by decide +kernel)

theorem rows2176 : ∀ j : Fin 128, cell (2176+j.val) :=
  (join (p := cell) (o := 2176) (a := 64) (b := 64)
    (join (p := cell) (o := 2176) (a := 32) (b := 32)
    (join (p := cell) (o := 2176) (a := 16) (b := 16)
    (join (p := cell) (o := 2176) (a := 8) (b := 8)
    t2176 t2184) (join (p := cell) (o := 2192) (a := 8) (b := 8)
    t2192 t2200)) (join (p := cell) (o := 2208) (a := 16) (b := 16)
    (join (p := cell) (o := 2208) (a := 8) (b := 8)
    t2208 t2216) (join (p := cell) (o := 2224) (a := 8) (b := 8)
    t2224 t2232))) (join (p := cell) (o := 2240) (a := 32) (b := 32)
    (join (p := cell) (o := 2240) (a := 16) (b := 16)
    (join (p := cell) (o := 2240) (a := 8) (b := 8)
    t2240 t2248) (join (p := cell) (o := 2256) (a := 8) (b := 8)
    t2256 t2264)) (join (p := cell) (o := 2272) (a := 16) (b := 16)
    (join (p := cell) (o := 2272) (a := 8) (b := 8)
    t2272 t2280) (join (p := cell) (o := 2288) (a := 8) (b := 8)
    t2288 t2296))))

end DeletionCapacity.Upper.BelowFifth
