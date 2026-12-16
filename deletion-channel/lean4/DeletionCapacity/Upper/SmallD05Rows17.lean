import DeletionCapacity.Upper.SmallD05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallD05
open BdcUpper BDCFormal

private theorem t2176 : ∀ j : Fin 8, cell (2176+j.val) :=
  tile sound 2176 8 (by decide +kernel)
private theorem t2184 : ∀ j : Fin 8, cell (2184+j.val) :=
  tile sound 2184 8 (by decide +kernel)
private theorem t2192 : ∀ j : Fin 8, cell (2192+j.val) :=
  tile sound 2192 8 (by decide +kernel)
private theorem t2200 : ∀ j : Fin 8, cell (2200+j.val) :=
  tile sound 2200 8 (by decide +kernel)
private theorem t2208 : ∀ j : Fin 8, cell (2208+j.val) :=
  tile sound 2208 8 (by decide +kernel)
private theorem t2216 : ∀ j : Fin 8, cell (2216+j.val) :=
  tile sound 2216 8 (by decide +kernel)
private theorem t2224 : ∀ j : Fin 8, cell (2224+j.val) :=
  tile sound 2224 8 (by decide +kernel)
private theorem t2232 : ∀ j : Fin 8, cell (2232+j.val) :=
  tile sound 2232 8 (by decide +kernel)
private theorem t2240 : ∀ j : Fin 8, cell (2240+j.val) :=
  tile sound 2240 8 (by decide +kernel)
private theorem t2248 : ∀ j : Fin 8, cell (2248+j.val) :=
  tile sound 2248 8 (by decide +kernel)
private theorem t2256 : ∀ j : Fin 8, cell (2256+j.val) :=
  tile sound 2256 8 (by decide +kernel)
private theorem t2264 : ∀ j : Fin 8, cell (2264+j.val) :=
  tile sound 2264 8 (by decide +kernel)
private theorem t2272 : ∀ j : Fin 8, cell (2272+j.val) :=
  tile sound 2272 8 (by decide +kernel)
private theorem t2280 : ∀ j : Fin 2, cell (2280+j.val) :=
  tile sound 2280 2 (by decide +kernel)

theorem rows2176 : ∀ j : Fin 106, cell (2176+j.val) :=
  (join (p := cell) (o := 2176) (a := 56) (b := 50)
    (join (p := cell) (o := 2176) (a := 24) (b := 32)
    (join (p := cell) (o := 2176) (a := 8) (b := 16)
    t2176 (join (p := cell) (o := 2184) (a := 8) (b := 8)
    t2184 t2192)) (join (p := cell) (o := 2200) (a := 16) (b := 16)
    (join (p := cell) (o := 2200) (a := 8) (b := 8)
    t2200 t2208) (join (p := cell) (o := 2216) (a := 8) (b := 8)
    t2216 t2224))) (join (p := cell) (o := 2232) (a := 24) (b := 26)
    (join (p := cell) (o := 2232) (a := 8) (b := 16)
    t2232 (join (p := cell) (o := 2240) (a := 8) (b := 8)
    t2240 t2248)) (join (p := cell) (o := 2256) (a := 16) (b := 10)
    (join (p := cell) (o := 2256) (a := 8) (b := 8)
    t2256 t2264) (join (p := cell) (o := 2272) (a := 8) (b := 2)
    t2272 t2280))))

end DeletionCapacity.Upper.SmallD05
