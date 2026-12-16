import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2176 : ∀ j : Fin 4, cell (2176+j.val) :=
  tile sound 2176 4 (by decide +kernel)
private theorem t2180 : ∀ j : Fin 4, cell (2180+j.val) :=
  tile sound 2180 4 (by decide +kernel)
private theorem t2184 : ∀ j : Fin 4, cell (2184+j.val) :=
  tile sound 2184 4 (by decide +kernel)
private theorem t2188 : ∀ j : Fin 4, cell (2188+j.val) :=
  tile sound 2188 4 (by decide +kernel)
private theorem t2192 : ∀ j : Fin 4, cell (2192+j.val) :=
  tile sound 2192 4 (by decide +kernel)
private theorem t2196 : ∀ j : Fin 4, cell (2196+j.val) :=
  tile sound 2196 4 (by decide +kernel)
private theorem t2200 : ∀ j : Fin 4, cell (2200+j.val) :=
  tile sound 2200 4 (by decide +kernel)
private theorem t2204 : ∀ j : Fin 4, cell (2204+j.val) :=
  tile sound 2204 4 (by decide +kernel)
private theorem t2208 : ∀ j : Fin 4, cell (2208+j.val) :=
  tile sound 2208 4 (by decide +kernel)
private theorem t2212 : ∀ j : Fin 4, cell (2212+j.val) :=
  tile sound 2212 4 (by decide +kernel)
private theorem t2216 : ∀ j : Fin 4, cell (2216+j.val) :=
  tile sound 2216 4 (by decide +kernel)
private theorem t2220 : ∀ j : Fin 4, cell (2220+j.val) :=
  tile sound 2220 4 (by decide +kernel)
private theorem t2224 : ∀ j : Fin 4, cell (2224+j.val) :=
  tile sound 2224 4 (by decide +kernel)
private theorem t2228 : ∀ j : Fin 4, cell (2228+j.val) :=
  tile sound 2228 4 (by decide +kernel)
private theorem t2232 : ∀ j : Fin 4, cell (2232+j.val) :=
  tile sound 2232 4 (by decide +kernel)
private theorem t2236 : ∀ j : Fin 4, cell (2236+j.val) :=
  tile sound 2236 4 (by decide +kernel)

theorem rows2176 : ∀ j : Fin 64, cell (2176+j.val) :=
  (join (p := cell) (o := 2176) (a := 32) (b := 32)
    (join (p := cell) (o := 2176) (a := 16) (b := 16)
    (join (p := cell) (o := 2176) (a := 8) (b := 8)
    (join (p := cell) (o := 2176) (a := 4) (b := 4)
    t2176 t2180) (join (p := cell) (o := 2184) (a := 4) (b := 4)
    t2184 t2188)) (join (p := cell) (o := 2192) (a := 8) (b := 8)
    (join (p := cell) (o := 2192) (a := 4) (b := 4)
    t2192 t2196) (join (p := cell) (o := 2200) (a := 4) (b := 4)
    t2200 t2204))) (join (p := cell) (o := 2208) (a := 16) (b := 16)
    (join (p := cell) (o := 2208) (a := 8) (b := 8)
    (join (p := cell) (o := 2208) (a := 4) (b := 4)
    t2208 t2212) (join (p := cell) (o := 2216) (a := 4) (b := 4)
    t2216 t2220)) (join (p := cell) (o := 2224) (a := 8) (b := 8)
    (join (p := cell) (o := 2224) (a := 4) (b := 4)
    t2224 t2228) (join (p := cell) (o := 2232) (a := 4) (b := 4)
    t2232 t2236))))

end DeletionCapacity.Upper.SmallDSharp05
