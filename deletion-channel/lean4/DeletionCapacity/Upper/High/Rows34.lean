import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2176 : ∀ j : Fin 4, cell (2176 + j.val) :=
  tile sound 2176 4 (by decide +kernel)
private theorem tile2180 : ∀ j : Fin 4, cell (2180 + j.val) :=
  tile sound 2180 4 (by decide +kernel)
private theorem tile2184 : ∀ j : Fin 4, cell (2184 + j.val) :=
  tile sound 2184 4 (by decide +kernel)
private theorem tile2188 : ∀ j : Fin 4, cell (2188 + j.val) :=
  tile sound 2188 4 (by decide +kernel)
private theorem tile2192 : ∀ j : Fin 4, cell (2192 + j.val) :=
  tile sound 2192 4 (by decide +kernel)
private theorem tile2196 : ∀ j : Fin 4, cell (2196 + j.val) :=
  tile sound 2196 4 (by decide +kernel)
private theorem tile2200 : ∀ j : Fin 4, cell (2200 + j.val) :=
  tile sound 2200 4 (by decide +kernel)
private theorem tile2204 : ∀ j : Fin 4, cell (2204 + j.val) :=
  tile sound 2204 4 (by decide +kernel)
private theorem tile2208 : ∀ j : Fin 4, cell (2208 + j.val) :=
  tile sound 2208 4 (by decide +kernel)
private theorem tile2212 : ∀ j : Fin 4, cell (2212 + j.val) :=
  tile sound 2212 4 (by decide +kernel)
private theorem tile2216 : ∀ j : Fin 4, cell (2216 + j.val) :=
  tile sound 2216 4 (by decide +kernel)
private theorem tile2220 : ∀ j : Fin 4, cell (2220 + j.val) :=
  tile sound 2220 4 (by decide +kernel)
private theorem tile2224 : ∀ j : Fin 4, cell (2224 + j.val) :=
  tile sound 2224 4 (by decide +kernel)
private theorem tile2228 : ∀ j : Fin 4, cell (2228 + j.val) :=
  tile sound 2228 4 (by decide +kernel)
private theorem tile2232 : ∀ j : Fin 4, cell (2232 + j.val) :=
  tile sound 2232 4 (by decide +kernel)
private theorem tile2236 : ∀ j : Fin 4, cell (2236 + j.val) :=
  tile sound 2236 4 (by decide +kernel)

theorem block2176 : ∀ j : Fin 64, cell (2176 + j.val) :=
  (join (p := cell) (o := 2176) (a := 32) (b := 32)
    (join (p := cell) (o := 2176) (a := 16) (b := 16)
    (join (p := cell) (o := 2176) (a := 8) (b := 8)
    (join (p := cell) (o := 2176) (a := 4) (b := 4)
    tile2176 tile2180) (join (p := cell) (o := 2184) (a := 4) (b := 4)
    tile2184 tile2188)) (join (p := cell) (o := 2192) (a := 8) (b := 8)
    (join (p := cell) (o := 2192) (a := 4) (b := 4)
    tile2192 tile2196) (join (p := cell) (o := 2200) (a := 4) (b := 4)
    tile2200 tile2204))) (join (p := cell) (o := 2208) (a := 16) (b := 16)
    (join (p := cell) (o := 2208) (a := 8) (b := 8)
    (join (p := cell) (o := 2208) (a := 4) (b := 4)
    tile2208 tile2212) (join (p := cell) (o := 2216) (a := 4) (b := 4)
    tile2216 tile2220)) (join (p := cell) (o := 2224) (a := 8) (b := 8)
    (join (p := cell) (o := 2224) (a := 4) (b := 4)
    tile2224 tile2228) (join (p := cell) (o := 2232) (a := 4) (b := 4)
    tile2232 tile2236))))

end DeletionCapacity.Upper.High
