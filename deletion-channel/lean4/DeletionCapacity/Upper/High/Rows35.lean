import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2240 : ∀ j : Fin 4, cell (2240 + j.val) :=
  tile sound 2240 4 (by decide +kernel)
private theorem tile2244 : ∀ j : Fin 4, cell (2244 + j.val) :=
  tile sound 2244 4 (by decide +kernel)
private theorem tile2248 : ∀ j : Fin 4, cell (2248 + j.val) :=
  tile sound 2248 4 (by decide +kernel)
private theorem tile2252 : ∀ j : Fin 4, cell (2252 + j.val) :=
  tile sound 2252 4 (by decide +kernel)
private theorem tile2256 : ∀ j : Fin 4, cell (2256 + j.val) :=
  tile sound 2256 4 (by decide +kernel)
private theorem tile2260 : ∀ j : Fin 4, cell (2260 + j.val) :=
  tile sound 2260 4 (by decide +kernel)
private theorem tile2264 : ∀ j : Fin 4, cell (2264 + j.val) :=
  tile sound 2264 4 (by decide +kernel)
private theorem tile2268 : ∀ j : Fin 4, cell (2268 + j.val) :=
  tile sound 2268 4 (by decide +kernel)
private theorem tile2272 : ∀ j : Fin 4, cell (2272 + j.val) :=
  tile sound 2272 4 (by decide +kernel)
private theorem tile2276 : ∀ j : Fin 4, cell (2276 + j.val) :=
  tile sound 2276 4 (by decide +kernel)
private theorem tile2280 : ∀ j : Fin 4, cell (2280 + j.val) :=
  tile sound 2280 4 (by decide +kernel)
private theorem tile2284 : ∀ j : Fin 4, cell (2284 + j.val) :=
  tile sound 2284 4 (by decide +kernel)
private theorem tile2288 : ∀ j : Fin 4, cell (2288 + j.val) :=
  tile sound 2288 4 (by decide +kernel)
private theorem tile2292 : ∀ j : Fin 4, cell (2292 + j.val) :=
  tile sound 2292 4 (by decide +kernel)
private theorem tile2296 : ∀ j : Fin 4, cell (2296 + j.val) :=
  tile sound 2296 4 (by decide +kernel)
private theorem tile2300 : ∀ j : Fin 4, cell (2300 + j.val) :=
  tile sound 2300 4 (by decide +kernel)

theorem block2240 : ∀ j : Fin 64, cell (2240 + j.val) :=
  (join (p := cell) (o := 2240) (a := 32) (b := 32)
    (join (p := cell) (o := 2240) (a := 16) (b := 16)
    (join (p := cell) (o := 2240) (a := 8) (b := 8)
    (join (p := cell) (o := 2240) (a := 4) (b := 4)
    tile2240 tile2244) (join (p := cell) (o := 2248) (a := 4) (b := 4)
    tile2248 tile2252)) (join (p := cell) (o := 2256) (a := 8) (b := 8)
    (join (p := cell) (o := 2256) (a := 4) (b := 4)
    tile2256 tile2260) (join (p := cell) (o := 2264) (a := 4) (b := 4)
    tile2264 tile2268))) (join (p := cell) (o := 2272) (a := 16) (b := 16)
    (join (p := cell) (o := 2272) (a := 8) (b := 8)
    (join (p := cell) (o := 2272) (a := 4) (b := 4)
    tile2272 tile2276) (join (p := cell) (o := 2280) (a := 4) (b := 4)
    tile2280 tile2284)) (join (p := cell) (o := 2288) (a := 8) (b := 8)
    (join (p := cell) (o := 2288) (a := 4) (b := 4)
    tile2288 tile2292) (join (p := cell) (o := 2296) (a := 4) (b := 4)
    tile2296 tile2300))))

end DeletionCapacity.Upper.High
