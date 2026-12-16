import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2368 : ∀ j : Fin 4, cell (2368 + j.val) :=
  tile sound 2368 4 (by decide +kernel)
private theorem tile2372 : ∀ j : Fin 4, cell (2372 + j.val) :=
  tile sound 2372 4 (by decide +kernel)
private theorem tile2376 : ∀ j : Fin 4, cell (2376 + j.val) :=
  tile sound 2376 4 (by decide +kernel)
private theorem tile2380 : ∀ j : Fin 4, cell (2380 + j.val) :=
  tile sound 2380 4 (by decide +kernel)
private theorem tile2384 : ∀ j : Fin 4, cell (2384 + j.val) :=
  tile sound 2384 4 (by decide +kernel)
private theorem tile2388 : ∀ j : Fin 4, cell (2388 + j.val) :=
  tile sound 2388 4 (by decide +kernel)
private theorem tile2392 : ∀ j : Fin 4, cell (2392 + j.val) :=
  tile sound 2392 4 (by decide +kernel)
private theorem tile2396 : ∀ j : Fin 4, cell (2396 + j.val) :=
  tile sound 2396 4 (by decide +kernel)
private theorem tile2400 : ∀ j : Fin 4, cell (2400 + j.val) :=
  tile sound 2400 4 (by decide +kernel)
private theorem tile2404 : ∀ j : Fin 4, cell (2404 + j.val) :=
  tile sound 2404 4 (by decide +kernel)
private theorem tile2408 : ∀ j : Fin 4, cell (2408 + j.val) :=
  tile sound 2408 4 (by decide +kernel)
private theorem tile2412 : ∀ j : Fin 4, cell (2412 + j.val) :=
  tile sound 2412 4 (by decide +kernel)
private theorem tile2416 : ∀ j : Fin 4, cell (2416 + j.val) :=
  tile sound 2416 4 (by decide +kernel)
private theorem tile2420 : ∀ j : Fin 4, cell (2420 + j.val) :=
  tile sound 2420 4 (by decide +kernel)
private theorem tile2424 : ∀ j : Fin 4, cell (2424 + j.val) :=
  tile sound 2424 4 (by decide +kernel)
private theorem tile2428 : ∀ j : Fin 4, cell (2428 + j.val) :=
  tile sound 2428 4 (by decide +kernel)

theorem block2368 : ∀ j : Fin 64, cell (2368 + j.val) :=
  (join (p := cell) (o := 2368) (a := 32) (b := 32)
    (join (p := cell) (o := 2368) (a := 16) (b := 16)
    (join (p := cell) (o := 2368) (a := 8) (b := 8)
    (join (p := cell) (o := 2368) (a := 4) (b := 4)
    tile2368 tile2372) (join (p := cell) (o := 2376) (a := 4) (b := 4)
    tile2376 tile2380)) (join (p := cell) (o := 2384) (a := 8) (b := 8)
    (join (p := cell) (o := 2384) (a := 4) (b := 4)
    tile2384 tile2388) (join (p := cell) (o := 2392) (a := 4) (b := 4)
    tile2392 tile2396))) (join (p := cell) (o := 2400) (a := 16) (b := 16)
    (join (p := cell) (o := 2400) (a := 8) (b := 8)
    (join (p := cell) (o := 2400) (a := 4) (b := 4)
    tile2400 tile2404) (join (p := cell) (o := 2408) (a := 4) (b := 4)
    tile2408 tile2412)) (join (p := cell) (o := 2416) (a := 8) (b := 8)
    (join (p := cell) (o := 2416) (a := 4) (b := 4)
    tile2416 tile2420) (join (p := cell) (o := 2424) (a := 4) (b := 4)
    tile2424 tile2428))))

end DeletionCapacity.Upper.High
