import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2048 : ∀ j : Fin 4, cell (2048 + j.val) :=
  tile sound 2048 4 (by decide +kernel)
private theorem tile2052 : ∀ j : Fin 4, cell (2052 + j.val) :=
  tile sound 2052 4 (by decide +kernel)
private theorem tile2056 : ∀ j : Fin 4, cell (2056 + j.val) :=
  tile sound 2056 4 (by decide +kernel)
private theorem tile2060 : ∀ j : Fin 4, cell (2060 + j.val) :=
  tile sound 2060 4 (by decide +kernel)
private theorem tile2064 : ∀ j : Fin 4, cell (2064 + j.val) :=
  tile sound 2064 4 (by decide +kernel)
private theorem tile2068 : ∀ j : Fin 4, cell (2068 + j.val) :=
  tile sound 2068 4 (by decide +kernel)
private theorem tile2072 : ∀ j : Fin 4, cell (2072 + j.val) :=
  tile sound 2072 4 (by decide +kernel)
private theorem tile2076 : ∀ j : Fin 4, cell (2076 + j.val) :=
  tile sound 2076 4 (by decide +kernel)
private theorem tile2080 : ∀ j : Fin 4, cell (2080 + j.val) :=
  tile sound 2080 4 (by decide +kernel)
private theorem tile2084 : ∀ j : Fin 4, cell (2084 + j.val) :=
  tile sound 2084 4 (by decide +kernel)
private theorem tile2088 : ∀ j : Fin 4, cell (2088 + j.val) :=
  tile sound 2088 4 (by decide +kernel)
private theorem tile2092 : ∀ j : Fin 4, cell (2092 + j.val) :=
  tile sound 2092 4 (by decide +kernel)
private theorem tile2096 : ∀ j : Fin 4, cell (2096 + j.val) :=
  tile sound 2096 4 (by decide +kernel)
private theorem tile2100 : ∀ j : Fin 4, cell (2100 + j.val) :=
  tile sound 2100 4 (by decide +kernel)
private theorem tile2104 : ∀ j : Fin 4, cell (2104 + j.val) :=
  tile sound 2104 4 (by decide +kernel)
private theorem tile2108 : ∀ j : Fin 4, cell (2108 + j.val) :=
  tile sound 2108 4 (by decide +kernel)

theorem block2048 : ∀ j : Fin 64, cell (2048 + j.val) :=
  (join (p := cell) (o := 2048) (a := 32) (b := 32)
    (join (p := cell) (o := 2048) (a := 16) (b := 16)
    (join (p := cell) (o := 2048) (a := 8) (b := 8)
    (join (p := cell) (o := 2048) (a := 4) (b := 4)
    tile2048 tile2052) (join (p := cell) (o := 2056) (a := 4) (b := 4)
    tile2056 tile2060)) (join (p := cell) (o := 2064) (a := 8) (b := 8)
    (join (p := cell) (o := 2064) (a := 4) (b := 4)
    tile2064 tile2068) (join (p := cell) (o := 2072) (a := 4) (b := 4)
    tile2072 tile2076))) (join (p := cell) (o := 2080) (a := 16) (b := 16)
    (join (p := cell) (o := 2080) (a := 8) (b := 8)
    (join (p := cell) (o := 2080) (a := 4) (b := 4)
    tile2080 tile2084) (join (p := cell) (o := 2088) (a := 4) (b := 4)
    tile2088 tile2092)) (join (p := cell) (o := 2096) (a := 8) (b := 8)
    (join (p := cell) (o := 2096) (a := 4) (b := 4)
    tile2096 tile2100) (join (p := cell) (o := 2104) (a := 4) (b := 4)
    tile2104 tile2108))))

end DeletionCapacity.Upper.High
