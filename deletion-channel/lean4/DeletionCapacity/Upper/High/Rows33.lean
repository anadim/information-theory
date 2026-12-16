import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2112 : ∀ j : Fin 4, cell (2112 + j.val) :=
  tile sound 2112 4 (by decide +kernel)
private theorem tile2116 : ∀ j : Fin 4, cell (2116 + j.val) :=
  tile sound 2116 4 (by decide +kernel)
private theorem tile2120 : ∀ j : Fin 4, cell (2120 + j.val) :=
  tile sound 2120 4 (by decide +kernel)
private theorem tile2124 : ∀ j : Fin 4, cell (2124 + j.val) :=
  tile sound 2124 4 (by decide +kernel)
private theorem tile2128 : ∀ j : Fin 4, cell (2128 + j.val) :=
  tile sound 2128 4 (by decide +kernel)
private theorem tile2132 : ∀ j : Fin 4, cell (2132 + j.val) :=
  tile sound 2132 4 (by decide +kernel)
private theorem tile2136 : ∀ j : Fin 4, cell (2136 + j.val) :=
  tile sound 2136 4 (by decide +kernel)
private theorem tile2140 : ∀ j : Fin 4, cell (2140 + j.val) :=
  tile sound 2140 4 (by decide +kernel)
private theorem tile2144 : ∀ j : Fin 4, cell (2144 + j.val) :=
  tile sound 2144 4 (by decide +kernel)
private theorem tile2148 : ∀ j : Fin 4, cell (2148 + j.val) :=
  tile sound 2148 4 (by decide +kernel)
private theorem tile2152 : ∀ j : Fin 4, cell (2152 + j.val) :=
  tile sound 2152 4 (by decide +kernel)
private theorem tile2156 : ∀ j : Fin 4, cell (2156 + j.val) :=
  tile sound 2156 4 (by decide +kernel)
private theorem tile2160 : ∀ j : Fin 4, cell (2160 + j.val) :=
  tile sound 2160 4 (by decide +kernel)
private theorem tile2164 : ∀ j : Fin 4, cell (2164 + j.val) :=
  tile sound 2164 4 (by decide +kernel)
private theorem tile2168 : ∀ j : Fin 4, cell (2168 + j.val) :=
  tile sound 2168 4 (by decide +kernel)
private theorem tile2172 : ∀ j : Fin 4, cell (2172 + j.val) :=
  tile sound 2172 4 (by decide +kernel)

theorem block2112 : ∀ j : Fin 64, cell (2112 + j.val) :=
  (join (p := cell) (o := 2112) (a := 32) (b := 32)
    (join (p := cell) (o := 2112) (a := 16) (b := 16)
    (join (p := cell) (o := 2112) (a := 8) (b := 8)
    (join (p := cell) (o := 2112) (a := 4) (b := 4)
    tile2112 tile2116) (join (p := cell) (o := 2120) (a := 4) (b := 4)
    tile2120 tile2124)) (join (p := cell) (o := 2128) (a := 8) (b := 8)
    (join (p := cell) (o := 2128) (a := 4) (b := 4)
    tile2128 tile2132) (join (p := cell) (o := 2136) (a := 4) (b := 4)
    tile2136 tile2140))) (join (p := cell) (o := 2144) (a := 16) (b := 16)
    (join (p := cell) (o := 2144) (a := 8) (b := 8)
    (join (p := cell) (o := 2144) (a := 4) (b := 4)
    tile2144 tile2148) (join (p := cell) (o := 2152) (a := 4) (b := 4)
    tile2152 tile2156)) (join (p := cell) (o := 2160) (a := 8) (b := 8)
    (join (p := cell) (o := 2160) (a := 4) (b := 4)
    tile2160 tile2164) (join (p := cell) (o := 2168) (a := 4) (b := 4)
    tile2168 tile2172))))

end DeletionCapacity.Upper.High
