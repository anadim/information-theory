import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2112 : ∀ j : Fin 4, cell (2112+j.val) :=
  tile sound 2112 4 (by decide +kernel)
private theorem t2116 : ∀ j : Fin 4, cell (2116+j.val) :=
  tile sound 2116 4 (by decide +kernel)
private theorem t2120 : ∀ j : Fin 4, cell (2120+j.val) :=
  tile sound 2120 4 (by decide +kernel)
private theorem t2124 : ∀ j : Fin 4, cell (2124+j.val) :=
  tile sound 2124 4 (by decide +kernel)
private theorem t2128 : ∀ j : Fin 4, cell (2128+j.val) :=
  tile sound 2128 4 (by decide +kernel)
private theorem t2132 : ∀ j : Fin 4, cell (2132+j.val) :=
  tile sound 2132 4 (by decide +kernel)
private theorem t2136 : ∀ j : Fin 4, cell (2136+j.val) :=
  tile sound 2136 4 (by decide +kernel)
private theorem t2140 : ∀ j : Fin 4, cell (2140+j.val) :=
  tile sound 2140 4 (by decide +kernel)
private theorem t2144 : ∀ j : Fin 4, cell (2144+j.val) :=
  tile sound 2144 4 (by decide +kernel)
private theorem t2148 : ∀ j : Fin 4, cell (2148+j.val) :=
  tile sound 2148 4 (by decide +kernel)
private theorem t2152 : ∀ j : Fin 4, cell (2152+j.val) :=
  tile sound 2152 4 (by decide +kernel)
private theorem t2156 : ∀ j : Fin 4, cell (2156+j.val) :=
  tile sound 2156 4 (by decide +kernel)
private theorem t2160 : ∀ j : Fin 4, cell (2160+j.val) :=
  tile sound 2160 4 (by decide +kernel)
private theorem t2164 : ∀ j : Fin 4, cell (2164+j.val) :=
  tile sound 2164 4 (by decide +kernel)
private theorem t2168 : ∀ j : Fin 4, cell (2168+j.val) :=
  tile sound 2168 4 (by decide +kernel)
private theorem t2172 : ∀ j : Fin 4, cell (2172+j.val) :=
  tile sound 2172 4 (by decide +kernel)

theorem rows2112 : ∀ j : Fin 64, cell (2112+j.val) :=
  (join (p := cell) (o := 2112) (a := 32) (b := 32)
    (join (p := cell) (o := 2112) (a := 16) (b := 16)
    (join (p := cell) (o := 2112) (a := 8) (b := 8)
    (join (p := cell) (o := 2112) (a := 4) (b := 4)
    t2112 t2116) (join (p := cell) (o := 2120) (a := 4) (b := 4)
    t2120 t2124)) (join (p := cell) (o := 2128) (a := 8) (b := 8)
    (join (p := cell) (o := 2128) (a := 4) (b := 4)
    t2128 t2132) (join (p := cell) (o := 2136) (a := 4) (b := 4)
    t2136 t2140))) (join (p := cell) (o := 2144) (a := 16) (b := 16)
    (join (p := cell) (o := 2144) (a := 8) (b := 8)
    (join (p := cell) (o := 2144) (a := 4) (b := 4)
    t2144 t2148) (join (p := cell) (o := 2152) (a := 4) (b := 4)
    t2152 t2156)) (join (p := cell) (o := 2160) (a := 8) (b := 8)
    (join (p := cell) (o := 2160) (a := 4) (b := 4)
    t2160 t2164) (join (p := cell) (o := 2168) (a := 4) (b := 4)
    t2168 t2172))))

end DeletionCapacity.Upper.SmallDSharp05
