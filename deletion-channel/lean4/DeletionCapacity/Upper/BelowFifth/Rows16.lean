import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t2048 : ∀ j : Fin 8, cell (2048+j.val) :=
  tile packed_sound 2048 8 (by decide +kernel)
private theorem t2056 : ∀ j : Fin 8, cell (2056+j.val) :=
  tile packed_sound 2056 8 (by decide +kernel)
private theorem t2064 : ∀ j : Fin 8, cell (2064+j.val) :=
  tile packed_sound 2064 8 (by decide +kernel)
private theorem t2072 : ∀ j : Fin 8, cell (2072+j.val) :=
  tile packed_sound 2072 8 (by decide +kernel)
private theorem t2080 : ∀ j : Fin 8, cell (2080+j.val) :=
  tile packed_sound 2080 8 (by decide +kernel)
private theorem t2088 : ∀ j : Fin 8, cell (2088+j.val) :=
  tile packed_sound 2088 8 (by decide +kernel)
private theorem t2096 : ∀ j : Fin 8, cell (2096+j.val) :=
  tile packed_sound 2096 8 (by decide +kernel)
private theorem t2104 : ∀ j : Fin 8, cell (2104+j.val) :=
  tile packed_sound 2104 8 (by decide +kernel)
private theorem t2112 : ∀ j : Fin 8, cell (2112+j.val) :=
  tile packed_sound 2112 8 (by decide +kernel)
private theorem t2120 : ∀ j : Fin 8, cell (2120+j.val) :=
  tile packed_sound 2120 8 (by decide +kernel)
private theorem t2128 : ∀ j : Fin 8, cell (2128+j.val) :=
  tile packed_sound 2128 8 (by decide +kernel)
private theorem t2136 : ∀ j : Fin 8, cell (2136+j.val) :=
  tile packed_sound 2136 8 (by decide +kernel)
private theorem t2144 : ∀ j : Fin 8, cell (2144+j.val) :=
  tile packed_sound 2144 8 (by decide +kernel)
private theorem t2152 : ∀ j : Fin 8, cell (2152+j.val) :=
  tile packed_sound 2152 8 (by decide +kernel)
private theorem t2160 : ∀ j : Fin 8, cell (2160+j.val) :=
  tile packed_sound 2160 8 (by decide +kernel)
private theorem t2168 : ∀ j : Fin 8, cell (2168+j.val) :=
  tile packed_sound 2168 8 (by decide +kernel)

theorem rows2048 : ∀ j : Fin 128, cell (2048+j.val) :=
  (join (p := cell) (o := 2048) (a := 64) (b := 64)
    (join (p := cell) (o := 2048) (a := 32) (b := 32)
    (join (p := cell) (o := 2048) (a := 16) (b := 16)
    (join (p := cell) (o := 2048) (a := 8) (b := 8)
    t2048 t2056) (join (p := cell) (o := 2064) (a := 8) (b := 8)
    t2064 t2072)) (join (p := cell) (o := 2080) (a := 16) (b := 16)
    (join (p := cell) (o := 2080) (a := 8) (b := 8)
    t2080 t2088) (join (p := cell) (o := 2096) (a := 8) (b := 8)
    t2096 t2104))) (join (p := cell) (o := 2112) (a := 32) (b := 32)
    (join (p := cell) (o := 2112) (a := 16) (b := 16)
    (join (p := cell) (o := 2112) (a := 8) (b := 8)
    t2112 t2120) (join (p := cell) (o := 2128) (a := 8) (b := 8)
    t2128 t2136)) (join (p := cell) (o := 2144) (a := 16) (b := 16)
    (join (p := cell) (o := 2144) (a := 8) (b := 8)
    t2144 t2152) (join (p := cell) (o := 2160) (a := 8) (b := 8)
    t2160 t2168))))

end DeletionCapacity.Upper.BelowFifth
