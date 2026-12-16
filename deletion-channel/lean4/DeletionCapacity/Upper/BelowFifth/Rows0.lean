import DeletionCapacity.Upper.BelowFifth.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t0 : ∀ j : Fin 8, cell (0+j.val) :=
  tile quick_sound 0 8 (by decide +kernel)
private theorem t8 : ∀ j : Fin 8, cell (8+j.val) :=
  tile quick_sound 8 8 (by decide +kernel)
private theorem t16 : ∀ j : Fin 8, cell (16+j.val) :=
  tile quick_sound 16 8 (by decide +kernel)
private theorem t24 : ∀ j : Fin 8, cell (24+j.val) :=
  tile quick_sound 24 8 (by decide +kernel)
private theorem t32 : ∀ j : Fin 8, cell (32+j.val) :=
  tile quick_sound 32 8 (by decide +kernel)
private theorem t40 : ∀ j : Fin 8, cell (40+j.val) :=
  tile quick_sound 40 8 (by decide +kernel)
private theorem t48 : ∀ j : Fin 8, cell (48+j.val) :=
  tile quick_sound 48 8 (by decide +kernel)
private theorem t56 : ∀ j : Fin 8, cell (56+j.val) :=
  tile quick_sound 56 8 (by decide +kernel)
private theorem t64 : ∀ j : Fin 8, cell (64+j.val) :=
  tile quick_sound 64 8 (by decide +kernel)
private theorem t72 : ∀ j : Fin 8, cell (72+j.val) :=
  tile quick_sound 72 8 (by decide +kernel)
private theorem t80 : ∀ j : Fin 8, cell (80+j.val) :=
  tile quick_sound 80 8 (by decide +kernel)
private theorem t88 : ∀ j : Fin 8, cell (88+j.val) :=
  tile quick_sound 88 8 (by decide +kernel)
private theorem t96 : ∀ j : Fin 8, cell (96+j.val) :=
  tile quick_sound 96 8 (by decide +kernel)
private theorem t104 : ∀ j : Fin 8, cell (104+j.val) :=
  tile quick_sound 104 8 (by decide +kernel)
private theorem t112 : ∀ j : Fin 8, cell (112+j.val) :=
  tile quick_sound 112 8 (by decide +kernel)
private theorem t120 : ∀ j : Fin 8, cell (120+j.val) :=
  tile quick_sound 120 8 (by decide +kernel)

theorem rows0 : ∀ j : Fin 128, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 64) (b := 64)
    (join (p := cell) (o := 0) (a := 32) (b := 32)
    (join (p := cell) (o := 0) (a := 16) (b := 16)
    (join (p := cell) (o := 0) (a := 8) (b := 8)
    t0 t8) (join (p := cell) (o := 16) (a := 8) (b := 8)
    t16 t24)) (join (p := cell) (o := 32) (a := 16) (b := 16)
    (join (p := cell) (o := 32) (a := 8) (b := 8)
    t32 t40) (join (p := cell) (o := 48) (a := 8) (b := 8)
    t48 t56))) (join (p := cell) (o := 64) (a := 32) (b := 32)
    (join (p := cell) (o := 64) (a := 16) (b := 16)
    (join (p := cell) (o := 64) (a := 8) (b := 8)
    t64 t72) (join (p := cell) (o := 80) (a := 8) (b := 8)
    t80 t88)) (join (p := cell) (o := 96) (a := 16) (b := 16)
    (join (p := cell) (o := 96) (a := 8) (b := 8)
    t96 t104) (join (p := cell) (o := 112) (a := 8) (b := 8)
    t112 t120))))

end DeletionCapacity.Upper.BelowFifth
