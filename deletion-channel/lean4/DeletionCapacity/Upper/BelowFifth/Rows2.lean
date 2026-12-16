import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t256 : ∀ j : Fin 8, cell (256+j.val) :=
  tile packed_sound 256 8 (by decide +kernel)
private theorem t264 : ∀ j : Fin 8, cell (264+j.val) :=
  tile packed_sound 264 8 (by decide +kernel)
private theorem t272 : ∀ j : Fin 8, cell (272+j.val) :=
  tile packed_sound 272 8 (by decide +kernel)
private theorem t280 : ∀ j : Fin 8, cell (280+j.val) :=
  tile packed_sound 280 8 (by decide +kernel)
private theorem t288 : ∀ j : Fin 8, cell (288+j.val) :=
  tile packed_sound 288 8 (by decide +kernel)
private theorem t296 : ∀ j : Fin 8, cell (296+j.val) :=
  tile packed_sound 296 8 (by decide +kernel)
private theorem t304 : ∀ j : Fin 8, cell (304+j.val) :=
  tile packed_sound 304 8 (by decide +kernel)
private theorem t312 : ∀ j : Fin 8, cell (312+j.val) :=
  tile packed_sound 312 8 (by decide +kernel)
private theorem t320 : ∀ j : Fin 8, cell (320+j.val) :=
  tile packed_sound 320 8 (by decide +kernel)
private theorem t328 : ∀ j : Fin 8, cell (328+j.val) :=
  tile packed_sound 328 8 (by decide +kernel)
private theorem t336 : ∀ j : Fin 8, cell (336+j.val) :=
  tile packed_sound 336 8 (by decide +kernel)
private theorem t344 : ∀ j : Fin 8, cell (344+j.val) :=
  tile packed_sound 344 8 (by decide +kernel)
private theorem t352 : ∀ j : Fin 8, cell (352+j.val) :=
  tile packed_sound 352 8 (by decide +kernel)
private theorem t360 : ∀ j : Fin 8, cell (360+j.val) :=
  tile packed_sound 360 8 (by decide +kernel)
private theorem t368 : ∀ j : Fin 8, cell (368+j.val) :=
  tile packed_sound 368 8 (by decide +kernel)
private theorem t376 : ∀ j : Fin 8, cell (376+j.val) :=
  tile packed_sound 376 8 (by decide +kernel)

theorem rows256 : ∀ j : Fin 128, cell (256+j.val) :=
  (join (p := cell) (o := 256) (a := 64) (b := 64)
    (join (p := cell) (o := 256) (a := 32) (b := 32)
    (join (p := cell) (o := 256) (a := 16) (b := 16)
    (join (p := cell) (o := 256) (a := 8) (b := 8)
    t256 t264) (join (p := cell) (o := 272) (a := 8) (b := 8)
    t272 t280)) (join (p := cell) (o := 288) (a := 16) (b := 16)
    (join (p := cell) (o := 288) (a := 8) (b := 8)
    t288 t296) (join (p := cell) (o := 304) (a := 8) (b := 8)
    t304 t312))) (join (p := cell) (o := 320) (a := 32) (b := 32)
    (join (p := cell) (o := 320) (a := 16) (b := 16)
    (join (p := cell) (o := 320) (a := 8) (b := 8)
    t320 t328) (join (p := cell) (o := 336) (a := 8) (b := 8)
    t336 t344)) (join (p := cell) (o := 352) (a := 16) (b := 16)
    (join (p := cell) (o := 352) (a := 8) (b := 8)
    t352 t360) (join (p := cell) (o := 368) (a := 8) (b := 8)
    t368 t376))))

end DeletionCapacity.Upper.BelowFifth
