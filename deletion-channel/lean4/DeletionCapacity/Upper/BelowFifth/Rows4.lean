import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t512 : ∀ j : Fin 8, cell (512+j.val) :=
  tile packed_sound 512 8 (by decide +kernel)
private theorem t520 : ∀ j : Fin 8, cell (520+j.val) :=
  tile packed_sound 520 8 (by decide +kernel)
private theorem t528 : ∀ j : Fin 8, cell (528+j.val) :=
  tile packed_sound 528 8 (by decide +kernel)
private theorem t536 : ∀ j : Fin 8, cell (536+j.val) :=
  tile packed_sound 536 8 (by decide +kernel)
private theorem t544 : ∀ j : Fin 8, cell (544+j.val) :=
  tile packed_sound 544 8 (by decide +kernel)
private theorem t552 : ∀ j : Fin 8, cell (552+j.val) :=
  tile packed_sound 552 8 (by decide +kernel)
private theorem t560 : ∀ j : Fin 8, cell (560+j.val) :=
  tile packed_sound 560 8 (by decide +kernel)
private theorem t568 : ∀ j : Fin 8, cell (568+j.val) :=
  tile packed_sound 568 8 (by decide +kernel)
private theorem t576 : ∀ j : Fin 8, cell (576+j.val) :=
  tile packed_sound 576 8 (by decide +kernel)
private theorem t584 : ∀ j : Fin 8, cell (584+j.val) :=
  tile packed_sound 584 8 (by decide +kernel)
private theorem t592 : ∀ j : Fin 8, cell (592+j.val) :=
  tile packed_sound 592 8 (by decide +kernel)
private theorem t600 : ∀ j : Fin 8, cell (600+j.val) :=
  tile packed_sound 600 8 (by decide +kernel)
private theorem t608 : ∀ j : Fin 8, cell (608+j.val) :=
  tile packed_sound 608 8 (by decide +kernel)
private theorem t616 : ∀ j : Fin 8, cell (616+j.val) :=
  tile packed_sound 616 8 (by decide +kernel)
private theorem t624 : ∀ j : Fin 8, cell (624+j.val) :=
  tile packed_sound 624 8 (by decide +kernel)
private theorem t632 : ∀ j : Fin 8, cell (632+j.val) :=
  tile packed_sound 632 8 (by decide +kernel)

theorem rows512 : ∀ j : Fin 128, cell (512+j.val) :=
  (join (p := cell) (o := 512) (a := 64) (b := 64)
    (join (p := cell) (o := 512) (a := 32) (b := 32)
    (join (p := cell) (o := 512) (a := 16) (b := 16)
    (join (p := cell) (o := 512) (a := 8) (b := 8)
    t512 t520) (join (p := cell) (o := 528) (a := 8) (b := 8)
    t528 t536)) (join (p := cell) (o := 544) (a := 16) (b := 16)
    (join (p := cell) (o := 544) (a := 8) (b := 8)
    t544 t552) (join (p := cell) (o := 560) (a := 8) (b := 8)
    t560 t568))) (join (p := cell) (o := 576) (a := 32) (b := 32)
    (join (p := cell) (o := 576) (a := 16) (b := 16)
    (join (p := cell) (o := 576) (a := 8) (b := 8)
    t576 t584) (join (p := cell) (o := 592) (a := 8) (b := 8)
    t592 t600)) (join (p := cell) (o := 608) (a := 16) (b := 16)
    (join (p := cell) (o := 608) (a := 8) (b := 8)
    t608 t616) (join (p := cell) (o := 624) (a := 8) (b := 8)
    t624 t632))))

end DeletionCapacity.Upper.BelowFifth
