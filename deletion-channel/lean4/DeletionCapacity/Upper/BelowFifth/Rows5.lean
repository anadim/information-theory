import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t640 : ∀ j : Fin 8, cell (640+j.val) :=
  tile packed_sound 640 8 (by decide +kernel)
private theorem t648 : ∀ j : Fin 8, cell (648+j.val) :=
  tile packed_sound 648 8 (by decide +kernel)
private theorem t656 : ∀ j : Fin 8, cell (656+j.val) :=
  tile packed_sound 656 8 (by decide +kernel)
private theorem t664 : ∀ j : Fin 8, cell (664+j.val) :=
  tile packed_sound 664 8 (by decide +kernel)
private theorem t672 : ∀ j : Fin 8, cell (672+j.val) :=
  tile packed_sound 672 8 (by decide +kernel)
private theorem t680 : ∀ j : Fin 8, cell (680+j.val) :=
  tile packed_sound 680 8 (by decide +kernel)
private theorem t688 : ∀ j : Fin 8, cell (688+j.val) :=
  tile packed_sound 688 8 (by decide +kernel)
private theorem t696 : ∀ j : Fin 8, cell (696+j.val) :=
  tile packed_sound 696 8 (by decide +kernel)
private theorem t704 : ∀ j : Fin 8, cell (704+j.val) :=
  tile packed_sound 704 8 (by decide +kernel)
private theorem t712 : ∀ j : Fin 8, cell (712+j.val) :=
  tile packed_sound 712 8 (by decide +kernel)
private theorem t720 : ∀ j : Fin 8, cell (720+j.val) :=
  tile packed_sound 720 8 (by decide +kernel)
private theorem t728 : ∀ j : Fin 8, cell (728+j.val) :=
  tile packed_sound 728 8 (by decide +kernel)
private theorem t736 : ∀ j : Fin 8, cell (736+j.val) :=
  tile packed_sound 736 8 (by decide +kernel)
private theorem t744 : ∀ j : Fin 8, cell (744+j.val) :=
  tile packed_sound 744 8 (by decide +kernel)
private theorem t752 : ∀ j : Fin 8, cell (752+j.val) :=
  tile packed_sound 752 8 (by decide +kernel)
private theorem t760 : ∀ j : Fin 8, cell (760+j.val) :=
  tile packed_sound 760 8 (by decide +kernel)

theorem rows640 : ∀ j : Fin 128, cell (640+j.val) :=
  (join (p := cell) (o := 640) (a := 64) (b := 64)
    (join (p := cell) (o := 640) (a := 32) (b := 32)
    (join (p := cell) (o := 640) (a := 16) (b := 16)
    (join (p := cell) (o := 640) (a := 8) (b := 8)
    t640 t648) (join (p := cell) (o := 656) (a := 8) (b := 8)
    t656 t664)) (join (p := cell) (o := 672) (a := 16) (b := 16)
    (join (p := cell) (o := 672) (a := 8) (b := 8)
    t672 t680) (join (p := cell) (o := 688) (a := 8) (b := 8)
    t688 t696))) (join (p := cell) (o := 704) (a := 32) (b := 32)
    (join (p := cell) (o := 704) (a := 16) (b := 16)
    (join (p := cell) (o := 704) (a := 8) (b := 8)
    t704 t712) (join (p := cell) (o := 720) (a := 8) (b := 8)
    t720 t728)) (join (p := cell) (o := 736) (a := 16) (b := 16)
    (join (p := cell) (o := 736) (a := 8) (b := 8)
    t736 t744) (join (p := cell) (o := 752) (a := 8) (b := 8)
    t752 t760))))

end DeletionCapacity.Upper.BelowFifth
