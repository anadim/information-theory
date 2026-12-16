import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t896 : ∀ j : Fin 8, cell (896+j.val) :=
  tile packed_sound 896 8 (by decide +kernel)
private theorem t904 : ∀ j : Fin 8, cell (904+j.val) :=
  tile packed_sound 904 8 (by decide +kernel)
private theorem t912 : ∀ j : Fin 8, cell (912+j.val) :=
  tile packed_sound 912 8 (by decide +kernel)
private theorem t920 : ∀ j : Fin 8, cell (920+j.val) :=
  tile packed_sound 920 8 (by decide +kernel)
private theorem t928 : ∀ j : Fin 8, cell (928+j.val) :=
  tile packed_sound 928 8 (by decide +kernel)
private theorem t936 : ∀ j : Fin 8, cell (936+j.val) :=
  tile packed_sound 936 8 (by decide +kernel)
private theorem t944 : ∀ j : Fin 8, cell (944+j.val) :=
  tile packed_sound 944 8 (by decide +kernel)
private theorem t952 : ∀ j : Fin 8, cell (952+j.val) :=
  tile packed_sound 952 8 (by decide +kernel)
private theorem t960 : ∀ j : Fin 8, cell (960+j.val) :=
  tile packed_sound 960 8 (by decide +kernel)
private theorem t968 : ∀ j : Fin 8, cell (968+j.val) :=
  tile packed_sound 968 8 (by decide +kernel)
private theorem t976 : ∀ j : Fin 8, cell (976+j.val) :=
  tile packed_sound 976 8 (by decide +kernel)
private theorem t984 : ∀ j : Fin 8, cell (984+j.val) :=
  tile packed_sound 984 8 (by decide +kernel)
private theorem t992 : ∀ j : Fin 8, cell (992+j.val) :=
  tile packed_sound 992 8 (by decide +kernel)
private theorem t1000 : ∀ j : Fin 8, cell (1000+j.val) :=
  tile packed_sound 1000 8 (by decide +kernel)
private theorem t1008 : ∀ j : Fin 8, cell (1008+j.val) :=
  tile packed_sound 1008 8 (by decide +kernel)
private theorem t1016 : ∀ j : Fin 8, cell (1016+j.val) :=
  tile packed_sound 1016 8 (by decide +kernel)

theorem rows896 : ∀ j : Fin 128, cell (896+j.val) :=
  (join (p := cell) (o := 896) (a := 64) (b := 64)
    (join (p := cell) (o := 896) (a := 32) (b := 32)
    (join (p := cell) (o := 896) (a := 16) (b := 16)
    (join (p := cell) (o := 896) (a := 8) (b := 8)
    t896 t904) (join (p := cell) (o := 912) (a := 8) (b := 8)
    t912 t920)) (join (p := cell) (o := 928) (a := 16) (b := 16)
    (join (p := cell) (o := 928) (a := 8) (b := 8)
    t928 t936) (join (p := cell) (o := 944) (a := 8) (b := 8)
    t944 t952))) (join (p := cell) (o := 960) (a := 32) (b := 32)
    (join (p := cell) (o := 960) (a := 16) (b := 16)
    (join (p := cell) (o := 960) (a := 8) (b := 8)
    t960 t968) (join (p := cell) (o := 976) (a := 8) (b := 8)
    t976 t984)) (join (p := cell) (o := 992) (a := 16) (b := 16)
    (join (p := cell) (o := 992) (a := 8) (b := 8)
    t992 t1000) (join (p := cell) (o := 1008) (a := 8) (b := 8)
    t1008 t1016))))

end DeletionCapacity.Upper.BelowFifth
