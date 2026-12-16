import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1024 : ∀ j : Fin 8, cell (1024+j.val) :=
  tile packed_sound 1024 8 (by decide +kernel)
private theorem t1032 : ∀ j : Fin 8, cell (1032+j.val) :=
  tile packed_sound 1032 8 (by decide +kernel)
private theorem t1040 : ∀ j : Fin 8, cell (1040+j.val) :=
  tile packed_sound 1040 8 (by decide +kernel)
private theorem t1048 : ∀ j : Fin 8, cell (1048+j.val) :=
  tile packed_sound 1048 8 (by decide +kernel)
private theorem t1056 : ∀ j : Fin 8, cell (1056+j.val) :=
  tile packed_sound 1056 8 (by decide +kernel)
private theorem t1064 : ∀ j : Fin 8, cell (1064+j.val) :=
  tile packed_sound 1064 8 (by decide +kernel)
private theorem t1072 : ∀ j : Fin 8, cell (1072+j.val) :=
  tile packed_sound 1072 8 (by decide +kernel)
private theorem t1080 : ∀ j : Fin 8, cell (1080+j.val) :=
  tile packed_sound 1080 8 (by decide +kernel)
private theorem t1088 : ∀ j : Fin 8, cell (1088+j.val) :=
  tile packed_sound 1088 8 (by decide +kernel)
private theorem t1096 : ∀ j : Fin 8, cell (1096+j.val) :=
  tile packed_sound 1096 8 (by decide +kernel)
private theorem t1104 : ∀ j : Fin 8, cell (1104+j.val) :=
  tile packed_sound 1104 8 (by decide +kernel)
private theorem t1112 : ∀ j : Fin 8, cell (1112+j.val) :=
  tile packed_sound 1112 8 (by decide +kernel)
private theorem t1120 : ∀ j : Fin 8, cell (1120+j.val) :=
  tile packed_sound 1120 8 (by decide +kernel)
private theorem t1128 : ∀ j : Fin 8, cell (1128+j.val) :=
  tile packed_sound 1128 8 (by decide +kernel)
private theorem t1136 : ∀ j : Fin 8, cell (1136+j.val) :=
  tile packed_sound 1136 8 (by decide +kernel)
private theorem t1144 : ∀ j : Fin 8, cell (1144+j.val) :=
  tile packed_sound 1144 8 (by decide +kernel)

theorem rows1024 : ∀ j : Fin 128, cell (1024+j.val) :=
  (join (p := cell) (o := 1024) (a := 64) (b := 64)
    (join (p := cell) (o := 1024) (a := 32) (b := 32)
    (join (p := cell) (o := 1024) (a := 16) (b := 16)
    (join (p := cell) (o := 1024) (a := 8) (b := 8)
    t1024 t1032) (join (p := cell) (o := 1040) (a := 8) (b := 8)
    t1040 t1048)) (join (p := cell) (o := 1056) (a := 16) (b := 16)
    (join (p := cell) (o := 1056) (a := 8) (b := 8)
    t1056 t1064) (join (p := cell) (o := 1072) (a := 8) (b := 8)
    t1072 t1080))) (join (p := cell) (o := 1088) (a := 32) (b := 32)
    (join (p := cell) (o := 1088) (a := 16) (b := 16)
    (join (p := cell) (o := 1088) (a := 8) (b := 8)
    t1088 t1096) (join (p := cell) (o := 1104) (a := 8) (b := 8)
    t1104 t1112)) (join (p := cell) (o := 1120) (a := 16) (b := 16)
    (join (p := cell) (o := 1120) (a := 8) (b := 8)
    t1120 t1128) (join (p := cell) (o := 1136) (a := 8) (b := 8)
    t1136 t1144))))

end DeletionCapacity.Upper.BelowFifth
