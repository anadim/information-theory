import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1024 : ∀ j : Fin 4, cell (1024+j.val) :=
  tile sound 1024 4 (by decide +kernel)
private theorem t1028 : ∀ j : Fin 4, cell (1028+j.val) :=
  tile sound 1028 4 (by decide +kernel)
private theorem t1032 : ∀ j : Fin 4, cell (1032+j.val) :=
  tile sound 1032 4 (by decide +kernel)
private theorem t1036 : ∀ j : Fin 4, cell (1036+j.val) :=
  tile sound 1036 4 (by decide +kernel)
private theorem t1040 : ∀ j : Fin 4, cell (1040+j.val) :=
  tile sound 1040 4 (by decide +kernel)
private theorem t1044 : ∀ j : Fin 4, cell (1044+j.val) :=
  tile sound 1044 4 (by decide +kernel)
private theorem t1048 : ∀ j : Fin 4, cell (1048+j.val) :=
  tile sound 1048 4 (by decide +kernel)
private theorem t1052 : ∀ j : Fin 4, cell (1052+j.val) :=
  tile sound 1052 4 (by decide +kernel)
private theorem t1056 : ∀ j : Fin 4, cell (1056+j.val) :=
  tile sound 1056 4 (by decide +kernel)
private theorem t1060 : ∀ j : Fin 4, cell (1060+j.val) :=
  tile sound 1060 4 (by decide +kernel)
private theorem t1064 : ∀ j : Fin 4, cell (1064+j.val) :=
  tile sound 1064 4 (by decide +kernel)
private theorem t1068 : ∀ j : Fin 4, cell (1068+j.val) :=
  tile sound 1068 4 (by decide +kernel)
private theorem t1072 : ∀ j : Fin 4, cell (1072+j.val) :=
  tile sound 1072 4 (by decide +kernel)
private theorem t1076 : ∀ j : Fin 4, cell (1076+j.val) :=
  tile sound 1076 4 (by decide +kernel)
private theorem t1080 : ∀ j : Fin 4, cell (1080+j.val) :=
  tile sound 1080 4 (by decide +kernel)
private theorem t1084 : ∀ j : Fin 4, cell (1084+j.val) :=
  tile sound 1084 4 (by decide +kernel)

theorem rows1024 : ∀ j : Fin 64, cell (1024+j.val) :=
  (join (p := cell) (o := 1024) (a := 32) (b := 32)
    (join (p := cell) (o := 1024) (a := 16) (b := 16)
    (join (p := cell) (o := 1024) (a := 8) (b := 8)
    (join (p := cell) (o := 1024) (a := 4) (b := 4)
    t1024 t1028) (join (p := cell) (o := 1032) (a := 4) (b := 4)
    t1032 t1036)) (join (p := cell) (o := 1040) (a := 8) (b := 8)
    (join (p := cell) (o := 1040) (a := 4) (b := 4)
    t1040 t1044) (join (p := cell) (o := 1048) (a := 4) (b := 4)
    t1048 t1052))) (join (p := cell) (o := 1056) (a := 16) (b := 16)
    (join (p := cell) (o := 1056) (a := 8) (b := 8)
    (join (p := cell) (o := 1056) (a := 4) (b := 4)
    t1056 t1060) (join (p := cell) (o := 1064) (a := 4) (b := 4)
    t1064 t1068)) (join (p := cell) (o := 1072) (a := 8) (b := 8)
    (join (p := cell) (o := 1072) (a := 4) (b := 4)
    t1072 t1076) (join (p := cell) (o := 1080) (a := 4) (b := 4)
    t1080 t1084))))

end DeletionCapacity.Upper.SmallDSharp05
