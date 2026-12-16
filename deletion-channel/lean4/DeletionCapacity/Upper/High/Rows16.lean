import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1024 : ∀ j : Fin 4, cell (1024 + j.val) :=
  tile sound 1024 4 (by decide +kernel)
private theorem tile1028 : ∀ j : Fin 4, cell (1028 + j.val) :=
  tile sound 1028 4 (by decide +kernel)
private theorem tile1032 : ∀ j : Fin 4, cell (1032 + j.val) :=
  tile sound 1032 4 (by decide +kernel)
private theorem tile1036 : ∀ j : Fin 4, cell (1036 + j.val) :=
  tile sound 1036 4 (by decide +kernel)
private theorem tile1040 : ∀ j : Fin 4, cell (1040 + j.val) :=
  tile sound 1040 4 (by decide +kernel)
private theorem tile1044 : ∀ j : Fin 4, cell (1044 + j.val) :=
  tile sound 1044 4 (by decide +kernel)
private theorem tile1048 : ∀ j : Fin 4, cell (1048 + j.val) :=
  tile sound 1048 4 (by decide +kernel)
private theorem tile1052 : ∀ j : Fin 4, cell (1052 + j.val) :=
  tile sound 1052 4 (by decide +kernel)
private theorem tile1056 : ∀ j : Fin 4, cell (1056 + j.val) :=
  tile sound 1056 4 (by decide +kernel)
private theorem tile1060 : ∀ j : Fin 4, cell (1060 + j.val) :=
  tile sound 1060 4 (by decide +kernel)
private theorem tile1064 : ∀ j : Fin 4, cell (1064 + j.val) :=
  tile sound 1064 4 (by decide +kernel)
private theorem tile1068 : ∀ j : Fin 4, cell (1068 + j.val) :=
  tile sound 1068 4 (by decide +kernel)
private theorem tile1072 : ∀ j : Fin 4, cell (1072 + j.val) :=
  tile sound 1072 4 (by decide +kernel)
private theorem tile1076 : ∀ j : Fin 4, cell (1076 + j.val) :=
  tile sound 1076 4 (by decide +kernel)
private theorem tile1080 : ∀ j : Fin 4, cell (1080 + j.val) :=
  tile sound 1080 4 (by decide +kernel)
private theorem tile1084 : ∀ j : Fin 4, cell (1084 + j.val) :=
  tile sound 1084 4 (by decide +kernel)

theorem block1024 : ∀ j : Fin 64, cell (1024 + j.val) :=
  (join (p := cell) (o := 1024) (a := 32) (b := 32)
    (join (p := cell) (o := 1024) (a := 16) (b := 16)
    (join (p := cell) (o := 1024) (a := 8) (b := 8)
    (join (p := cell) (o := 1024) (a := 4) (b := 4)
    tile1024 tile1028) (join (p := cell) (o := 1032) (a := 4) (b := 4)
    tile1032 tile1036)) (join (p := cell) (o := 1040) (a := 8) (b := 8)
    (join (p := cell) (o := 1040) (a := 4) (b := 4)
    tile1040 tile1044) (join (p := cell) (o := 1048) (a := 4) (b := 4)
    tile1048 tile1052))) (join (p := cell) (o := 1056) (a := 16) (b := 16)
    (join (p := cell) (o := 1056) (a := 8) (b := 8)
    (join (p := cell) (o := 1056) (a := 4) (b := 4)
    tile1056 tile1060) (join (p := cell) (o := 1064) (a := 4) (b := 4)
    tile1064 tile1068)) (join (p := cell) (o := 1072) (a := 8) (b := 8)
    (join (p := cell) (o := 1072) (a := 4) (b := 4)
    tile1072 tile1076) (join (p := cell) (o := 1080) (a := 4) (b := 4)
    tile1080 tile1084))))

end DeletionCapacity.Upper.High
