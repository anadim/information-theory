import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1152 : ∀ j : Fin 4, cell (1152 + j.val) :=
  tile sound 1152 4 (by decide +kernel)
private theorem tile1156 : ∀ j : Fin 4, cell (1156 + j.val) :=
  tile sound 1156 4 (by decide +kernel)
private theorem tile1160 : ∀ j : Fin 4, cell (1160 + j.val) :=
  tile sound 1160 4 (by decide +kernel)
private theorem tile1164 : ∀ j : Fin 4, cell (1164 + j.val) :=
  tile sound 1164 4 (by decide +kernel)
private theorem tile1168 : ∀ j : Fin 4, cell (1168 + j.val) :=
  tile sound 1168 4 (by decide +kernel)
private theorem tile1172 : ∀ j : Fin 4, cell (1172 + j.val) :=
  tile sound 1172 4 (by decide +kernel)
private theorem tile1176 : ∀ j : Fin 4, cell (1176 + j.val) :=
  tile sound 1176 4 (by decide +kernel)
private theorem tile1180 : ∀ j : Fin 4, cell (1180 + j.val) :=
  tile sound 1180 4 (by decide +kernel)
private theorem tile1184 : ∀ j : Fin 4, cell (1184 + j.val) :=
  tile sound 1184 4 (by decide +kernel)
private theorem tile1188 : ∀ j : Fin 4, cell (1188 + j.val) :=
  tile sound 1188 4 (by decide +kernel)
private theorem tile1192 : ∀ j : Fin 4, cell (1192 + j.val) :=
  tile sound 1192 4 (by decide +kernel)
private theorem tile1196 : ∀ j : Fin 4, cell (1196 + j.val) :=
  tile sound 1196 4 (by decide +kernel)
private theorem tile1200 : ∀ j : Fin 4, cell (1200 + j.val) :=
  tile sound 1200 4 (by decide +kernel)
private theorem tile1204 : ∀ j : Fin 4, cell (1204 + j.val) :=
  tile sound 1204 4 (by decide +kernel)
private theorem tile1208 : ∀ j : Fin 4, cell (1208 + j.val) :=
  tile sound 1208 4 (by decide +kernel)
private theorem tile1212 : ∀ j : Fin 4, cell (1212 + j.val) :=
  tile sound 1212 4 (by decide +kernel)

theorem block1152 : ∀ j : Fin 64, cell (1152 + j.val) :=
  (join (p := cell) (o := 1152) (a := 32) (b := 32)
    (join (p := cell) (o := 1152) (a := 16) (b := 16)
    (join (p := cell) (o := 1152) (a := 8) (b := 8)
    (join (p := cell) (o := 1152) (a := 4) (b := 4)
    tile1152 tile1156) (join (p := cell) (o := 1160) (a := 4) (b := 4)
    tile1160 tile1164)) (join (p := cell) (o := 1168) (a := 8) (b := 8)
    (join (p := cell) (o := 1168) (a := 4) (b := 4)
    tile1168 tile1172) (join (p := cell) (o := 1176) (a := 4) (b := 4)
    tile1176 tile1180))) (join (p := cell) (o := 1184) (a := 16) (b := 16)
    (join (p := cell) (o := 1184) (a := 8) (b := 8)
    (join (p := cell) (o := 1184) (a := 4) (b := 4)
    tile1184 tile1188) (join (p := cell) (o := 1192) (a := 4) (b := 4)
    tile1192 tile1196)) (join (p := cell) (o := 1200) (a := 8) (b := 8)
    (join (p := cell) (o := 1200) (a := 4) (b := 4)
    tile1200 tile1204) (join (p := cell) (o := 1208) (a := 4) (b := 4)
    tile1208 tile1212))))

end DeletionCapacity.Upper.High
