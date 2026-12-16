import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile192 : ∀ j : Fin 4, cell (192 + j.val) :=
  tile sound 192 4 (by decide +kernel)
private theorem tile196 : ∀ j : Fin 4, cell (196 + j.val) :=
  tile sound 196 4 (by decide +kernel)
private theorem tile200 : ∀ j : Fin 4, cell (200 + j.val) :=
  tile sound 200 4 (by decide +kernel)
private theorem tile204 : ∀ j : Fin 4, cell (204 + j.val) :=
  tile sound 204 4 (by decide +kernel)
private theorem tile208 : ∀ j : Fin 4, cell (208 + j.val) :=
  tile sound 208 4 (by decide +kernel)
private theorem tile212 : ∀ j : Fin 4, cell (212 + j.val) :=
  tile sound 212 4 (by decide +kernel)
private theorem tile216 : ∀ j : Fin 4, cell (216 + j.val) :=
  tile sound 216 4 (by decide +kernel)
private theorem tile220 : ∀ j : Fin 4, cell (220 + j.val) :=
  tile sound 220 4 (by decide +kernel)
private theorem tile224 : ∀ j : Fin 4, cell (224 + j.val) :=
  tile sound 224 4 (by decide +kernel)
private theorem tile228 : ∀ j : Fin 4, cell (228 + j.val) :=
  tile sound 228 4 (by decide +kernel)
private theorem tile232 : ∀ j : Fin 4, cell (232 + j.val) :=
  tile sound 232 4 (by decide +kernel)
private theorem tile236 : ∀ j : Fin 4, cell (236 + j.val) :=
  tile sound 236 4 (by decide +kernel)
private theorem tile240 : ∀ j : Fin 4, cell (240 + j.val) :=
  tile sound 240 4 (by decide +kernel)
private theorem tile244 : ∀ j : Fin 4, cell (244 + j.val) :=
  tile sound 244 4 (by decide +kernel)
private theorem tile248 : ∀ j : Fin 4, cell (248 + j.val) :=
  tile sound 248 4 (by decide +kernel)
private theorem tile252 : ∀ j : Fin 4, cell (252 + j.val) :=
  tile sound 252 4 (by decide +kernel)

theorem block192 : ∀ j : Fin 64, cell (192 + j.val) :=
  (join (p := cell) (o := 192) (a := 32) (b := 32)
    (join (p := cell) (o := 192) (a := 16) (b := 16)
    (join (p := cell) (o := 192) (a := 8) (b := 8)
    (join (p := cell) (o := 192) (a := 4) (b := 4)
    tile192 tile196) (join (p := cell) (o := 200) (a := 4) (b := 4)
    tile200 tile204)) (join (p := cell) (o := 208) (a := 8) (b := 8)
    (join (p := cell) (o := 208) (a := 4) (b := 4)
    tile208 tile212) (join (p := cell) (o := 216) (a := 4) (b := 4)
    tile216 tile220))) (join (p := cell) (o := 224) (a := 16) (b := 16)
    (join (p := cell) (o := 224) (a := 8) (b := 8)
    (join (p := cell) (o := 224) (a := 4) (b := 4)
    tile224 tile228) (join (p := cell) (o := 232) (a := 4) (b := 4)
    tile232 tile236)) (join (p := cell) (o := 240) (a := 8) (b := 8)
    (join (p := cell) (o := 240) (a := 4) (b := 4)
    tile240 tile244) (join (p := cell) (o := 248) (a := 4) (b := 4)
    tile248 tile252))))

end DeletionCapacity.Upper.High
