import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3136 : ∀ j : Fin 4, cell (3136 + j.val) :=
  tile sound 3136 4 (by decide +kernel)
private theorem tile3140 : ∀ j : Fin 4, cell (3140 + j.val) :=
  tile sound 3140 4 (by decide +kernel)
private theorem tile3144 : ∀ j : Fin 4, cell (3144 + j.val) :=
  tile sound 3144 4 (by decide +kernel)
private theorem tile3148 : ∀ j : Fin 4, cell (3148 + j.val) :=
  tile sound 3148 4 (by decide +kernel)
private theorem tile3152 : ∀ j : Fin 4, cell (3152 + j.val) :=
  tile sound 3152 4 (by decide +kernel)
private theorem tile3156 : ∀ j : Fin 4, cell (3156 + j.val) :=
  tile sound 3156 4 (by decide +kernel)
private theorem tile3160 : ∀ j : Fin 4, cell (3160 + j.val) :=
  tile sound 3160 4 (by decide +kernel)
private theorem tile3164 : ∀ j : Fin 4, cell (3164 + j.val) :=
  tile sound 3164 4 (by decide +kernel)
private theorem tile3168 : ∀ j : Fin 4, cell (3168 + j.val) :=
  tile sound 3168 4 (by decide +kernel)
private theorem tile3172 : ∀ j : Fin 4, cell (3172 + j.val) :=
  tile sound 3172 4 (by decide +kernel)
private theorem tile3176 : ∀ j : Fin 4, cell (3176 + j.val) :=
  tile sound 3176 4 (by decide +kernel)
private theorem tile3180 : ∀ j : Fin 4, cell (3180 + j.val) :=
  tile sound 3180 4 (by decide +kernel)
private theorem tile3184 : ∀ j : Fin 4, cell (3184 + j.val) :=
  tile sound 3184 4 (by decide +kernel)
private theorem tile3188 : ∀ j : Fin 4, cell (3188 + j.val) :=
  tile sound 3188 4 (by decide +kernel)
private theorem tile3192 : ∀ j : Fin 4, cell (3192 + j.val) :=
  tile sound 3192 4 (by decide +kernel)
private theorem tile3196 : ∀ j : Fin 4, cell (3196 + j.val) :=
  tile sound 3196 4 (by decide +kernel)

theorem block3136 : ∀ j : Fin 64, cell (3136 + j.val) :=
  (join (p := cell) (o := 3136) (a := 32) (b := 32)
    (join (p := cell) (o := 3136) (a := 16) (b := 16)
    (join (p := cell) (o := 3136) (a := 8) (b := 8)
    (join (p := cell) (o := 3136) (a := 4) (b := 4)
    tile3136 tile3140) (join (p := cell) (o := 3144) (a := 4) (b := 4)
    tile3144 tile3148)) (join (p := cell) (o := 3152) (a := 8) (b := 8)
    (join (p := cell) (o := 3152) (a := 4) (b := 4)
    tile3152 tile3156) (join (p := cell) (o := 3160) (a := 4) (b := 4)
    tile3160 tile3164))) (join (p := cell) (o := 3168) (a := 16) (b := 16)
    (join (p := cell) (o := 3168) (a := 8) (b := 8)
    (join (p := cell) (o := 3168) (a := 4) (b := 4)
    tile3168 tile3172) (join (p := cell) (o := 3176) (a := 4) (b := 4)
    tile3176 tile3180)) (join (p := cell) (o := 3184) (a := 8) (b := 8)
    (join (p := cell) (o := 3184) (a := 4) (b := 4)
    tile3184 tile3188) (join (p := cell) (o := 3192) (a := 4) (b := 4)
    tile3192 tile3196))))

end DeletionCapacity.Upper.High
