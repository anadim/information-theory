import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3136 : ∀ j : Fin 4, cell (3136+j.val) :=
  tile sound 3136 4 (by decide +kernel)
private theorem t3140 : ∀ j : Fin 4, cell (3140+j.val) :=
  tile sound 3140 4 (by decide +kernel)
private theorem t3144 : ∀ j : Fin 4, cell (3144+j.val) :=
  tile sound 3144 4 (by decide +kernel)
private theorem t3148 : ∀ j : Fin 4, cell (3148+j.val) :=
  tile sound 3148 4 (by decide +kernel)
private theorem t3152 : ∀ j : Fin 4, cell (3152+j.val) :=
  tile sound 3152 4 (by decide +kernel)
private theorem t3156 : ∀ j : Fin 4, cell (3156+j.val) :=
  tile sound 3156 4 (by decide +kernel)
private theorem t3160 : ∀ j : Fin 4, cell (3160+j.val) :=
  tile sound 3160 4 (by decide +kernel)
private theorem t3164 : ∀ j : Fin 4, cell (3164+j.val) :=
  tile sound 3164 4 (by decide +kernel)
private theorem t3168 : ∀ j : Fin 4, cell (3168+j.val) :=
  tile sound 3168 4 (by decide +kernel)
private theorem t3172 : ∀ j : Fin 4, cell (3172+j.val) :=
  tile sound 3172 4 (by decide +kernel)
private theorem t3176 : ∀ j : Fin 4, cell (3176+j.val) :=
  tile sound 3176 4 (by decide +kernel)
private theorem t3180 : ∀ j : Fin 4, cell (3180+j.val) :=
  tile sound 3180 4 (by decide +kernel)
private theorem t3184 : ∀ j : Fin 4, cell (3184+j.val) :=
  tile sound 3184 4 (by decide +kernel)
private theorem t3188 : ∀ j : Fin 4, cell (3188+j.val) :=
  tile sound 3188 4 (by decide +kernel)
private theorem t3192 : ∀ j : Fin 4, cell (3192+j.val) :=
  tile sound 3192 4 (by decide +kernel)
private theorem t3196 : ∀ j : Fin 4, cell (3196+j.val) :=
  tile sound 3196 4 (by decide +kernel)

theorem rows3136 : ∀ j : Fin 64, cell (3136+j.val) :=
  (join (p := cell) (o := 3136) (a := 32) (b := 32)
    (join (p := cell) (o := 3136) (a := 16) (b := 16)
    (join (p := cell) (o := 3136) (a := 8) (b := 8)
    (join (p := cell) (o := 3136) (a := 4) (b := 4)
    t3136 t3140) (join (p := cell) (o := 3144) (a := 4) (b := 4)
    t3144 t3148)) (join (p := cell) (o := 3152) (a := 8) (b := 8)
    (join (p := cell) (o := 3152) (a := 4) (b := 4)
    t3152 t3156) (join (p := cell) (o := 3160) (a := 4) (b := 4)
    t3160 t3164))) (join (p := cell) (o := 3168) (a := 16) (b := 16)
    (join (p := cell) (o := 3168) (a := 8) (b := 8)
    (join (p := cell) (o := 3168) (a := 4) (b := 4)
    t3168 t3172) (join (p := cell) (o := 3176) (a := 4) (b := 4)
    t3176 t3180)) (join (p := cell) (o := 3184) (a := 8) (b := 8)
    (join (p := cell) (o := 3184) (a := 4) (b := 4)
    t3184 t3188) (join (p := cell) (o := 3192) (a := 4) (b := 4)
    t3192 t3196))))

end DeletionCapacity.Upper.SmallDSharp10
