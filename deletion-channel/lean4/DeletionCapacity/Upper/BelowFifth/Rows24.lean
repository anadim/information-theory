import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3072 : ∀ j : Fin 8, cell (3072+j.val) :=
  tile wide_sound 3072 8 (by decide +kernel)
private theorem t3080 : ∀ j : Fin 8, cell (3080+j.val) :=
  tile wide_sound 3080 8 (by decide +kernel)
private theorem t3088 : ∀ j : Fin 8, cell (3088+j.val) :=
  tile wide_sound 3088 8 (by decide +kernel)
private theorem t3096 : ∀ j : Fin 8, cell (3096+j.val) :=
  tile wide_sound 3096 8 (by decide +kernel)
private theorem t3104 : ∀ j : Fin 8, cell (3104+j.val) :=
  tile wide_sound 3104 8 (by decide +kernel)
private theorem t3112 : ∀ j : Fin 8, cell (3112+j.val) :=
  tile wide_sound 3112 8 (by decide +kernel)
private theorem t3120 : ∀ j : Fin 8, cell (3120+j.val) :=
  tile wide_sound 3120 8 (by decide +kernel)
private theorem t3128 : ∀ j : Fin 8, cell (3128+j.val) :=
  tile wide_sound 3128 8 (by decide +kernel)
private theorem t3136 : ∀ j : Fin 8, cell (3136+j.val) :=
  tile wide_sound 3136 8 (by decide +kernel)
private theorem t3144 : ∀ j : Fin 8, cell (3144+j.val) :=
  tile wide_sound 3144 8 (by decide +kernel)
private theorem t3152 : ∀ j : Fin 8, cell (3152+j.val) :=
  tile wide_sound 3152 8 (by decide +kernel)
private theorem t3160 : ∀ j : Fin 8, cell (3160+j.val) :=
  tile wide_sound 3160 8 (by decide +kernel)
private theorem t3168 : ∀ j : Fin 8, cell (3168+j.val) :=
  tile wide_sound 3168 8 (by decide +kernel)
private theorem t3176 : ∀ j : Fin 8, cell (3176+j.val) :=
  tile wide_sound 3176 8 (by decide +kernel)
private theorem t3184 : ∀ j : Fin 8, cell (3184+j.val) :=
  tile wide_sound 3184 8 (by decide +kernel)
private theorem t3192 : ∀ j : Fin 8, cell (3192+j.val) :=
  tile wide_sound 3192 8 (by decide +kernel)

theorem rows3072 : ∀ j : Fin 128, cell (3072+j.val) :=
  (join (p := cell) (o := 3072) (a := 64) (b := 64)
    (join (p := cell) (o := 3072) (a := 32) (b := 32)
    (join (p := cell) (o := 3072) (a := 16) (b := 16)
    (join (p := cell) (o := 3072) (a := 8) (b := 8)
    t3072 t3080) (join (p := cell) (o := 3088) (a := 8) (b := 8)
    t3088 t3096)) (join (p := cell) (o := 3104) (a := 16) (b := 16)
    (join (p := cell) (o := 3104) (a := 8) (b := 8)
    t3104 t3112) (join (p := cell) (o := 3120) (a := 8) (b := 8)
    t3120 t3128))) (join (p := cell) (o := 3136) (a := 32) (b := 32)
    (join (p := cell) (o := 3136) (a := 16) (b := 16)
    (join (p := cell) (o := 3136) (a := 8) (b := 8)
    t3136 t3144) (join (p := cell) (o := 3152) (a := 8) (b := 8)
    t3152 t3160)) (join (p := cell) (o := 3168) (a := 16) (b := 16)
    (join (p := cell) (o := 3168) (a := 8) (b := 8)
    t3168 t3176) (join (p := cell) (o := 3184) (a := 8) (b := 8)
    t3184 t3192))))

end DeletionCapacity.Upper.BelowFifth
