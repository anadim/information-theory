import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t2944 : ∀ j : Fin 8, cell (2944+j.val) :=
  tile wide_sound 2944 8 (by decide +kernel)
private theorem t2952 : ∀ j : Fin 8, cell (2952+j.val) :=
  tile wide_sound 2952 8 (by decide +kernel)
private theorem t2960 : ∀ j : Fin 8, cell (2960+j.val) :=
  tile wide_sound 2960 8 (by decide +kernel)
private theorem t2968 : ∀ j : Fin 8, cell (2968+j.val) :=
  tile wide_sound 2968 8 (by decide +kernel)
private theorem t2976 : ∀ j : Fin 8, cell (2976+j.val) :=
  tile wide_sound 2976 8 (by decide +kernel)
private theorem t2984 : ∀ j : Fin 8, cell (2984+j.val) :=
  tile wide_sound 2984 8 (by decide +kernel)
private theorem t2992 : ∀ j : Fin 8, cell (2992+j.val) :=
  tile wide_sound 2992 8 (by decide +kernel)
private theorem t3000 : ∀ j : Fin 8, cell (3000+j.val) :=
  tile wide_sound 3000 8 (by decide +kernel)
private theorem t3008 : ∀ j : Fin 8, cell (3008+j.val) :=
  tile wide_sound 3008 8 (by decide +kernel)
private theorem t3016 : ∀ j : Fin 8, cell (3016+j.val) :=
  tile wide_sound 3016 8 (by decide +kernel)
private theorem t3024 : ∀ j : Fin 8, cell (3024+j.val) :=
  tile wide_sound 3024 8 (by decide +kernel)
private theorem t3032 : ∀ j : Fin 8, cell (3032+j.val) :=
  tile wide_sound 3032 8 (by decide +kernel)
private theorem t3040 : ∀ j : Fin 8, cell (3040+j.val) :=
  tile wide_sound 3040 8 (by decide +kernel)
private theorem t3048 : ∀ j : Fin 8, cell (3048+j.val) :=
  tile wide_sound 3048 8 (by decide +kernel)
private theorem t3056 : ∀ j : Fin 8, cell (3056+j.val) :=
  tile wide_sound 3056 8 (by decide +kernel)
private theorem t3064 : ∀ j : Fin 8, cell (3064+j.val) :=
  tile wide_sound 3064 8 (by decide +kernel)

theorem rows2944 : ∀ j : Fin 128, cell (2944+j.val) :=
  (join (p := cell) (o := 2944) (a := 64) (b := 64)
    (join (p := cell) (o := 2944) (a := 32) (b := 32)
    (join (p := cell) (o := 2944) (a := 16) (b := 16)
    (join (p := cell) (o := 2944) (a := 8) (b := 8)
    t2944 t2952) (join (p := cell) (o := 2960) (a := 8) (b := 8)
    t2960 t2968)) (join (p := cell) (o := 2976) (a := 16) (b := 16)
    (join (p := cell) (o := 2976) (a := 8) (b := 8)
    t2976 t2984) (join (p := cell) (o := 2992) (a := 8) (b := 8)
    t2992 t3000))) (join (p := cell) (o := 3008) (a := 32) (b := 32)
    (join (p := cell) (o := 3008) (a := 16) (b := 16)
    (join (p := cell) (o := 3008) (a := 8) (b := 8)
    t3008 t3016) (join (p := cell) (o := 3024) (a := 8) (b := 8)
    t3024 t3032)) (join (p := cell) (o := 3040) (a := 16) (b := 16)
    (join (p := cell) (o := 3040) (a := 8) (b := 8)
    t3040 t3048) (join (p := cell) (o := 3056) (a := 8) (b := 8)
    t3056 t3064))))

end DeletionCapacity.Upper.BelowFifth
