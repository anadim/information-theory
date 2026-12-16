import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4992 : ∀ j : Fin 8, cell (4992+j.val) :=
  tile wide_sound 4992 8 (by decide +kernel)
private theorem t5000 : ∀ j : Fin 8, cell (5000+j.val) :=
  tile wide_sound 5000 8 (by decide +kernel)
private theorem t5008 : ∀ j : Fin 8, cell (5008+j.val) :=
  tile wide_sound 5008 8 (by decide +kernel)
private theorem t5016 : ∀ j : Fin 8, cell (5016+j.val) :=
  tile wide_sound 5016 8 (by decide +kernel)
private theorem t5024 : ∀ j : Fin 8, cell (5024+j.val) :=
  tile wide_sound 5024 8 (by decide +kernel)
private theorem t5032 : ∀ j : Fin 8, cell (5032+j.val) :=
  tile wide_sound 5032 8 (by decide +kernel)
private theorem t5040 : ∀ j : Fin 8, cell (5040+j.val) :=
  tile wide_sound 5040 8 (by decide +kernel)
private theorem t5048 : ∀ j : Fin 8, cell (5048+j.val) :=
  tile wide_sound 5048 8 (by decide +kernel)
private theorem t5056 : ∀ j : Fin 8, cell (5056+j.val) :=
  tile wide_sound 5056 8 (by decide +kernel)
private theorem t5064 : ∀ j : Fin 8, cell (5064+j.val) :=
  tile wide_sound 5064 8 (by decide +kernel)
private theorem t5072 : ∀ j : Fin 8, cell (5072+j.val) :=
  tile wide_sound 5072 8 (by decide +kernel)
private theorem t5080 : ∀ j : Fin 8, cell (5080+j.val) :=
  tile wide_sound 5080 8 (by decide +kernel)
private theorem t5088 : ∀ j : Fin 8, cell (5088+j.val) :=
  tile wide_sound 5088 8 (by decide +kernel)
private theorem t5096 : ∀ j : Fin 8, cell (5096+j.val) :=
  tile wide_sound 5096 8 (by decide +kernel)
private theorem t5104 : ∀ j : Fin 8, cell (5104+j.val) :=
  tile wide_sound 5104 8 (by decide +kernel)
private theorem t5112 : ∀ j : Fin 8, cell (5112+j.val) :=
  tile wide_sound 5112 8 (by decide +kernel)

theorem rows4992 : ∀ j : Fin 128, cell (4992+j.val) :=
  (join (p := cell) (o := 4992) (a := 64) (b := 64)
    (join (p := cell) (o := 4992) (a := 32) (b := 32)
    (join (p := cell) (o := 4992) (a := 16) (b := 16)
    (join (p := cell) (o := 4992) (a := 8) (b := 8)
    t4992 t5000) (join (p := cell) (o := 5008) (a := 8) (b := 8)
    t5008 t5016)) (join (p := cell) (o := 5024) (a := 16) (b := 16)
    (join (p := cell) (o := 5024) (a := 8) (b := 8)
    t5024 t5032) (join (p := cell) (o := 5040) (a := 8) (b := 8)
    t5040 t5048))) (join (p := cell) (o := 5056) (a := 32) (b := 32)
    (join (p := cell) (o := 5056) (a := 16) (b := 16)
    (join (p := cell) (o := 5056) (a := 8) (b := 8)
    t5056 t5064) (join (p := cell) (o := 5072) (a := 8) (b := 8)
    t5072 t5080)) (join (p := cell) (o := 5088) (a := 16) (b := 16)
    (join (p := cell) (o := 5088) (a := 8) (b := 8)
    t5088 t5096) (join (p := cell) (o := 5104) (a := 8) (b := 8)
    t5104 t5112))))

end DeletionCapacity.Upper.BelowFifth
