import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4864 : ∀ j : Fin 8, cell (4864+j.val) :=
  tile wide_sound 4864 8 (by decide +kernel)
private theorem t4872 : ∀ j : Fin 8, cell (4872+j.val) :=
  tile wide_sound 4872 8 (by decide +kernel)
private theorem t4880 : ∀ j : Fin 8, cell (4880+j.val) :=
  tile wide_sound 4880 8 (by decide +kernel)
private theorem t4888 : ∀ j : Fin 8, cell (4888+j.val) :=
  tile wide_sound 4888 8 (by decide +kernel)
private theorem t4896 : ∀ j : Fin 8, cell (4896+j.val) :=
  tile wide_sound 4896 8 (by decide +kernel)
private theorem t4904 : ∀ j : Fin 8, cell (4904+j.val) :=
  tile wide_sound 4904 8 (by decide +kernel)
private theorem t4912 : ∀ j : Fin 8, cell (4912+j.val) :=
  tile wide_sound 4912 8 (by decide +kernel)
private theorem t4920 : ∀ j : Fin 8, cell (4920+j.val) :=
  tile wide_sound 4920 8 (by decide +kernel)
private theorem t4928 : ∀ j : Fin 8, cell (4928+j.val) :=
  tile wide_sound 4928 8 (by decide +kernel)
private theorem t4936 : ∀ j : Fin 8, cell (4936+j.val) :=
  tile wide_sound 4936 8 (by decide +kernel)
private theorem t4944 : ∀ j : Fin 8, cell (4944+j.val) :=
  tile wide_sound 4944 8 (by decide +kernel)
private theorem t4952 : ∀ j : Fin 8, cell (4952+j.val) :=
  tile wide_sound 4952 8 (by decide +kernel)
private theorem t4960 : ∀ j : Fin 8, cell (4960+j.val) :=
  tile wide_sound 4960 8 (by decide +kernel)
private theorem t4968 : ∀ j : Fin 8, cell (4968+j.val) :=
  tile wide_sound 4968 8 (by decide +kernel)
private theorem t4976 : ∀ j : Fin 8, cell (4976+j.val) :=
  tile wide_sound 4976 8 (by decide +kernel)
private theorem t4984 : ∀ j : Fin 8, cell (4984+j.val) :=
  tile wide_sound 4984 8 (by decide +kernel)

theorem rows4864 : ∀ j : Fin 128, cell (4864+j.val) :=
  (join (p := cell) (o := 4864) (a := 64) (b := 64)
    (join (p := cell) (o := 4864) (a := 32) (b := 32)
    (join (p := cell) (o := 4864) (a := 16) (b := 16)
    (join (p := cell) (o := 4864) (a := 8) (b := 8)
    t4864 t4872) (join (p := cell) (o := 4880) (a := 8) (b := 8)
    t4880 t4888)) (join (p := cell) (o := 4896) (a := 16) (b := 16)
    (join (p := cell) (o := 4896) (a := 8) (b := 8)
    t4896 t4904) (join (p := cell) (o := 4912) (a := 8) (b := 8)
    t4912 t4920))) (join (p := cell) (o := 4928) (a := 32) (b := 32)
    (join (p := cell) (o := 4928) (a := 16) (b := 16)
    (join (p := cell) (o := 4928) (a := 8) (b := 8)
    t4928 t4936) (join (p := cell) (o := 4944) (a := 8) (b := 8)
    t4944 t4952)) (join (p := cell) (o := 4960) (a := 16) (b := 16)
    (join (p := cell) (o := 4960) (a := 8) (b := 8)
    t4960 t4968) (join (p := cell) (o := 4976) (a := 8) (b := 8)
    t4976 t4984))))

end DeletionCapacity.Upper.BelowFifth
