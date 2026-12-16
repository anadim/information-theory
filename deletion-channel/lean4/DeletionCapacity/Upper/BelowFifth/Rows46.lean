import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5888 : ∀ j : Fin 8, cell (5888+j.val) :=
  tile wide_sound 5888 8 (by decide +kernel)
private theorem t5896 : ∀ j : Fin 8, cell (5896+j.val) :=
  tile wide_sound 5896 8 (by decide +kernel)
private theorem t5904 : ∀ j : Fin 8, cell (5904+j.val) :=
  tile wide_sound 5904 8 (by decide +kernel)
private theorem t5912 : ∀ j : Fin 8, cell (5912+j.val) :=
  tile wide_sound 5912 8 (by decide +kernel)
private theorem t5920 : ∀ j : Fin 8, cell (5920+j.val) :=
  tile wide_sound 5920 8 (by decide +kernel)
private theorem t5928 : ∀ j : Fin 8, cell (5928+j.val) :=
  tile wide_sound 5928 8 (by decide +kernel)
private theorem t5936 : ∀ j : Fin 8, cell (5936+j.val) :=
  tile wide_sound 5936 8 (by decide +kernel)
private theorem t5944 : ∀ j : Fin 8, cell (5944+j.val) :=
  tile wide_sound 5944 8 (by decide +kernel)
private theorem t5952 : ∀ j : Fin 8, cell (5952+j.val) :=
  tile wide_sound 5952 8 (by decide +kernel)
private theorem t5960 : ∀ j : Fin 8, cell (5960+j.val) :=
  tile wide_sound 5960 8 (by decide +kernel)
private theorem t5968 : ∀ j : Fin 8, cell (5968+j.val) :=
  tile wide_sound 5968 8 (by decide +kernel)
private theorem t5976 : ∀ j : Fin 8, cell (5976+j.val) :=
  tile wide_sound 5976 8 (by decide +kernel)
private theorem t5984 : ∀ j : Fin 8, cell (5984+j.val) :=
  tile wide_sound 5984 8 (by decide +kernel)
private theorem t5992 : ∀ j : Fin 8, cell (5992+j.val) :=
  tile wide_sound 5992 8 (by decide +kernel)
private theorem t6000 : ∀ j : Fin 8, cell (6000+j.val) :=
  tile wide_sound 6000 8 (by decide +kernel)
private theorem t6008 : ∀ j : Fin 8, cell (6008+j.val) :=
  tile wide_sound 6008 8 (by decide +kernel)

theorem rows5888 : ∀ j : Fin 128, cell (5888+j.val) :=
  (join (p := cell) (o := 5888) (a := 64) (b := 64)
    (join (p := cell) (o := 5888) (a := 32) (b := 32)
    (join (p := cell) (o := 5888) (a := 16) (b := 16)
    (join (p := cell) (o := 5888) (a := 8) (b := 8)
    t5888 t5896) (join (p := cell) (o := 5904) (a := 8) (b := 8)
    t5904 t5912)) (join (p := cell) (o := 5920) (a := 16) (b := 16)
    (join (p := cell) (o := 5920) (a := 8) (b := 8)
    t5920 t5928) (join (p := cell) (o := 5936) (a := 8) (b := 8)
    t5936 t5944))) (join (p := cell) (o := 5952) (a := 32) (b := 32)
    (join (p := cell) (o := 5952) (a := 16) (b := 16)
    (join (p := cell) (o := 5952) (a := 8) (b := 8)
    t5952 t5960) (join (p := cell) (o := 5968) (a := 8) (b := 8)
    t5968 t5976)) (join (p := cell) (o := 5984) (a := 16) (b := 16)
    (join (p := cell) (o := 5984) (a := 8) (b := 8)
    t5984 t5992) (join (p := cell) (o := 6000) (a := 8) (b := 8)
    t6000 t6008))))

end DeletionCapacity.Upper.BelowFifth
