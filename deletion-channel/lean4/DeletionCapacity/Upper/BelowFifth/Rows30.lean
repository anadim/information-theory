import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3840 : ∀ j : Fin 8, cell (3840+j.val) :=
  tile wide_sound 3840 8 (by decide +kernel)
private theorem t3848 : ∀ j : Fin 8, cell (3848+j.val) :=
  tile wide_sound 3848 8 (by decide +kernel)
private theorem t3856 : ∀ j : Fin 8, cell (3856+j.val) :=
  tile wide_sound 3856 8 (by decide +kernel)
private theorem t3864 : ∀ j : Fin 8, cell (3864+j.val) :=
  tile wide_sound 3864 8 (by decide +kernel)
private theorem t3872 : ∀ j : Fin 8, cell (3872+j.val) :=
  tile wide_sound 3872 8 (by decide +kernel)
private theorem t3880 : ∀ j : Fin 8, cell (3880+j.val) :=
  tile wide_sound 3880 8 (by decide +kernel)
private theorem t3888 : ∀ j : Fin 8, cell (3888+j.val) :=
  tile wide_sound 3888 8 (by decide +kernel)
private theorem t3896 : ∀ j : Fin 8, cell (3896+j.val) :=
  tile wide_sound 3896 8 (by decide +kernel)
private theorem t3904 : ∀ j : Fin 8, cell (3904+j.val) :=
  tile wide_sound 3904 8 (by decide +kernel)
private theorem t3912 : ∀ j : Fin 8, cell (3912+j.val) :=
  tile wide_sound 3912 8 (by decide +kernel)
private theorem t3920 : ∀ j : Fin 8, cell (3920+j.val) :=
  tile wide_sound 3920 8 (by decide +kernel)
private theorem t3928 : ∀ j : Fin 8, cell (3928+j.val) :=
  tile wide_sound 3928 8 (by decide +kernel)
private theorem t3936 : ∀ j : Fin 8, cell (3936+j.val) :=
  tile wide_sound 3936 8 (by decide +kernel)
private theorem t3944 : ∀ j : Fin 8, cell (3944+j.val) :=
  tile wide_sound 3944 8 (by decide +kernel)
private theorem t3952 : ∀ j : Fin 8, cell (3952+j.val) :=
  tile wide_sound 3952 8 (by decide +kernel)
private theorem t3960 : ∀ j : Fin 8, cell (3960+j.val) :=
  tile wide_sound 3960 8 (by decide +kernel)

theorem rows3840 : ∀ j : Fin 128, cell (3840+j.val) :=
  (join (p := cell) (o := 3840) (a := 64) (b := 64)
    (join (p := cell) (o := 3840) (a := 32) (b := 32)
    (join (p := cell) (o := 3840) (a := 16) (b := 16)
    (join (p := cell) (o := 3840) (a := 8) (b := 8)
    t3840 t3848) (join (p := cell) (o := 3856) (a := 8) (b := 8)
    t3856 t3864)) (join (p := cell) (o := 3872) (a := 16) (b := 16)
    (join (p := cell) (o := 3872) (a := 8) (b := 8)
    t3872 t3880) (join (p := cell) (o := 3888) (a := 8) (b := 8)
    t3888 t3896))) (join (p := cell) (o := 3904) (a := 32) (b := 32)
    (join (p := cell) (o := 3904) (a := 16) (b := 16)
    (join (p := cell) (o := 3904) (a := 8) (b := 8)
    t3904 t3912) (join (p := cell) (o := 3920) (a := 8) (b := 8)
    t3920 t3928)) (join (p := cell) (o := 3936) (a := 16) (b := 16)
    (join (p := cell) (o := 3936) (a := 8) (b := 8)
    t3936 t3944) (join (p := cell) (o := 3952) (a := 8) (b := 8)
    t3952 t3960))))

end DeletionCapacity.Upper.BelowFifth
