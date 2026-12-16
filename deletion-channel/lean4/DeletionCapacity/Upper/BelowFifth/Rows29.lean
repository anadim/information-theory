import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3712 : ∀ j : Fin 8, cell (3712+j.val) :=
  tile wide_sound 3712 8 (by decide +kernel)
private theorem t3720 : ∀ j : Fin 8, cell (3720+j.val) :=
  tile wide_sound 3720 8 (by decide +kernel)
private theorem t3728 : ∀ j : Fin 8, cell (3728+j.val) :=
  tile wide_sound 3728 8 (by decide +kernel)
private theorem t3736 : ∀ j : Fin 8, cell (3736+j.val) :=
  tile wide_sound 3736 8 (by decide +kernel)
private theorem t3744 : ∀ j : Fin 8, cell (3744+j.val) :=
  tile wide_sound 3744 8 (by decide +kernel)
private theorem t3752 : ∀ j : Fin 8, cell (3752+j.val) :=
  tile wide_sound 3752 8 (by decide +kernel)
private theorem t3760 : ∀ j : Fin 8, cell (3760+j.val) :=
  tile wide_sound 3760 8 (by decide +kernel)
private theorem t3768 : ∀ j : Fin 8, cell (3768+j.val) :=
  tile wide_sound 3768 8 (by decide +kernel)
private theorem t3776 : ∀ j : Fin 8, cell (3776+j.val) :=
  tile wide_sound 3776 8 (by decide +kernel)
private theorem t3784 : ∀ j : Fin 8, cell (3784+j.val) :=
  tile wide_sound 3784 8 (by decide +kernel)
private theorem t3792 : ∀ j : Fin 8, cell (3792+j.val) :=
  tile wide_sound 3792 8 (by decide +kernel)
private theorem t3800 : ∀ j : Fin 8, cell (3800+j.val) :=
  tile wide_sound 3800 8 (by decide +kernel)
private theorem t3808 : ∀ j : Fin 8, cell (3808+j.val) :=
  tile wide_sound 3808 8 (by decide +kernel)
private theorem t3816 : ∀ j : Fin 8, cell (3816+j.val) :=
  tile wide_sound 3816 8 (by decide +kernel)
private theorem t3824 : ∀ j : Fin 8, cell (3824+j.val) :=
  tile wide_sound 3824 8 (by decide +kernel)
private theorem t3832 : ∀ j : Fin 8, cell (3832+j.val) :=
  tile wide_sound 3832 8 (by decide +kernel)

theorem rows3712 : ∀ j : Fin 128, cell (3712+j.val) :=
  (join (p := cell) (o := 3712) (a := 64) (b := 64)
    (join (p := cell) (o := 3712) (a := 32) (b := 32)
    (join (p := cell) (o := 3712) (a := 16) (b := 16)
    (join (p := cell) (o := 3712) (a := 8) (b := 8)
    t3712 t3720) (join (p := cell) (o := 3728) (a := 8) (b := 8)
    t3728 t3736)) (join (p := cell) (o := 3744) (a := 16) (b := 16)
    (join (p := cell) (o := 3744) (a := 8) (b := 8)
    t3744 t3752) (join (p := cell) (o := 3760) (a := 8) (b := 8)
    t3760 t3768))) (join (p := cell) (o := 3776) (a := 32) (b := 32)
    (join (p := cell) (o := 3776) (a := 16) (b := 16)
    (join (p := cell) (o := 3776) (a := 8) (b := 8)
    t3776 t3784) (join (p := cell) (o := 3792) (a := 8) (b := 8)
    t3792 t3800)) (join (p := cell) (o := 3808) (a := 16) (b := 16)
    (join (p := cell) (o := 3808) (a := 8) (b := 8)
    t3808 t3816) (join (p := cell) (o := 3824) (a := 8) (b := 8)
    t3824 t3832))))

end DeletionCapacity.Upper.BelowFifth
