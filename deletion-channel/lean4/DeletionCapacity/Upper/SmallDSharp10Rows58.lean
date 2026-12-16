import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3712 : ∀ j : Fin 4, cell (3712+j.val) :=
  tile sound 3712 4 (by decide +kernel)
private theorem t3716 : ∀ j : Fin 4, cell (3716+j.val) :=
  tile sound 3716 4 (by decide +kernel)
private theorem t3720 : ∀ j : Fin 4, cell (3720+j.val) :=
  tile sound 3720 4 (by decide +kernel)
private theorem t3724 : ∀ j : Fin 4, cell (3724+j.val) :=
  tile sound 3724 4 (by decide +kernel)
private theorem t3728 : ∀ j : Fin 4, cell (3728+j.val) :=
  tile sound 3728 4 (by decide +kernel)
private theorem t3732 : ∀ j : Fin 4, cell (3732+j.val) :=
  tile sound 3732 4 (by decide +kernel)
private theorem t3736 : ∀ j : Fin 4, cell (3736+j.val) :=
  tile sound 3736 4 (by decide +kernel)
private theorem t3740 : ∀ j : Fin 4, cell (3740+j.val) :=
  tile sound 3740 4 (by decide +kernel)
private theorem t3744 : ∀ j : Fin 4, cell (3744+j.val) :=
  tile sound 3744 4 (by decide +kernel)
private theorem t3748 : ∀ j : Fin 4, cell (3748+j.val) :=
  tile sound 3748 4 (by decide +kernel)
private theorem t3752 : ∀ j : Fin 4, cell (3752+j.val) :=
  tile sound 3752 4 (by decide +kernel)
private theorem t3756 : ∀ j : Fin 4, cell (3756+j.val) :=
  tile sound 3756 4 (by decide +kernel)
private theorem t3760 : ∀ j : Fin 4, cell (3760+j.val) :=
  tile sound 3760 4 (by decide +kernel)
private theorem t3764 : ∀ j : Fin 4, cell (3764+j.val) :=
  tile sound 3764 4 (by decide +kernel)
private theorem t3768 : ∀ j : Fin 4, cell (3768+j.val) :=
  tile sound 3768 4 (by decide +kernel)
private theorem t3772 : ∀ j : Fin 4, cell (3772+j.val) :=
  tile sound 3772 4 (by decide +kernel)

theorem rows3712 : ∀ j : Fin 64, cell (3712+j.val) :=
  (join (p := cell) (o := 3712) (a := 32) (b := 32)
    (join (p := cell) (o := 3712) (a := 16) (b := 16)
    (join (p := cell) (o := 3712) (a := 8) (b := 8)
    (join (p := cell) (o := 3712) (a := 4) (b := 4)
    t3712 t3716) (join (p := cell) (o := 3720) (a := 4) (b := 4)
    t3720 t3724)) (join (p := cell) (o := 3728) (a := 8) (b := 8)
    (join (p := cell) (o := 3728) (a := 4) (b := 4)
    t3728 t3732) (join (p := cell) (o := 3736) (a := 4) (b := 4)
    t3736 t3740))) (join (p := cell) (o := 3744) (a := 16) (b := 16)
    (join (p := cell) (o := 3744) (a := 8) (b := 8)
    (join (p := cell) (o := 3744) (a := 4) (b := 4)
    t3744 t3748) (join (p := cell) (o := 3752) (a := 4) (b := 4)
    t3752 t3756)) (join (p := cell) (o := 3760) (a := 8) (b := 8)
    (join (p := cell) (o := 3760) (a := 4) (b := 4)
    t3760 t3764) (join (p := cell) (o := 3768) (a := 4) (b := 4)
    t3768 t3772))))

end DeletionCapacity.Upper.SmallDSharp10
