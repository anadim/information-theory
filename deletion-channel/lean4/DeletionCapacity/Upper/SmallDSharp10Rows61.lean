import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3904 : ∀ j : Fin 4, cell (3904+j.val) :=
  tile sound 3904 4 (by decide +kernel)
private theorem t3908 : ∀ j : Fin 4, cell (3908+j.val) :=
  tile sound 3908 4 (by decide +kernel)
private theorem t3912 : ∀ j : Fin 4, cell (3912+j.val) :=
  tile sound 3912 4 (by decide +kernel)
private theorem t3916 : ∀ j : Fin 4, cell (3916+j.val) :=
  tile sound 3916 4 (by decide +kernel)
private theorem t3920 : ∀ j : Fin 4, cell (3920+j.val) :=
  tile sound 3920 4 (by decide +kernel)
private theorem t3924 : ∀ j : Fin 4, cell (3924+j.val) :=
  tile sound 3924 4 (by decide +kernel)
private theorem t3928 : ∀ j : Fin 4, cell (3928+j.val) :=
  tile sound 3928 4 (by decide +kernel)
private theorem t3932 : ∀ j : Fin 4, cell (3932+j.val) :=
  tile sound 3932 4 (by decide +kernel)
private theorem t3936 : ∀ j : Fin 4, cell (3936+j.val) :=
  tile sound 3936 4 (by decide +kernel)
private theorem t3940 : ∀ j : Fin 4, cell (3940+j.val) :=
  tile sound 3940 4 (by decide +kernel)
private theorem t3944 : ∀ j : Fin 4, cell (3944+j.val) :=
  tile sound 3944 4 (by decide +kernel)
private theorem t3948 : ∀ j : Fin 4, cell (3948+j.val) :=
  tile sound 3948 4 (by decide +kernel)
private theorem t3952 : ∀ j : Fin 4, cell (3952+j.val) :=
  tile sound 3952 4 (by decide +kernel)
private theorem t3956 : ∀ j : Fin 4, cell (3956+j.val) :=
  tile sound 3956 4 (by decide +kernel)
private theorem t3960 : ∀ j : Fin 4, cell (3960+j.val) :=
  tile sound 3960 4 (by decide +kernel)
private theorem t3964 : ∀ j : Fin 4, cell (3964+j.val) :=
  tile sound 3964 4 (by decide +kernel)

theorem rows3904 : ∀ j : Fin 64, cell (3904+j.val) :=
  (join (p := cell) (o := 3904) (a := 32) (b := 32)
    (join (p := cell) (o := 3904) (a := 16) (b := 16)
    (join (p := cell) (o := 3904) (a := 8) (b := 8)
    (join (p := cell) (o := 3904) (a := 4) (b := 4)
    t3904 t3908) (join (p := cell) (o := 3912) (a := 4) (b := 4)
    t3912 t3916)) (join (p := cell) (o := 3920) (a := 8) (b := 8)
    (join (p := cell) (o := 3920) (a := 4) (b := 4)
    t3920 t3924) (join (p := cell) (o := 3928) (a := 4) (b := 4)
    t3928 t3932))) (join (p := cell) (o := 3936) (a := 16) (b := 16)
    (join (p := cell) (o := 3936) (a := 8) (b := 8)
    (join (p := cell) (o := 3936) (a := 4) (b := 4)
    t3936 t3940) (join (p := cell) (o := 3944) (a := 4) (b := 4)
    t3944 t3948)) (join (p := cell) (o := 3952) (a := 8) (b := 8)
    (join (p := cell) (o := 3952) (a := 4) (b := 4)
    t3952 t3956) (join (p := cell) (o := 3960) (a := 4) (b := 4)
    t3960 t3964))))

end DeletionCapacity.Upper.SmallDSharp10
