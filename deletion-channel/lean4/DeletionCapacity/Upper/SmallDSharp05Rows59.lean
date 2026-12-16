import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3776 : ∀ j : Fin 4, cell (3776+j.val) :=
  tile sound 3776 4 (by decide +kernel)
private theorem t3780 : ∀ j : Fin 4, cell (3780+j.val) :=
  tile sound 3780 4 (by decide +kernel)
private theorem t3784 : ∀ j : Fin 4, cell (3784+j.val) :=
  tile sound 3784 4 (by decide +kernel)
private theorem t3788 : ∀ j : Fin 4, cell (3788+j.val) :=
  tile sound 3788 4 (by decide +kernel)
private theorem t3792 : ∀ j : Fin 4, cell (3792+j.val) :=
  tile sound 3792 4 (by decide +kernel)
private theorem t3796 : ∀ j : Fin 4, cell (3796+j.val) :=
  tile sound 3796 4 (by decide +kernel)
private theorem t3800 : ∀ j : Fin 4, cell (3800+j.val) :=
  tile sound 3800 4 (by decide +kernel)
private theorem t3804 : ∀ j : Fin 4, cell (3804+j.val) :=
  tile sound 3804 4 (by decide +kernel)
private theorem t3808 : ∀ j : Fin 4, cell (3808+j.val) :=
  tile sound 3808 4 (by decide +kernel)
private theorem t3812 : ∀ j : Fin 4, cell (3812+j.val) :=
  tile sound 3812 4 (by decide +kernel)
private theorem t3816 : ∀ j : Fin 4, cell (3816+j.val) :=
  tile sound 3816 4 (by decide +kernel)
private theorem t3820 : ∀ j : Fin 4, cell (3820+j.val) :=
  tile sound 3820 4 (by decide +kernel)
private theorem t3824 : ∀ j : Fin 4, cell (3824+j.val) :=
  tile sound 3824 4 (by decide +kernel)
private theorem t3828 : ∀ j : Fin 4, cell (3828+j.val) :=
  tile sound 3828 4 (by decide +kernel)
private theorem t3832 : ∀ j : Fin 4, cell (3832+j.val) :=
  tile sound 3832 4 (by decide +kernel)
private theorem t3836 : ∀ j : Fin 4, cell (3836+j.val) :=
  tile sound 3836 4 (by decide +kernel)

theorem rows3776 : ∀ j : Fin 64, cell (3776+j.val) :=
  (join (p := cell) (o := 3776) (a := 32) (b := 32)
    (join (p := cell) (o := 3776) (a := 16) (b := 16)
    (join (p := cell) (o := 3776) (a := 8) (b := 8)
    (join (p := cell) (o := 3776) (a := 4) (b := 4)
    t3776 t3780) (join (p := cell) (o := 3784) (a := 4) (b := 4)
    t3784 t3788)) (join (p := cell) (o := 3792) (a := 8) (b := 8)
    (join (p := cell) (o := 3792) (a := 4) (b := 4)
    t3792 t3796) (join (p := cell) (o := 3800) (a := 4) (b := 4)
    t3800 t3804))) (join (p := cell) (o := 3808) (a := 16) (b := 16)
    (join (p := cell) (o := 3808) (a := 8) (b := 8)
    (join (p := cell) (o := 3808) (a := 4) (b := 4)
    t3808 t3812) (join (p := cell) (o := 3816) (a := 4) (b := 4)
    t3816 t3820)) (join (p := cell) (o := 3824) (a := 8) (b := 8)
    (join (p := cell) (o := 3824) (a := 4) (b := 4)
    t3824 t3828) (join (p := cell) (o := 3832) (a := 4) (b := 4)
    t3832 t3836))))

end DeletionCapacity.Upper.SmallDSharp05
