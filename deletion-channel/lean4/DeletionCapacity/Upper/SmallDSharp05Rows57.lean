import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3648 : ∀ j : Fin 4, cell (3648+j.val) :=
  tile sound 3648 4 (by decide +kernel)
private theorem t3652 : ∀ j : Fin 4, cell (3652+j.val) :=
  tile sound 3652 4 (by decide +kernel)
private theorem t3656 : ∀ j : Fin 4, cell (3656+j.val) :=
  tile sound 3656 4 (by decide +kernel)
private theorem t3660 : ∀ j : Fin 4, cell (3660+j.val) :=
  tile sound 3660 4 (by decide +kernel)
private theorem t3664 : ∀ j : Fin 4, cell (3664+j.val) :=
  tile sound 3664 4 (by decide +kernel)
private theorem t3668 : ∀ j : Fin 4, cell (3668+j.val) :=
  tile sound 3668 4 (by decide +kernel)
private theorem t3672 : ∀ j : Fin 4, cell (3672+j.val) :=
  tile sound 3672 4 (by decide +kernel)
private theorem t3676 : ∀ j : Fin 4, cell (3676+j.val) :=
  tile sound 3676 4 (by decide +kernel)
private theorem t3680 : ∀ j : Fin 4, cell (3680+j.val) :=
  tile sound 3680 4 (by decide +kernel)
private theorem t3684 : ∀ j : Fin 4, cell (3684+j.val) :=
  tile sound 3684 4 (by decide +kernel)
private theorem t3688 : ∀ j : Fin 4, cell (3688+j.val) :=
  tile sound 3688 4 (by decide +kernel)
private theorem t3692 : ∀ j : Fin 4, cell (3692+j.val) :=
  tile sound 3692 4 (by decide +kernel)
private theorem t3696 : ∀ j : Fin 4, cell (3696+j.val) :=
  tile sound 3696 4 (by decide +kernel)
private theorem t3700 : ∀ j : Fin 4, cell (3700+j.val) :=
  tile sound 3700 4 (by decide +kernel)
private theorem t3704 : ∀ j : Fin 4, cell (3704+j.val) :=
  tile sound 3704 4 (by decide +kernel)
private theorem t3708 : ∀ j : Fin 4, cell (3708+j.val) :=
  tile sound 3708 4 (by decide +kernel)

theorem rows3648 : ∀ j : Fin 64, cell (3648+j.val) :=
  (join (p := cell) (o := 3648) (a := 32) (b := 32)
    (join (p := cell) (o := 3648) (a := 16) (b := 16)
    (join (p := cell) (o := 3648) (a := 8) (b := 8)
    (join (p := cell) (o := 3648) (a := 4) (b := 4)
    t3648 t3652) (join (p := cell) (o := 3656) (a := 4) (b := 4)
    t3656 t3660)) (join (p := cell) (o := 3664) (a := 8) (b := 8)
    (join (p := cell) (o := 3664) (a := 4) (b := 4)
    t3664 t3668) (join (p := cell) (o := 3672) (a := 4) (b := 4)
    t3672 t3676))) (join (p := cell) (o := 3680) (a := 16) (b := 16)
    (join (p := cell) (o := 3680) (a := 8) (b := 8)
    (join (p := cell) (o := 3680) (a := 4) (b := 4)
    t3680 t3684) (join (p := cell) (o := 3688) (a := 4) (b := 4)
    t3688 t3692)) (join (p := cell) (o := 3696) (a := 8) (b := 8)
    (join (p := cell) (o := 3696) (a := 4) (b := 4)
    t3696 t3700) (join (p := cell) (o := 3704) (a := 4) (b := 4)
    t3704 t3708))))

end DeletionCapacity.Upper.SmallDSharp05
