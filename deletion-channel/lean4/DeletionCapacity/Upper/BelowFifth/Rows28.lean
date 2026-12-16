import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t3584 : ∀ j : Fin 8, cell (3584+j.val) :=
  tile wide_sound 3584 8 (by decide +kernel)
private theorem t3592 : ∀ j : Fin 8, cell (3592+j.val) :=
  tile wide_sound 3592 8 (by decide +kernel)
private theorem t3600 : ∀ j : Fin 8, cell (3600+j.val) :=
  tile wide_sound 3600 8 (by decide +kernel)
private theorem t3608 : ∀ j : Fin 8, cell (3608+j.val) :=
  tile wide_sound 3608 8 (by decide +kernel)
private theorem t3616 : ∀ j : Fin 8, cell (3616+j.val) :=
  tile wide_sound 3616 8 (by decide +kernel)
private theorem t3624 : ∀ j : Fin 8, cell (3624+j.val) :=
  tile wide_sound 3624 8 (by decide +kernel)
private theorem t3632 : ∀ j : Fin 8, cell (3632+j.val) :=
  tile wide_sound 3632 8 (by decide +kernel)
private theorem t3640 : ∀ j : Fin 8, cell (3640+j.val) :=
  tile wide_sound 3640 8 (by decide +kernel)
private theorem t3648 : ∀ j : Fin 8, cell (3648+j.val) :=
  tile wide_sound 3648 8 (by decide +kernel)
private theorem t3656 : ∀ j : Fin 8, cell (3656+j.val) :=
  tile wide_sound 3656 8 (by decide +kernel)
private theorem t3664 : ∀ j : Fin 8, cell (3664+j.val) :=
  tile wide_sound 3664 8 (by decide +kernel)
private theorem t3672 : ∀ j : Fin 8, cell (3672+j.val) :=
  tile wide_sound 3672 8 (by decide +kernel)
private theorem t3680 : ∀ j : Fin 8, cell (3680+j.val) :=
  tile wide_sound 3680 8 (by decide +kernel)
private theorem t3688 : ∀ j : Fin 8, cell (3688+j.val) :=
  tile wide_sound 3688 8 (by decide +kernel)
private theorem t3696 : ∀ j : Fin 8, cell (3696+j.val) :=
  tile wide_sound 3696 8 (by decide +kernel)
private theorem t3704 : ∀ j : Fin 8, cell (3704+j.val) :=
  tile wide_sound 3704 8 (by decide +kernel)

theorem rows3584 : ∀ j : Fin 128, cell (3584+j.val) :=
  (join (p := cell) (o := 3584) (a := 64) (b := 64)
    (join (p := cell) (o := 3584) (a := 32) (b := 32)
    (join (p := cell) (o := 3584) (a := 16) (b := 16)
    (join (p := cell) (o := 3584) (a := 8) (b := 8)
    t3584 t3592) (join (p := cell) (o := 3600) (a := 8) (b := 8)
    t3600 t3608)) (join (p := cell) (o := 3616) (a := 16) (b := 16)
    (join (p := cell) (o := 3616) (a := 8) (b := 8)
    t3616 t3624) (join (p := cell) (o := 3632) (a := 8) (b := 8)
    t3632 t3640))) (join (p := cell) (o := 3648) (a := 32) (b := 32)
    (join (p := cell) (o := 3648) (a := 16) (b := 16)
    (join (p := cell) (o := 3648) (a := 8) (b := 8)
    t3648 t3656) (join (p := cell) (o := 3664) (a := 8) (b := 8)
    t3664 t3672)) (join (p := cell) (o := 3680) (a := 16) (b := 16)
    (join (p := cell) (o := 3680) (a := 8) (b := 8)
    t3680 t3688) (join (p := cell) (o := 3696) (a := 8) (b := 8)
    t3696 t3704))))

end DeletionCapacity.Upper.BelowFifth
