import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t3584 : ∀ j : Fin 4, cell (3584+j.val) :=
  tile sound 3584 4 (by decide +kernel)
private theorem t3588 : ∀ j : Fin 4, cell (3588+j.val) :=
  tile sound 3588 4 (by decide +kernel)
private theorem t3592 : ∀ j : Fin 4, cell (3592+j.val) :=
  tile sound 3592 4 (by decide +kernel)
private theorem t3596 : ∀ j : Fin 4, cell (3596+j.val) :=
  tile sound 3596 4 (by decide +kernel)
private theorem t3600 : ∀ j : Fin 4, cell (3600+j.val) :=
  tile sound 3600 4 (by decide +kernel)
private theorem t3604 : ∀ j : Fin 4, cell (3604+j.val) :=
  tile sound 3604 4 (by decide +kernel)
private theorem t3608 : ∀ j : Fin 4, cell (3608+j.val) :=
  tile sound 3608 4 (by decide +kernel)
private theorem t3612 : ∀ j : Fin 4, cell (3612+j.val) :=
  tile sound 3612 4 (by decide +kernel)
private theorem t3616 : ∀ j : Fin 4, cell (3616+j.val) :=
  tile sound 3616 4 (by decide +kernel)
private theorem t3620 : ∀ j : Fin 4, cell (3620+j.val) :=
  tile sound 3620 4 (by decide +kernel)
private theorem t3624 : ∀ j : Fin 4, cell (3624+j.val) :=
  tile sound 3624 4 (by decide +kernel)
private theorem t3628 : ∀ j : Fin 4, cell (3628+j.val) :=
  tile sound 3628 4 (by decide +kernel)
private theorem t3632 : ∀ j : Fin 4, cell (3632+j.val) :=
  tile sound 3632 4 (by decide +kernel)
private theorem t3636 : ∀ j : Fin 4, cell (3636+j.val) :=
  tile sound 3636 4 (by decide +kernel)
private theorem t3640 : ∀ j : Fin 4, cell (3640+j.val) :=
  tile sound 3640 4 (by decide +kernel)
private theorem t3644 : ∀ j : Fin 4, cell (3644+j.val) :=
  tile sound 3644 4 (by decide +kernel)

theorem rows3584 : ∀ j : Fin 64, cell (3584+j.val) :=
  (join (p := cell) (o := 3584) (a := 32) (b := 32)
    (join (p := cell) (o := 3584) (a := 16) (b := 16)
    (join (p := cell) (o := 3584) (a := 8) (b := 8)
    (join (p := cell) (o := 3584) (a := 4) (b := 4)
    t3584 t3588) (join (p := cell) (o := 3592) (a := 4) (b := 4)
    t3592 t3596)) (join (p := cell) (o := 3600) (a := 8) (b := 8)
    (join (p := cell) (o := 3600) (a := 4) (b := 4)
    t3600 t3604) (join (p := cell) (o := 3608) (a := 4) (b := 4)
    t3608 t3612))) (join (p := cell) (o := 3616) (a := 16) (b := 16)
    (join (p := cell) (o := 3616) (a := 8) (b := 8)
    (join (p := cell) (o := 3616) (a := 4) (b := 4)
    t3616 t3620) (join (p := cell) (o := 3624) (a := 4) (b := 4)
    t3624 t3628)) (join (p := cell) (o := 3632) (a := 8) (b := 8)
    (join (p := cell) (o := 3632) (a := 4) (b := 4)
    t3632 t3636) (join (p := cell) (o := 3640) (a := 4) (b := 4)
    t3640 t3644))))

end DeletionCapacity.Upper.SmallDSharp05
