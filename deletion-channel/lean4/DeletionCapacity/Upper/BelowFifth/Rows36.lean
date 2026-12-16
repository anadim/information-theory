import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4608 : ∀ j : Fin 8, cell (4608+j.val) :=
  tile wide_sound 4608 8 (by decide +kernel)
private theorem t4616 : ∀ j : Fin 8, cell (4616+j.val) :=
  tile wide_sound 4616 8 (by decide +kernel)
private theorem t4624 : ∀ j : Fin 8, cell (4624+j.val) :=
  tile wide_sound 4624 8 (by decide +kernel)
private theorem t4632 : ∀ j : Fin 8, cell (4632+j.val) :=
  tile wide_sound 4632 8 (by decide +kernel)
private theorem t4640 : ∀ j : Fin 8, cell (4640+j.val) :=
  tile wide_sound 4640 8 (by decide +kernel)
private theorem t4648 : ∀ j : Fin 8, cell (4648+j.val) :=
  tile wide_sound 4648 8 (by decide +kernel)
private theorem t4656 : ∀ j : Fin 8, cell (4656+j.val) :=
  tile wide_sound 4656 8 (by decide +kernel)
private theorem t4664 : ∀ j : Fin 8, cell (4664+j.val) :=
  tile wide_sound 4664 8 (by decide +kernel)
private theorem t4672 : ∀ j : Fin 8, cell (4672+j.val) :=
  tile wide_sound 4672 8 (by decide +kernel)
private theorem t4680 : ∀ j : Fin 8, cell (4680+j.val) :=
  tile wide_sound 4680 8 (by decide +kernel)
private theorem t4688 : ∀ j : Fin 8, cell (4688+j.val) :=
  tile wide_sound 4688 8 (by decide +kernel)
private theorem t4696 : ∀ j : Fin 8, cell (4696+j.val) :=
  tile wide_sound 4696 8 (by decide +kernel)
private theorem t4704 : ∀ j : Fin 8, cell (4704+j.val) :=
  tile wide_sound 4704 8 (by decide +kernel)
private theorem t4712 : ∀ j : Fin 8, cell (4712+j.val) :=
  tile wide_sound 4712 8 (by decide +kernel)
private theorem t4720 : ∀ j : Fin 8, cell (4720+j.val) :=
  tile wide_sound 4720 8 (by decide +kernel)
private theorem t4728 : ∀ j : Fin 8, cell (4728+j.val) :=
  tile wide_sound 4728 8 (by decide +kernel)

theorem rows4608 : ∀ j : Fin 128, cell (4608+j.val) :=
  (join (p := cell) (o := 4608) (a := 64) (b := 64)
    (join (p := cell) (o := 4608) (a := 32) (b := 32)
    (join (p := cell) (o := 4608) (a := 16) (b := 16)
    (join (p := cell) (o := 4608) (a := 8) (b := 8)
    t4608 t4616) (join (p := cell) (o := 4624) (a := 8) (b := 8)
    t4624 t4632)) (join (p := cell) (o := 4640) (a := 16) (b := 16)
    (join (p := cell) (o := 4640) (a := 8) (b := 8)
    t4640 t4648) (join (p := cell) (o := 4656) (a := 8) (b := 8)
    t4656 t4664))) (join (p := cell) (o := 4672) (a := 32) (b := 32)
    (join (p := cell) (o := 4672) (a := 16) (b := 16)
    (join (p := cell) (o := 4672) (a := 8) (b := 8)
    t4672 t4680) (join (p := cell) (o := 4688) (a := 8) (b := 8)
    t4688 t4696)) (join (p := cell) (o := 4704) (a := 16) (b := 16)
    (join (p := cell) (o := 4704) (a := 8) (b := 8)
    t4704 t4712) (join (p := cell) (o := 4720) (a := 8) (b := 8)
    t4720 t4728))))

end DeletionCapacity.Upper.BelowFifth
