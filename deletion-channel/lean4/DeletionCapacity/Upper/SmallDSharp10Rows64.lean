import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t4096 : ∀ j : Fin 4, cell (4096+j.val) :=
  tile sound 4096 4 (by decide +kernel)
private theorem t4100 : ∀ j : Fin 4, cell (4100+j.val) :=
  tile sound 4100 4 (by decide +kernel)
private theorem t4104 : ∀ j : Fin 4, cell (4104+j.val) :=
  tile sound 4104 4 (by decide +kernel)
private theorem t4108 : ∀ j : Fin 4, cell (4108+j.val) :=
  tile sound 4108 4 (by decide +kernel)
private theorem t4112 : ∀ j : Fin 4, cell (4112+j.val) :=
  tile sound 4112 4 (by decide +kernel)
private theorem t4116 : ∀ j : Fin 4, cell (4116+j.val) :=
  tile sound 4116 4 (by decide +kernel)
private theorem t4120 : ∀ j : Fin 4, cell (4120+j.val) :=
  tile sound 4120 4 (by decide +kernel)
private theorem t4124 : ∀ j : Fin 4, cell (4124+j.val) :=
  tile sound 4124 4 (by decide +kernel)
private theorem t4128 : ∀ j : Fin 4, cell (4128+j.val) :=
  tile sound 4128 4 (by decide +kernel)
private theorem t4132 : ∀ j : Fin 4, cell (4132+j.val) :=
  tile sound 4132 4 (by decide +kernel)
private theorem t4136 : ∀ j : Fin 4, cell (4136+j.val) :=
  tile sound 4136 4 (by decide +kernel)
private theorem t4140 : ∀ j : Fin 4, cell (4140+j.val) :=
  tile sound 4140 4 (by decide +kernel)
private theorem t4144 : ∀ j : Fin 4, cell (4144+j.val) :=
  tile sound 4144 4 (by decide +kernel)
private theorem t4148 : ∀ j : Fin 4, cell (4148+j.val) :=
  tile sound 4148 4 (by decide +kernel)
private theorem t4152 : ∀ j : Fin 4, cell (4152+j.val) :=
  tile sound 4152 4 (by decide +kernel)
private theorem t4156 : ∀ j : Fin 4, cell (4156+j.val) :=
  tile sound 4156 4 (by decide +kernel)

theorem rows4096 : ∀ j : Fin 64, cell (4096+j.val) :=
  (join (p := cell) (o := 4096) (a := 32) (b := 32)
    (join (p := cell) (o := 4096) (a := 16) (b := 16)
    (join (p := cell) (o := 4096) (a := 8) (b := 8)
    (join (p := cell) (o := 4096) (a := 4) (b := 4)
    t4096 t4100) (join (p := cell) (o := 4104) (a := 4) (b := 4)
    t4104 t4108)) (join (p := cell) (o := 4112) (a := 8) (b := 8)
    (join (p := cell) (o := 4112) (a := 4) (b := 4)
    t4112 t4116) (join (p := cell) (o := 4120) (a := 4) (b := 4)
    t4120 t4124))) (join (p := cell) (o := 4128) (a := 16) (b := 16)
    (join (p := cell) (o := 4128) (a := 8) (b := 8)
    (join (p := cell) (o := 4128) (a := 4) (b := 4)
    t4128 t4132) (join (p := cell) (o := 4136) (a := 4) (b := 4)
    t4136 t4140)) (join (p := cell) (o := 4144) (a := 8) (b := 8)
    (join (p := cell) (o := 4144) (a := 4) (b := 4)
    t4144 t4148) (join (p := cell) (o := 4152) (a := 4) (b := 4)
    t4152 t4156))))

end DeletionCapacity.Upper.SmallDSharp10
