import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t0 : ∀ j : Fin 4, cell (0+j.val) :=
  tile sound 0 4 (by decide +kernel)
private theorem t4 : ∀ j : Fin 4, cell (4+j.val) :=
  tile sound 4 4 (by decide +kernel)
private theorem t8 : ∀ j : Fin 4, cell (8+j.val) :=
  tile sound 8 4 (by decide +kernel)
private theorem t12 : ∀ j : Fin 4, cell (12+j.val) :=
  tile sound 12 4 (by decide +kernel)
private theorem t16 : ∀ j : Fin 4, cell (16+j.val) :=
  tile sound 16 4 (by decide +kernel)
private theorem t20 : ∀ j : Fin 4, cell (20+j.val) :=
  tile sound 20 4 (by decide +kernel)
private theorem t24 : ∀ j : Fin 4, cell (24+j.val) :=
  tile sound 24 4 (by decide +kernel)
private theorem t28 : ∀ j : Fin 4, cell (28+j.val) :=
  tile sound 28 4 (by decide +kernel)
private theorem t32 : ∀ j : Fin 4, cell (32+j.val) :=
  tile sound 32 4 (by decide +kernel)
private theorem t36 : ∀ j : Fin 4, cell (36+j.val) :=
  tile sound 36 4 (by decide +kernel)
private theorem t40 : ∀ j : Fin 4, cell (40+j.val) :=
  tile sound 40 4 (by decide +kernel)
private theorem t44 : ∀ j : Fin 4, cell (44+j.val) :=
  tile sound 44 4 (by decide +kernel)
private theorem t48 : ∀ j : Fin 4, cell (48+j.val) :=
  tile sound 48 4 (by decide +kernel)
private theorem t52 : ∀ j : Fin 4, cell (52+j.val) :=
  tile sound 52 4 (by decide +kernel)
private theorem t56 : ∀ j : Fin 4, cell (56+j.val) :=
  tile sound 56 4 (by decide +kernel)
private theorem t60 : ∀ j : Fin 4, cell (60+j.val) :=
  tile sound 60 4 (by decide +kernel)

theorem rows0 : ∀ j : Fin 64, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 32) (b := 32)
    (join (p := cell) (o := 0) (a := 16) (b := 16)
    (join (p := cell) (o := 0) (a := 8) (b := 8)
    (join (p := cell) (o := 0) (a := 4) (b := 4)
    t0 t4) (join (p := cell) (o := 8) (a := 4) (b := 4)
    t8 t12)) (join (p := cell) (o := 16) (a := 8) (b := 8)
    (join (p := cell) (o := 16) (a := 4) (b := 4)
    t16 t20) (join (p := cell) (o := 24) (a := 4) (b := 4)
    t24 t28))) (join (p := cell) (o := 32) (a := 16) (b := 16)
    (join (p := cell) (o := 32) (a := 8) (b := 8)
    (join (p := cell) (o := 32) (a := 4) (b := 4)
    t32 t36) (join (p := cell) (o := 40) (a := 4) (b := 4)
    t40 t44)) (join (p := cell) (o := 48) (a := 8) (b := 8)
    (join (p := cell) (o := 48) (a := 4) (b := 4)
    t48 t52) (join (p := cell) (o := 56) (a := 4) (b := 4)
    t56 t60))))

end DeletionCapacity.Upper.SmallDSharp05
