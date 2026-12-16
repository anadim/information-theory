import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t576 : ∀ j : Fin 4, cell (576+j.val) :=
  tile sound 576 4 (by decide +kernel)
private theorem t580 : ∀ j : Fin 4, cell (580+j.val) :=
  tile sound 580 4 (by decide +kernel)
private theorem t584 : ∀ j : Fin 4, cell (584+j.val) :=
  tile sound 584 4 (by decide +kernel)
private theorem t588 : ∀ j : Fin 4, cell (588+j.val) :=
  tile sound 588 4 (by decide +kernel)
private theorem t592 : ∀ j : Fin 4, cell (592+j.val) :=
  tile sound 592 4 (by decide +kernel)
private theorem t596 : ∀ j : Fin 4, cell (596+j.val) :=
  tile sound 596 4 (by decide +kernel)
private theorem t600 : ∀ j : Fin 4, cell (600+j.val) :=
  tile sound 600 4 (by decide +kernel)
private theorem t604 : ∀ j : Fin 4, cell (604+j.val) :=
  tile sound 604 4 (by decide +kernel)
private theorem t608 : ∀ j : Fin 4, cell (608+j.val) :=
  tile sound 608 4 (by decide +kernel)
private theorem t612 : ∀ j : Fin 4, cell (612+j.val) :=
  tile sound 612 4 (by decide +kernel)
private theorem t616 : ∀ j : Fin 4, cell (616+j.val) :=
  tile sound 616 4 (by decide +kernel)
private theorem t620 : ∀ j : Fin 4, cell (620+j.val) :=
  tile sound 620 4 (by decide +kernel)
private theorem t624 : ∀ j : Fin 4, cell (624+j.val) :=
  tile sound 624 4 (by decide +kernel)
private theorem t628 : ∀ j : Fin 4, cell (628+j.val) :=
  tile sound 628 4 (by decide +kernel)
private theorem t632 : ∀ j : Fin 4, cell (632+j.val) :=
  tile sound 632 4 (by decide +kernel)
private theorem t636 : ∀ j : Fin 4, cell (636+j.val) :=
  tile sound 636 4 (by decide +kernel)

theorem rows576 : ∀ j : Fin 64, cell (576+j.val) :=
  (join (p := cell) (o := 576) (a := 32) (b := 32)
    (join (p := cell) (o := 576) (a := 16) (b := 16)
    (join (p := cell) (o := 576) (a := 8) (b := 8)
    (join (p := cell) (o := 576) (a := 4) (b := 4)
    t576 t580) (join (p := cell) (o := 584) (a := 4) (b := 4)
    t584 t588)) (join (p := cell) (o := 592) (a := 8) (b := 8)
    (join (p := cell) (o := 592) (a := 4) (b := 4)
    t592 t596) (join (p := cell) (o := 600) (a := 4) (b := 4)
    t600 t604))) (join (p := cell) (o := 608) (a := 16) (b := 16)
    (join (p := cell) (o := 608) (a := 8) (b := 8)
    (join (p := cell) (o := 608) (a := 4) (b := 4)
    t608 t612) (join (p := cell) (o := 616) (a := 4) (b := 4)
    t616 t620)) (join (p := cell) (o := 624) (a := 8) (b := 8)
    (join (p := cell) (o := 624) (a := 4) (b := 4)
    t624 t628) (join (p := cell) (o := 632) (a := 4) (b := 4)
    t632 t636))))

end DeletionCapacity.Upper.SmallDSharp10
