import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t640 : ∀ j : Fin 4, cell (640+j.val) :=
  tile sound 640 4 (by decide +kernel)
private theorem t644 : ∀ j : Fin 4, cell (644+j.val) :=
  tile sound 644 4 (by decide +kernel)
private theorem t648 : ∀ j : Fin 4, cell (648+j.val) :=
  tile sound 648 4 (by decide +kernel)
private theorem t652 : ∀ j : Fin 4, cell (652+j.val) :=
  tile sound 652 4 (by decide +kernel)
private theorem t656 : ∀ j : Fin 4, cell (656+j.val) :=
  tile sound 656 4 (by decide +kernel)
private theorem t660 : ∀ j : Fin 4, cell (660+j.val) :=
  tile sound 660 4 (by decide +kernel)
private theorem t664 : ∀ j : Fin 4, cell (664+j.val) :=
  tile sound 664 4 (by decide +kernel)
private theorem t668 : ∀ j : Fin 4, cell (668+j.val) :=
  tile sound 668 4 (by decide +kernel)
private theorem t672 : ∀ j : Fin 4, cell (672+j.val) :=
  tile sound 672 4 (by decide +kernel)
private theorem t676 : ∀ j : Fin 4, cell (676+j.val) :=
  tile sound 676 4 (by decide +kernel)
private theorem t680 : ∀ j : Fin 4, cell (680+j.val) :=
  tile sound 680 4 (by decide +kernel)
private theorem t684 : ∀ j : Fin 4, cell (684+j.val) :=
  tile sound 684 4 (by decide +kernel)
private theorem t688 : ∀ j : Fin 4, cell (688+j.val) :=
  tile sound 688 4 (by decide +kernel)
private theorem t692 : ∀ j : Fin 4, cell (692+j.val) :=
  tile sound 692 4 (by decide +kernel)
private theorem t696 : ∀ j : Fin 4, cell (696+j.val) :=
  tile sound 696 4 (by decide +kernel)
private theorem t700 : ∀ j : Fin 4, cell (700+j.val) :=
  tile sound 700 4 (by decide +kernel)

theorem rows640 : ∀ j : Fin 64, cell (640+j.val) :=
  (join (p := cell) (o := 640) (a := 32) (b := 32)
    (join (p := cell) (o := 640) (a := 16) (b := 16)
    (join (p := cell) (o := 640) (a := 8) (b := 8)
    (join (p := cell) (o := 640) (a := 4) (b := 4)
    t640 t644) (join (p := cell) (o := 648) (a := 4) (b := 4)
    t648 t652)) (join (p := cell) (o := 656) (a := 8) (b := 8)
    (join (p := cell) (o := 656) (a := 4) (b := 4)
    t656 t660) (join (p := cell) (o := 664) (a := 4) (b := 4)
    t664 t668))) (join (p := cell) (o := 672) (a := 16) (b := 16)
    (join (p := cell) (o := 672) (a := 8) (b := 8)
    (join (p := cell) (o := 672) (a := 4) (b := 4)
    t672 t676) (join (p := cell) (o := 680) (a := 4) (b := 4)
    t680 t684)) (join (p := cell) (o := 688) (a := 8) (b := 8)
    (join (p := cell) (o := 688) (a := 4) (b := 4)
    t688 t692) (join (p := cell) (o := 696) (a := 4) (b := 4)
    t696 t700))))

end DeletionCapacity.Upper.SmallDSharp05
