import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile640 : ∀ j : Fin 4, cell (640 + j.val) :=
  tile sound 640 4 (by decide +kernel)
private theorem tile644 : ∀ j : Fin 4, cell (644 + j.val) :=
  tile sound 644 4 (by decide +kernel)
private theorem tile648 : ∀ j : Fin 4, cell (648 + j.val) :=
  tile sound 648 4 (by decide +kernel)
private theorem tile652 : ∀ j : Fin 4, cell (652 + j.val) :=
  tile sound 652 4 (by decide +kernel)
private theorem tile656 : ∀ j : Fin 4, cell (656 + j.val) :=
  tile sound 656 4 (by decide +kernel)
private theorem tile660 : ∀ j : Fin 4, cell (660 + j.val) :=
  tile sound 660 4 (by decide +kernel)
private theorem tile664 : ∀ j : Fin 4, cell (664 + j.val) :=
  tile sound 664 4 (by decide +kernel)
private theorem tile668 : ∀ j : Fin 4, cell (668 + j.val) :=
  tile sound 668 4 (by decide +kernel)
private theorem tile672 : ∀ j : Fin 4, cell (672 + j.val) :=
  tile sound 672 4 (by decide +kernel)
private theorem tile676 : ∀ j : Fin 4, cell (676 + j.val) :=
  tile sound 676 4 (by decide +kernel)
private theorem tile680 : ∀ j : Fin 4, cell (680 + j.val) :=
  tile sound 680 4 (by decide +kernel)
private theorem tile684 : ∀ j : Fin 4, cell (684 + j.val) :=
  tile sound 684 4 (by decide +kernel)
private theorem tile688 : ∀ j : Fin 4, cell (688 + j.val) :=
  tile sound 688 4 (by decide +kernel)
private theorem tile692 : ∀ j : Fin 4, cell (692 + j.val) :=
  tile sound 692 4 (by decide +kernel)
private theorem tile696 : ∀ j : Fin 4, cell (696 + j.val) :=
  tile sound 696 4 (by decide +kernel)
private theorem tile700 : ∀ j : Fin 4, cell (700 + j.val) :=
  tile sound 700 4 (by decide +kernel)

theorem block640 : ∀ j : Fin 64, cell (640 + j.val) :=
  (join (p := cell) (o := 640) (a := 32) (b := 32)
    (join (p := cell) (o := 640) (a := 16) (b := 16)
    (join (p := cell) (o := 640) (a := 8) (b := 8)
    (join (p := cell) (o := 640) (a := 4) (b := 4)
    tile640 tile644) (join (p := cell) (o := 648) (a := 4) (b := 4)
    tile648 tile652)) (join (p := cell) (o := 656) (a := 8) (b := 8)
    (join (p := cell) (o := 656) (a := 4) (b := 4)
    tile656 tile660) (join (p := cell) (o := 664) (a := 4) (b := 4)
    tile664 tile668))) (join (p := cell) (o := 672) (a := 16) (b := 16)
    (join (p := cell) (o := 672) (a := 8) (b := 8)
    (join (p := cell) (o := 672) (a := 4) (b := 4)
    tile672 tile676) (join (p := cell) (o := 680) (a := 4) (b := 4)
    tile680 tile684)) (join (p := cell) (o := 688) (a := 8) (b := 8)
    (join (p := cell) (o := 688) (a := 4) (b := 4)
    tile688 tile692) (join (p := cell) (o := 696) (a := 4) (b := 4)
    tile696 tile700))))

end DeletionCapacity.Upper.High
