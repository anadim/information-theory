import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile768 : ∀ j : Fin 4, cell (768 + j.val) :=
  tile sound 768 4 (by decide +kernel)
private theorem tile772 : ∀ j : Fin 4, cell (772 + j.val) :=
  tile sound 772 4 (by decide +kernel)
private theorem tile776 : ∀ j : Fin 4, cell (776 + j.val) :=
  tile sound 776 4 (by decide +kernel)
private theorem tile780 : ∀ j : Fin 4, cell (780 + j.val) :=
  tile sound 780 4 (by decide +kernel)
private theorem tile784 : ∀ j : Fin 4, cell (784 + j.val) :=
  tile sound 784 4 (by decide +kernel)
private theorem tile788 : ∀ j : Fin 4, cell (788 + j.val) :=
  tile sound 788 4 (by decide +kernel)
private theorem tile792 : ∀ j : Fin 4, cell (792 + j.val) :=
  tile sound 792 4 (by decide +kernel)
private theorem tile796 : ∀ j : Fin 4, cell (796 + j.val) :=
  tile sound 796 4 (by decide +kernel)
private theorem tile800 : ∀ j : Fin 4, cell (800 + j.val) :=
  tile sound 800 4 (by decide +kernel)
private theorem tile804 : ∀ j : Fin 4, cell (804 + j.val) :=
  tile sound 804 4 (by decide +kernel)
private theorem tile808 : ∀ j : Fin 4, cell (808 + j.val) :=
  tile sound 808 4 (by decide +kernel)
private theorem tile812 : ∀ j : Fin 4, cell (812 + j.val) :=
  tile sound 812 4 (by decide +kernel)
private theorem tile816 : ∀ j : Fin 4, cell (816 + j.val) :=
  tile sound 816 4 (by decide +kernel)
private theorem tile820 : ∀ j : Fin 4, cell (820 + j.val) :=
  tile sound 820 4 (by decide +kernel)
private theorem tile824 : ∀ j : Fin 4, cell (824 + j.val) :=
  tile sound 824 4 (by decide +kernel)
private theorem tile828 : ∀ j : Fin 4, cell (828 + j.val) :=
  tile sound 828 4 (by decide +kernel)

theorem block768 : ∀ j : Fin 64, cell (768 + j.val) :=
  (join (p := cell) (o := 768) (a := 32) (b := 32)
    (join (p := cell) (o := 768) (a := 16) (b := 16)
    (join (p := cell) (o := 768) (a := 8) (b := 8)
    (join (p := cell) (o := 768) (a := 4) (b := 4)
    tile768 tile772) (join (p := cell) (o := 776) (a := 4) (b := 4)
    tile776 tile780)) (join (p := cell) (o := 784) (a := 8) (b := 8)
    (join (p := cell) (o := 784) (a := 4) (b := 4)
    tile784 tile788) (join (p := cell) (o := 792) (a := 4) (b := 4)
    tile792 tile796))) (join (p := cell) (o := 800) (a := 16) (b := 16)
    (join (p := cell) (o := 800) (a := 8) (b := 8)
    (join (p := cell) (o := 800) (a := 4) (b := 4)
    tile800 tile804) (join (p := cell) (o := 808) (a := 4) (b := 4)
    tile808 tile812)) (join (p := cell) (o := 816) (a := 8) (b := 8)
    (join (p := cell) (o := 816) (a := 4) (b := 4)
    tile816 tile820) (join (p := cell) (o := 824) (a := 4) (b := 4)
    tile824 tile828))))

end DeletionCapacity.Upper.High
