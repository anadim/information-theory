import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t768 : ∀ j : Fin 4, cell (768+j.val) :=
  tile sound 768 4 (by decide +kernel)
private theorem t772 : ∀ j : Fin 4, cell (772+j.val) :=
  tile sound 772 4 (by decide +kernel)
private theorem t776 : ∀ j : Fin 4, cell (776+j.val) :=
  tile sound 776 4 (by decide +kernel)
private theorem t780 : ∀ j : Fin 4, cell (780+j.val) :=
  tile sound 780 4 (by decide +kernel)
private theorem t784 : ∀ j : Fin 4, cell (784+j.val) :=
  tile sound 784 4 (by decide +kernel)
private theorem t788 : ∀ j : Fin 4, cell (788+j.val) :=
  tile sound 788 4 (by decide +kernel)
private theorem t792 : ∀ j : Fin 4, cell (792+j.val) :=
  tile sound 792 4 (by decide +kernel)
private theorem t796 : ∀ j : Fin 4, cell (796+j.val) :=
  tile sound 796 4 (by decide +kernel)
private theorem t800 : ∀ j : Fin 4, cell (800+j.val) :=
  tile sound 800 4 (by decide +kernel)
private theorem t804 : ∀ j : Fin 4, cell (804+j.val) :=
  tile sound 804 4 (by decide +kernel)
private theorem t808 : ∀ j : Fin 4, cell (808+j.val) :=
  tile sound 808 4 (by decide +kernel)
private theorem t812 : ∀ j : Fin 4, cell (812+j.val) :=
  tile sound 812 4 (by decide +kernel)
private theorem t816 : ∀ j : Fin 4, cell (816+j.val) :=
  tile sound 816 4 (by decide +kernel)
private theorem t820 : ∀ j : Fin 4, cell (820+j.val) :=
  tile sound 820 4 (by decide +kernel)
private theorem t824 : ∀ j : Fin 4, cell (824+j.val) :=
  tile sound 824 4 (by decide +kernel)
private theorem t828 : ∀ j : Fin 4, cell (828+j.val) :=
  tile sound 828 4 (by decide +kernel)

theorem rows768 : ∀ j : Fin 64, cell (768+j.val) :=
  (join (p := cell) (o := 768) (a := 32) (b := 32)
    (join (p := cell) (o := 768) (a := 16) (b := 16)
    (join (p := cell) (o := 768) (a := 8) (b := 8)
    (join (p := cell) (o := 768) (a := 4) (b := 4)
    t768 t772) (join (p := cell) (o := 776) (a := 4) (b := 4)
    t776 t780)) (join (p := cell) (o := 784) (a := 8) (b := 8)
    (join (p := cell) (o := 784) (a := 4) (b := 4)
    t784 t788) (join (p := cell) (o := 792) (a := 4) (b := 4)
    t792 t796))) (join (p := cell) (o := 800) (a := 16) (b := 16)
    (join (p := cell) (o := 800) (a := 8) (b := 8)
    (join (p := cell) (o := 800) (a := 4) (b := 4)
    t800 t804) (join (p := cell) (o := 808) (a := 4) (b := 4)
    t808 t812)) (join (p := cell) (o := 816) (a := 8) (b := 8)
    (join (p := cell) (o := 816) (a := 4) (b := 4)
    t816 t820) (join (p := cell) (o := 824) (a := 4) (b := 4)
    t824 t828))))

end DeletionCapacity.Upper.SmallDSharp10
