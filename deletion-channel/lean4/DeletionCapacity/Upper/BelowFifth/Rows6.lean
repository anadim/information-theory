import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t768 : ∀ j : Fin 8, cell (768+j.val) :=
  tile packed_sound 768 8 (by decide +kernel)
private theorem t776 : ∀ j : Fin 8, cell (776+j.val) :=
  tile packed_sound 776 8 (by decide +kernel)
private theorem t784 : ∀ j : Fin 8, cell (784+j.val) :=
  tile packed_sound 784 8 (by decide +kernel)
private theorem t792 : ∀ j : Fin 8, cell (792+j.val) :=
  tile packed_sound 792 8 (by decide +kernel)
private theorem t800 : ∀ j : Fin 8, cell (800+j.val) :=
  tile packed_sound 800 8 (by decide +kernel)
private theorem t808 : ∀ j : Fin 8, cell (808+j.val) :=
  tile packed_sound 808 8 (by decide +kernel)
private theorem t816 : ∀ j : Fin 8, cell (816+j.val) :=
  tile packed_sound 816 8 (by decide +kernel)
private theorem t824 : ∀ j : Fin 8, cell (824+j.val) :=
  tile packed_sound 824 8 (by decide +kernel)
private theorem t832 : ∀ j : Fin 8, cell (832+j.val) :=
  tile packed_sound 832 8 (by decide +kernel)
private theorem t840 : ∀ j : Fin 8, cell (840+j.val) :=
  tile packed_sound 840 8 (by decide +kernel)
private theorem t848 : ∀ j : Fin 8, cell (848+j.val) :=
  tile packed_sound 848 8 (by decide +kernel)
private theorem t856 : ∀ j : Fin 8, cell (856+j.val) :=
  tile packed_sound 856 8 (by decide +kernel)
private theorem t864 : ∀ j : Fin 8, cell (864+j.val) :=
  tile packed_sound 864 8 (by decide +kernel)
private theorem t872 : ∀ j : Fin 8, cell (872+j.val) :=
  tile packed_sound 872 8 (by decide +kernel)
private theorem t880 : ∀ j : Fin 8, cell (880+j.val) :=
  tile packed_sound 880 8 (by decide +kernel)
private theorem t888 : ∀ j : Fin 8, cell (888+j.val) :=
  tile packed_sound 888 8 (by decide +kernel)

theorem rows768 : ∀ j : Fin 128, cell (768+j.val) :=
  (join (p := cell) (o := 768) (a := 64) (b := 64)
    (join (p := cell) (o := 768) (a := 32) (b := 32)
    (join (p := cell) (o := 768) (a := 16) (b := 16)
    (join (p := cell) (o := 768) (a := 8) (b := 8)
    t768 t776) (join (p := cell) (o := 784) (a := 8) (b := 8)
    t784 t792)) (join (p := cell) (o := 800) (a := 16) (b := 16)
    (join (p := cell) (o := 800) (a := 8) (b := 8)
    t800 t808) (join (p := cell) (o := 816) (a := 8) (b := 8)
    t816 t824))) (join (p := cell) (o := 832) (a := 32) (b := 32)
    (join (p := cell) (o := 832) (a := 16) (b := 16)
    (join (p := cell) (o := 832) (a := 8) (b := 8)
    t832 t840) (join (p := cell) (o := 848) (a := 8) (b := 8)
    t848 t856)) (join (p := cell) (o := 864) (a := 16) (b := 16)
    (join (p := cell) (o := 864) (a := 8) (b := 8)
    t864 t872) (join (p := cell) (o := 880) (a := 8) (b := 8)
    t880 t888))))

end DeletionCapacity.Upper.BelowFifth
