import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5760 : ∀ j : Fin 8, cell (5760+j.val) :=
  tile wide_sound 5760 8 (by decide +kernel)
private theorem t5768 : ∀ j : Fin 8, cell (5768+j.val) :=
  tile wide_sound 5768 8 (by decide +kernel)
private theorem t5776 : ∀ j : Fin 8, cell (5776+j.val) :=
  tile wide_sound 5776 8 (by decide +kernel)
private theorem t5784 : ∀ j : Fin 8, cell (5784+j.val) :=
  tile wide_sound 5784 8 (by decide +kernel)
private theorem t5792 : ∀ j : Fin 8, cell (5792+j.val) :=
  tile wide_sound 5792 8 (by decide +kernel)
private theorem t5800 : ∀ j : Fin 8, cell (5800+j.val) :=
  tile wide_sound 5800 8 (by decide +kernel)
private theorem t5808 : ∀ j : Fin 8, cell (5808+j.val) :=
  tile wide_sound 5808 8 (by decide +kernel)
private theorem t5816 : ∀ j : Fin 8, cell (5816+j.val) :=
  tile wide_sound 5816 8 (by decide +kernel)
private theorem t5824 : ∀ j : Fin 8, cell (5824+j.val) :=
  tile wide_sound 5824 8 (by decide +kernel)
private theorem t5832 : ∀ j : Fin 8, cell (5832+j.val) :=
  tile wide_sound 5832 8 (by decide +kernel)
private theorem t5840 : ∀ j : Fin 8, cell (5840+j.val) :=
  tile wide_sound 5840 8 (by decide +kernel)
private theorem t5848 : ∀ j : Fin 8, cell (5848+j.val) :=
  tile wide_sound 5848 8 (by decide +kernel)
private theorem t5856 : ∀ j : Fin 8, cell (5856+j.val) :=
  tile wide_sound 5856 8 (by decide +kernel)
private theorem t5864 : ∀ j : Fin 8, cell (5864+j.val) :=
  tile wide_sound 5864 8 (by decide +kernel)
private theorem t5872 : ∀ j : Fin 8, cell (5872+j.val) :=
  tile wide_sound 5872 8 (by decide +kernel)
private theorem t5880 : ∀ j : Fin 8, cell (5880+j.val) :=
  tile wide_sound 5880 8 (by decide +kernel)

theorem rows5760 : ∀ j : Fin 128, cell (5760+j.val) :=
  (join (p := cell) (o := 5760) (a := 64) (b := 64)
    (join (p := cell) (o := 5760) (a := 32) (b := 32)
    (join (p := cell) (o := 5760) (a := 16) (b := 16)
    (join (p := cell) (o := 5760) (a := 8) (b := 8)
    t5760 t5768) (join (p := cell) (o := 5776) (a := 8) (b := 8)
    t5776 t5784)) (join (p := cell) (o := 5792) (a := 16) (b := 16)
    (join (p := cell) (o := 5792) (a := 8) (b := 8)
    t5792 t5800) (join (p := cell) (o := 5808) (a := 8) (b := 8)
    t5808 t5816))) (join (p := cell) (o := 5824) (a := 32) (b := 32)
    (join (p := cell) (o := 5824) (a := 16) (b := 16)
    (join (p := cell) (o := 5824) (a := 8) (b := 8)
    t5824 t5832) (join (p := cell) (o := 5840) (a := 8) (b := 8)
    t5840 t5848)) (join (p := cell) (o := 5856) (a := 16) (b := 16)
    (join (p := cell) (o := 5856) (a := 8) (b := 8)
    t5856 t5864) (join (p := cell) (o := 5872) (a := 8) (b := 8)
    t5872 t5880))))

end DeletionCapacity.Upper.BelowFifth
