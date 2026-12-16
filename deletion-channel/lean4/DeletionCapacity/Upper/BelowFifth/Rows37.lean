import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t4736 : ∀ j : Fin 8, cell (4736+j.val) :=
  tile wide_sound 4736 8 (by decide +kernel)
private theorem t4744 : ∀ j : Fin 8, cell (4744+j.val) :=
  tile wide_sound 4744 8 (by decide +kernel)
private theorem t4752 : ∀ j : Fin 8, cell (4752+j.val) :=
  tile wide_sound 4752 8 (by decide +kernel)
private theorem t4760 : ∀ j : Fin 8, cell (4760+j.val) :=
  tile wide_sound 4760 8 (by decide +kernel)
private theorem t4768 : ∀ j : Fin 8, cell (4768+j.val) :=
  tile wide_sound 4768 8 (by decide +kernel)
private theorem t4776 : ∀ j : Fin 8, cell (4776+j.val) :=
  tile wide_sound 4776 8 (by decide +kernel)
private theorem t4784 : ∀ j : Fin 8, cell (4784+j.val) :=
  tile wide_sound 4784 8 (by decide +kernel)
private theorem t4792 : ∀ j : Fin 8, cell (4792+j.val) :=
  tile wide_sound 4792 8 (by decide +kernel)
private theorem t4800 : ∀ j : Fin 8, cell (4800+j.val) :=
  tile wide_sound 4800 8 (by decide +kernel)
private theorem t4808 : ∀ j : Fin 8, cell (4808+j.val) :=
  tile wide_sound 4808 8 (by decide +kernel)
private theorem t4816 : ∀ j : Fin 8, cell (4816+j.val) :=
  tile wide_sound 4816 8 (by decide +kernel)
private theorem t4824 : ∀ j : Fin 8, cell (4824+j.val) :=
  tile wide_sound 4824 8 (by decide +kernel)
private theorem t4832 : ∀ j : Fin 8, cell (4832+j.val) :=
  tile wide_sound 4832 8 (by decide +kernel)
private theorem t4840 : ∀ j : Fin 8, cell (4840+j.val) :=
  tile wide_sound 4840 8 (by decide +kernel)
private theorem t4848 : ∀ j : Fin 8, cell (4848+j.val) :=
  tile wide_sound 4848 8 (by decide +kernel)
private theorem t4856 : ∀ j : Fin 8, cell (4856+j.val) :=
  tile wide_sound 4856 8 (by decide +kernel)

theorem rows4736 : ∀ j : Fin 128, cell (4736+j.val) :=
  (join (p := cell) (o := 4736) (a := 64) (b := 64)
    (join (p := cell) (o := 4736) (a := 32) (b := 32)
    (join (p := cell) (o := 4736) (a := 16) (b := 16)
    (join (p := cell) (o := 4736) (a := 8) (b := 8)
    t4736 t4744) (join (p := cell) (o := 4752) (a := 8) (b := 8)
    t4752 t4760)) (join (p := cell) (o := 4768) (a := 16) (b := 16)
    (join (p := cell) (o := 4768) (a := 8) (b := 8)
    t4768 t4776) (join (p := cell) (o := 4784) (a := 8) (b := 8)
    t4784 t4792))) (join (p := cell) (o := 4800) (a := 32) (b := 32)
    (join (p := cell) (o := 4800) (a := 16) (b := 16)
    (join (p := cell) (o := 4800) (a := 8) (b := 8)
    t4800 t4808) (join (p := cell) (o := 4816) (a := 8) (b := 8)
    t4816 t4824)) (join (p := cell) (o := 4832) (a := 16) (b := 16)
    (join (p := cell) (o := 4832) (a := 8) (b := 8)
    t4832 t4840) (join (p := cell) (o := 4848) (a := 8) (b := 8)
    t4848 t4856))))

end DeletionCapacity.Upper.BelowFifth
