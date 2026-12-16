import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5504 : ∀ j : Fin 8, cell (5504+j.val) :=
  tile wide_sound 5504 8 (by decide +kernel)
private theorem t5512 : ∀ j : Fin 8, cell (5512+j.val) :=
  tile wide_sound 5512 8 (by decide +kernel)
private theorem t5520 : ∀ j : Fin 8, cell (5520+j.val) :=
  tile wide_sound 5520 8 (by decide +kernel)
private theorem t5528 : ∀ j : Fin 8, cell (5528+j.val) :=
  tile wide_sound 5528 8 (by decide +kernel)
private theorem t5536 : ∀ j : Fin 8, cell (5536+j.val) :=
  tile wide_sound 5536 8 (by decide +kernel)
private theorem t5544 : ∀ j : Fin 8, cell (5544+j.val) :=
  tile wide_sound 5544 8 (by decide +kernel)
private theorem t5552 : ∀ j : Fin 8, cell (5552+j.val) :=
  tile wide_sound 5552 8 (by decide +kernel)
private theorem t5560 : ∀ j : Fin 8, cell (5560+j.val) :=
  tile wide_sound 5560 8 (by decide +kernel)
private theorem t5568 : ∀ j : Fin 8, cell (5568+j.val) :=
  tile wide_sound 5568 8 (by decide +kernel)
private theorem t5576 : ∀ j : Fin 8, cell (5576+j.val) :=
  tile wide_sound 5576 8 (by decide +kernel)
private theorem t5584 : ∀ j : Fin 8, cell (5584+j.val) :=
  tile wide_sound 5584 8 (by decide +kernel)
private theorem t5592 : ∀ j : Fin 8, cell (5592+j.val) :=
  tile wide_sound 5592 8 (by decide +kernel)
private theorem t5600 : ∀ j : Fin 8, cell (5600+j.val) :=
  tile wide_sound 5600 8 (by decide +kernel)
private theorem t5608 : ∀ j : Fin 8, cell (5608+j.val) :=
  tile wide_sound 5608 8 (by decide +kernel)
private theorem t5616 : ∀ j : Fin 8, cell (5616+j.val) :=
  tile wide_sound 5616 8 (by decide +kernel)
private theorem t5624 : ∀ j : Fin 8, cell (5624+j.val) :=
  tile wide_sound 5624 8 (by decide +kernel)

theorem rows5504 : ∀ j : Fin 128, cell (5504+j.val) :=
  (join (p := cell) (o := 5504) (a := 64) (b := 64)
    (join (p := cell) (o := 5504) (a := 32) (b := 32)
    (join (p := cell) (o := 5504) (a := 16) (b := 16)
    (join (p := cell) (o := 5504) (a := 8) (b := 8)
    t5504 t5512) (join (p := cell) (o := 5520) (a := 8) (b := 8)
    t5520 t5528)) (join (p := cell) (o := 5536) (a := 16) (b := 16)
    (join (p := cell) (o := 5536) (a := 8) (b := 8)
    t5536 t5544) (join (p := cell) (o := 5552) (a := 8) (b := 8)
    t5552 t5560))) (join (p := cell) (o := 5568) (a := 32) (b := 32)
    (join (p := cell) (o := 5568) (a := 16) (b := 16)
    (join (p := cell) (o := 5568) (a := 8) (b := 8)
    t5568 t5576) (join (p := cell) (o := 5584) (a := 8) (b := 8)
    t5584 t5592)) (join (p := cell) (o := 5600) (a := 16) (b := 16)
    (join (p := cell) (o := 5600) (a := 8) (b := 8)
    t5600 t5608) (join (p := cell) (o := 5616) (a := 8) (b := 8)
    t5616 t5624))))

end DeletionCapacity.Upper.BelowFifth
