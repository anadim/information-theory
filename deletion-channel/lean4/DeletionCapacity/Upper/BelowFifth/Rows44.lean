import DeletionCapacity.Upper.BelowFifth.WideCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t5632 : ∀ j : Fin 8, cell (5632+j.val) :=
  tile wide_sound 5632 8 (by decide +kernel)
private theorem t5640 : ∀ j : Fin 8, cell (5640+j.val) :=
  tile wide_sound 5640 8 (by decide +kernel)
private theorem t5648 : ∀ j : Fin 8, cell (5648+j.val) :=
  tile wide_sound 5648 8 (by decide +kernel)
private theorem t5656 : ∀ j : Fin 8, cell (5656+j.val) :=
  tile wide_sound 5656 8 (by decide +kernel)
private theorem t5664 : ∀ j : Fin 8, cell (5664+j.val) :=
  tile wide_sound 5664 8 (by decide +kernel)
private theorem t5672 : ∀ j : Fin 8, cell (5672+j.val) :=
  tile wide_sound 5672 8 (by decide +kernel)
private theorem t5680 : ∀ j : Fin 8, cell (5680+j.val) :=
  tile wide_sound 5680 8 (by decide +kernel)
private theorem t5688 : ∀ j : Fin 8, cell (5688+j.val) :=
  tile wide_sound 5688 8 (by decide +kernel)
private theorem t5696 : ∀ j : Fin 8, cell (5696+j.val) :=
  tile wide_sound 5696 8 (by decide +kernel)
private theorem t5704 : ∀ j : Fin 8, cell (5704+j.val) :=
  tile wide_sound 5704 8 (by decide +kernel)
private theorem t5712 : ∀ j : Fin 8, cell (5712+j.val) :=
  tile wide_sound 5712 8 (by decide +kernel)
private theorem t5720 : ∀ j : Fin 8, cell (5720+j.val) :=
  tile wide_sound 5720 8 (by decide +kernel)
private theorem t5728 : ∀ j : Fin 8, cell (5728+j.val) :=
  tile wide_sound 5728 8 (by decide +kernel)
private theorem t5736 : ∀ j : Fin 8, cell (5736+j.val) :=
  tile wide_sound 5736 8 (by decide +kernel)
private theorem t5744 : ∀ j : Fin 8, cell (5744+j.val) :=
  tile wide_sound 5744 8 (by decide +kernel)
private theorem t5752 : ∀ j : Fin 8, cell (5752+j.val) :=
  tile wide_sound 5752 8 (by decide +kernel)

theorem rows5632 : ∀ j : Fin 128, cell (5632+j.val) :=
  (join (p := cell) (o := 5632) (a := 64) (b := 64)
    (join (p := cell) (o := 5632) (a := 32) (b := 32)
    (join (p := cell) (o := 5632) (a := 16) (b := 16)
    (join (p := cell) (o := 5632) (a := 8) (b := 8)
    t5632 t5640) (join (p := cell) (o := 5648) (a := 8) (b := 8)
    t5648 t5656)) (join (p := cell) (o := 5664) (a := 16) (b := 16)
    (join (p := cell) (o := 5664) (a := 8) (b := 8)
    t5664 t5672) (join (p := cell) (o := 5680) (a := 8) (b := 8)
    t5680 t5688))) (join (p := cell) (o := 5696) (a := 32) (b := 32)
    (join (p := cell) (o := 5696) (a := 16) (b := 16)
    (join (p := cell) (o := 5696) (a := 8) (b := 8)
    t5696 t5704) (join (p := cell) (o := 5712) (a := 8) (b := 8)
    t5712 t5720)) (join (p := cell) (o := 5728) (a := 16) (b := 16)
    (join (p := cell) (o := 5728) (a := 8) (b := 8)
    t5728 t5736) (join (p := cell) (o := 5744) (a := 8) (b := 8)
    t5744 t5752))))

end DeletionCapacity.Upper.BelowFifth
