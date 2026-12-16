import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t704 : ∀ j : Fin 4, cell (704+j.val) :=
  tile sound 704 4 (by decide +kernel)
private theorem t708 : ∀ j : Fin 4, cell (708+j.val) :=
  tile sound 708 4 (by decide +kernel)
private theorem t712 : ∀ j : Fin 4, cell (712+j.val) :=
  tile sound 712 4 (by decide +kernel)
private theorem t716 : ∀ j : Fin 4, cell (716+j.val) :=
  tile sound 716 4 (by decide +kernel)
private theorem t720 : ∀ j : Fin 4, cell (720+j.val) :=
  tile sound 720 4 (by decide +kernel)
private theorem t724 : ∀ j : Fin 4, cell (724+j.val) :=
  tile sound 724 4 (by decide +kernel)
private theorem t728 : ∀ j : Fin 4, cell (728+j.val) :=
  tile sound 728 4 (by decide +kernel)
private theorem t732 : ∀ j : Fin 4, cell (732+j.val) :=
  tile sound 732 4 (by decide +kernel)
private theorem t736 : ∀ j : Fin 4, cell (736+j.val) :=
  tile sound 736 4 (by decide +kernel)
private theorem t740 : ∀ j : Fin 4, cell (740+j.val) :=
  tile sound 740 4 (by decide +kernel)
private theorem t744 : ∀ j : Fin 4, cell (744+j.val) :=
  tile sound 744 4 (by decide +kernel)
private theorem t748 : ∀ j : Fin 4, cell (748+j.val) :=
  tile sound 748 4 (by decide +kernel)
private theorem t752 : ∀ j : Fin 4, cell (752+j.val) :=
  tile sound 752 4 (by decide +kernel)
private theorem t756 : ∀ j : Fin 4, cell (756+j.val) :=
  tile sound 756 4 (by decide +kernel)
private theorem t760 : ∀ j : Fin 4, cell (760+j.val) :=
  tile sound 760 4 (by decide +kernel)
private theorem t764 : ∀ j : Fin 4, cell (764+j.val) :=
  tile sound 764 4 (by decide +kernel)

theorem rows704 : ∀ j : Fin 64, cell (704+j.val) :=
  (join (p := cell) (o := 704) (a := 32) (b := 32)
    (join (p := cell) (o := 704) (a := 16) (b := 16)
    (join (p := cell) (o := 704) (a := 8) (b := 8)
    (join (p := cell) (o := 704) (a := 4) (b := 4)
    t704 t708) (join (p := cell) (o := 712) (a := 4) (b := 4)
    t712 t716)) (join (p := cell) (o := 720) (a := 8) (b := 8)
    (join (p := cell) (o := 720) (a := 4) (b := 4)
    t720 t724) (join (p := cell) (o := 728) (a := 4) (b := 4)
    t728 t732))) (join (p := cell) (o := 736) (a := 16) (b := 16)
    (join (p := cell) (o := 736) (a := 8) (b := 8)
    (join (p := cell) (o := 736) (a := 4) (b := 4)
    t736 t740) (join (p := cell) (o := 744) (a := 4) (b := 4)
    t744 t748)) (join (p := cell) (o := 752) (a := 8) (b := 8)
    (join (p := cell) (o := 752) (a := 4) (b := 4)
    t752 t756) (join (p := cell) (o := 760) (a := 4) (b := 4)
    t760 t764))))

end DeletionCapacity.Upper.SmallDSharp05
