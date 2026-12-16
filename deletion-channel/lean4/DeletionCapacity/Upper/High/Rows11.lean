import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile704 : ∀ j : Fin 4, cell (704 + j.val) :=
  tile sound 704 4 (by decide +kernel)
private theorem tile708 : ∀ j : Fin 4, cell (708 + j.val) :=
  tile sound 708 4 (by decide +kernel)
private theorem tile712 : ∀ j : Fin 4, cell (712 + j.val) :=
  tile sound 712 4 (by decide +kernel)
private theorem tile716 : ∀ j : Fin 4, cell (716 + j.val) :=
  tile sound 716 4 (by decide +kernel)
private theorem tile720 : ∀ j : Fin 4, cell (720 + j.val) :=
  tile sound 720 4 (by decide +kernel)
private theorem tile724 : ∀ j : Fin 4, cell (724 + j.val) :=
  tile sound 724 4 (by decide +kernel)
private theorem tile728 : ∀ j : Fin 4, cell (728 + j.val) :=
  tile sound 728 4 (by decide +kernel)
private theorem tile732 : ∀ j : Fin 4, cell (732 + j.val) :=
  tile sound 732 4 (by decide +kernel)
private theorem tile736 : ∀ j : Fin 4, cell (736 + j.val) :=
  tile sound 736 4 (by decide +kernel)
private theorem tile740 : ∀ j : Fin 4, cell (740 + j.val) :=
  tile sound 740 4 (by decide +kernel)
private theorem tile744 : ∀ j : Fin 4, cell (744 + j.val) :=
  tile sound 744 4 (by decide +kernel)
private theorem tile748 : ∀ j : Fin 4, cell (748 + j.val) :=
  tile sound 748 4 (by decide +kernel)
private theorem tile752 : ∀ j : Fin 4, cell (752 + j.val) :=
  tile sound 752 4 (by decide +kernel)
private theorem tile756 : ∀ j : Fin 4, cell (756 + j.val) :=
  tile sound 756 4 (by decide +kernel)
private theorem tile760 : ∀ j : Fin 4, cell (760 + j.val) :=
  tile sound 760 4 (by decide +kernel)
private theorem tile764 : ∀ j : Fin 4, cell (764 + j.val) :=
  tile sound 764 4 (by decide +kernel)

theorem block704 : ∀ j : Fin 64, cell (704 + j.val) :=
  (join (p := cell) (o := 704) (a := 32) (b := 32)
    (join (p := cell) (o := 704) (a := 16) (b := 16)
    (join (p := cell) (o := 704) (a := 8) (b := 8)
    (join (p := cell) (o := 704) (a := 4) (b := 4)
    tile704 tile708) (join (p := cell) (o := 712) (a := 4) (b := 4)
    tile712 tile716)) (join (p := cell) (o := 720) (a := 8) (b := 8)
    (join (p := cell) (o := 720) (a := 4) (b := 4)
    tile720 tile724) (join (p := cell) (o := 728) (a := 4) (b := 4)
    tile728 tile732))) (join (p := cell) (o := 736) (a := 16) (b := 16)
    (join (p := cell) (o := 736) (a := 8) (b := 8)
    (join (p := cell) (o := 736) (a := 4) (b := 4)
    tile736 tile740) (join (p := cell) (o := 744) (a := 4) (b := 4)
    tile744 tile748)) (join (p := cell) (o := 752) (a := 8) (b := 8)
    (join (p := cell) (o := 752) (a := 4) (b := 4)
    tile752 tile756) (join (p := cell) (o := 760) (a := 4) (b := 4)
    tile760 tile764))))

end DeletionCapacity.Upper.High
