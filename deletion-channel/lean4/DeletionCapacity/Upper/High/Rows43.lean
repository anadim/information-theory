import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2752 : ∀ j : Fin 4, cell (2752 + j.val) :=
  tile sound 2752 4 (by decide +kernel)
private theorem tile2756 : ∀ j : Fin 4, cell (2756 + j.val) :=
  tile sound 2756 4 (by decide +kernel)
private theorem tile2760 : ∀ j : Fin 4, cell (2760 + j.val) :=
  tile sound 2760 4 (by decide +kernel)
private theorem tile2764 : ∀ j : Fin 4, cell (2764 + j.val) :=
  tile sound 2764 4 (by decide +kernel)
private theorem tile2768 : ∀ j : Fin 4, cell (2768 + j.val) :=
  tile sound 2768 4 (by decide +kernel)
private theorem tile2772 : ∀ j : Fin 4, cell (2772 + j.val) :=
  tile sound 2772 4 (by decide +kernel)
private theorem tile2776 : ∀ j : Fin 4, cell (2776 + j.val) :=
  tile sound 2776 4 (by decide +kernel)
private theorem tile2780 : ∀ j : Fin 4, cell (2780 + j.val) :=
  tile sound 2780 4 (by decide +kernel)
private theorem tile2784 : ∀ j : Fin 4, cell (2784 + j.val) :=
  tile sound 2784 4 (by decide +kernel)
private theorem tile2788 : ∀ j : Fin 4, cell (2788 + j.val) :=
  tile sound 2788 4 (by decide +kernel)
private theorem tile2792 : ∀ j : Fin 4, cell (2792 + j.val) :=
  tile sound 2792 4 (by decide +kernel)
private theorem tile2796 : ∀ j : Fin 4, cell (2796 + j.val) :=
  tile sound 2796 4 (by decide +kernel)
private theorem tile2800 : ∀ j : Fin 4, cell (2800 + j.val) :=
  tile sound 2800 4 (by decide +kernel)
private theorem tile2804 : ∀ j : Fin 4, cell (2804 + j.val) :=
  tile sound 2804 4 (by decide +kernel)
private theorem tile2808 : ∀ j : Fin 4, cell (2808 + j.val) :=
  tile sound 2808 4 (by decide +kernel)
private theorem tile2812 : ∀ j : Fin 4, cell (2812 + j.val) :=
  tile sound 2812 4 (by decide +kernel)

theorem block2752 : ∀ j : Fin 64, cell (2752 + j.val) :=
  (join (p := cell) (o := 2752) (a := 32) (b := 32)
    (join (p := cell) (o := 2752) (a := 16) (b := 16)
    (join (p := cell) (o := 2752) (a := 8) (b := 8)
    (join (p := cell) (o := 2752) (a := 4) (b := 4)
    tile2752 tile2756) (join (p := cell) (o := 2760) (a := 4) (b := 4)
    tile2760 tile2764)) (join (p := cell) (o := 2768) (a := 8) (b := 8)
    (join (p := cell) (o := 2768) (a := 4) (b := 4)
    tile2768 tile2772) (join (p := cell) (o := 2776) (a := 4) (b := 4)
    tile2776 tile2780))) (join (p := cell) (o := 2784) (a := 16) (b := 16)
    (join (p := cell) (o := 2784) (a := 8) (b := 8)
    (join (p := cell) (o := 2784) (a := 4) (b := 4)
    tile2784 tile2788) (join (p := cell) (o := 2792) (a := 4) (b := 4)
    tile2792 tile2796)) (join (p := cell) (o := 2800) (a := 8) (b := 8)
    (join (p := cell) (o := 2800) (a := 4) (b := 4)
    tile2800 tile2804) (join (p := cell) (o := 2808) (a := 4) (b := 4)
    tile2808 tile2812))))

end DeletionCapacity.Upper.High
