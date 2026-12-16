import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2816 : ∀ j : Fin 4, cell (2816 + j.val) :=
  tile sound 2816 4 (by decide +kernel)
private theorem tile2820 : ∀ j : Fin 4, cell (2820 + j.val) :=
  tile sound 2820 4 (by decide +kernel)
private theorem tile2824 : ∀ j : Fin 4, cell (2824 + j.val) :=
  tile sound 2824 4 (by decide +kernel)
private theorem tile2828 : ∀ j : Fin 4, cell (2828 + j.val) :=
  tile sound 2828 4 (by decide +kernel)
private theorem tile2832 : ∀ j : Fin 4, cell (2832 + j.val) :=
  tile sound 2832 4 (by decide +kernel)
private theorem tile2836 : ∀ j : Fin 4, cell (2836 + j.val) :=
  tile sound 2836 4 (by decide +kernel)
private theorem tile2840 : ∀ j : Fin 4, cell (2840 + j.val) :=
  tile sound 2840 4 (by decide +kernel)
private theorem tile2844 : ∀ j : Fin 4, cell (2844 + j.val) :=
  tile sound 2844 4 (by decide +kernel)
private theorem tile2848 : ∀ j : Fin 4, cell (2848 + j.val) :=
  tile sound 2848 4 (by decide +kernel)
private theorem tile2852 : ∀ j : Fin 4, cell (2852 + j.val) :=
  tile sound 2852 4 (by decide +kernel)
private theorem tile2856 : ∀ j : Fin 4, cell (2856 + j.val) :=
  tile sound 2856 4 (by decide +kernel)
private theorem tile2860 : ∀ j : Fin 4, cell (2860 + j.val) :=
  tile sound 2860 4 (by decide +kernel)
private theorem tile2864 : ∀ j : Fin 4, cell (2864 + j.val) :=
  tile sound 2864 4 (by decide +kernel)
private theorem tile2868 : ∀ j : Fin 4, cell (2868 + j.val) :=
  tile sound 2868 4 (by decide +kernel)
private theorem tile2872 : ∀ j : Fin 4, cell (2872 + j.val) :=
  tile sound 2872 4 (by decide +kernel)
private theorem tile2876 : ∀ j : Fin 4, cell (2876 + j.val) :=
  tile sound 2876 4 (by decide +kernel)

theorem block2816 : ∀ j : Fin 64, cell (2816 + j.val) :=
  (join (p := cell) (o := 2816) (a := 32) (b := 32)
    (join (p := cell) (o := 2816) (a := 16) (b := 16)
    (join (p := cell) (o := 2816) (a := 8) (b := 8)
    (join (p := cell) (o := 2816) (a := 4) (b := 4)
    tile2816 tile2820) (join (p := cell) (o := 2824) (a := 4) (b := 4)
    tile2824 tile2828)) (join (p := cell) (o := 2832) (a := 8) (b := 8)
    (join (p := cell) (o := 2832) (a := 4) (b := 4)
    tile2832 tile2836) (join (p := cell) (o := 2840) (a := 4) (b := 4)
    tile2840 tile2844))) (join (p := cell) (o := 2848) (a := 16) (b := 16)
    (join (p := cell) (o := 2848) (a := 8) (b := 8)
    (join (p := cell) (o := 2848) (a := 4) (b := 4)
    tile2848 tile2852) (join (p := cell) (o := 2856) (a := 4) (b := 4)
    tile2856 tile2860)) (join (p := cell) (o := 2864) (a := 8) (b := 8)
    (join (p := cell) (o := 2864) (a := 4) (b := 4)
    tile2864 tile2868) (join (p := cell) (o := 2872) (a := 4) (b := 4)
    tile2872 tile2876))))

end DeletionCapacity.Upper.High
