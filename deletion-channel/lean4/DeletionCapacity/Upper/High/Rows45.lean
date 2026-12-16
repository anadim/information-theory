import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2880 : ∀ j : Fin 4, cell (2880 + j.val) :=
  tile sound 2880 4 (by decide +kernel)
private theorem tile2884 : ∀ j : Fin 4, cell (2884 + j.val) :=
  tile sound 2884 4 (by decide +kernel)
private theorem tile2888 : ∀ j : Fin 4, cell (2888 + j.val) :=
  tile sound 2888 4 (by decide +kernel)
private theorem tile2892 : ∀ j : Fin 4, cell (2892 + j.val) :=
  tile sound 2892 4 (by decide +kernel)
private theorem tile2896 : ∀ j : Fin 4, cell (2896 + j.val) :=
  tile sound 2896 4 (by decide +kernel)
private theorem tile2900 : ∀ j : Fin 4, cell (2900 + j.val) :=
  tile sound 2900 4 (by decide +kernel)
private theorem tile2904 : ∀ j : Fin 4, cell (2904 + j.val) :=
  tile sound 2904 4 (by decide +kernel)
private theorem tile2908 : ∀ j : Fin 4, cell (2908 + j.val) :=
  tile sound 2908 4 (by decide +kernel)
private theorem tile2912 : ∀ j : Fin 4, cell (2912 + j.val) :=
  tile sound 2912 4 (by decide +kernel)
private theorem tile2916 : ∀ j : Fin 4, cell (2916 + j.val) :=
  tile sound 2916 4 (by decide +kernel)
private theorem tile2920 : ∀ j : Fin 4, cell (2920 + j.val) :=
  tile sound 2920 4 (by decide +kernel)
private theorem tile2924 : ∀ j : Fin 4, cell (2924 + j.val) :=
  tile sound 2924 4 (by decide +kernel)
private theorem tile2928 : ∀ j : Fin 4, cell (2928 + j.val) :=
  tile sound 2928 4 (by decide +kernel)
private theorem tile2932 : ∀ j : Fin 4, cell (2932 + j.val) :=
  tile sound 2932 4 (by decide +kernel)
private theorem tile2936 : ∀ j : Fin 4, cell (2936 + j.val) :=
  tile sound 2936 4 (by decide +kernel)
private theorem tile2940 : ∀ j : Fin 4, cell (2940 + j.val) :=
  tile sound 2940 4 (by decide +kernel)

theorem block2880 : ∀ j : Fin 64, cell (2880 + j.val) :=
  (join (p := cell) (o := 2880) (a := 32) (b := 32)
    (join (p := cell) (o := 2880) (a := 16) (b := 16)
    (join (p := cell) (o := 2880) (a := 8) (b := 8)
    (join (p := cell) (o := 2880) (a := 4) (b := 4)
    tile2880 tile2884) (join (p := cell) (o := 2888) (a := 4) (b := 4)
    tile2888 tile2892)) (join (p := cell) (o := 2896) (a := 8) (b := 8)
    (join (p := cell) (o := 2896) (a := 4) (b := 4)
    tile2896 tile2900) (join (p := cell) (o := 2904) (a := 4) (b := 4)
    tile2904 tile2908))) (join (p := cell) (o := 2912) (a := 16) (b := 16)
    (join (p := cell) (o := 2912) (a := 8) (b := 8)
    (join (p := cell) (o := 2912) (a := 4) (b := 4)
    tile2912 tile2916) (join (p := cell) (o := 2920) (a := 4) (b := 4)
    tile2920 tile2924)) (join (p := cell) (o := 2928) (a := 8) (b := 8)
    (join (p := cell) (o := 2928) (a := 4) (b := 4)
    tile2928 tile2932) (join (p := cell) (o := 2936) (a := 4) (b := 4)
    tile2936 tile2940))))

end DeletionCapacity.Upper.High
