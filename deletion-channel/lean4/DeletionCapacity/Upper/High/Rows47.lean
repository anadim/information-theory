import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile3008 : ∀ j : Fin 4, cell (3008 + j.val) :=
  tile sound 3008 4 (by decide +kernel)
private theorem tile3012 : ∀ j : Fin 4, cell (3012 + j.val) :=
  tile sound 3012 4 (by decide +kernel)
private theorem tile3016 : ∀ j : Fin 4, cell (3016 + j.val) :=
  tile sound 3016 4 (by decide +kernel)
private theorem tile3020 : ∀ j : Fin 4, cell (3020 + j.val) :=
  tile sound 3020 4 (by decide +kernel)
private theorem tile3024 : ∀ j : Fin 4, cell (3024 + j.val) :=
  tile sound 3024 4 (by decide +kernel)
private theorem tile3028 : ∀ j : Fin 4, cell (3028 + j.val) :=
  tile sound 3028 4 (by decide +kernel)
private theorem tile3032 : ∀ j : Fin 4, cell (3032 + j.val) :=
  tile sound 3032 4 (by decide +kernel)
private theorem tile3036 : ∀ j : Fin 4, cell (3036 + j.val) :=
  tile sound 3036 4 (by decide +kernel)
private theorem tile3040 : ∀ j : Fin 4, cell (3040 + j.val) :=
  tile sound 3040 4 (by decide +kernel)
private theorem tile3044 : ∀ j : Fin 4, cell (3044 + j.val) :=
  tile sound 3044 4 (by decide +kernel)
private theorem tile3048 : ∀ j : Fin 4, cell (3048 + j.val) :=
  tile sound 3048 4 (by decide +kernel)
private theorem tile3052 : ∀ j : Fin 4, cell (3052 + j.val) :=
  tile sound 3052 4 (by decide +kernel)
private theorem tile3056 : ∀ j : Fin 4, cell (3056 + j.val) :=
  tile sound 3056 4 (by decide +kernel)
private theorem tile3060 : ∀ j : Fin 4, cell (3060 + j.val) :=
  tile sound 3060 4 (by decide +kernel)
private theorem tile3064 : ∀ j : Fin 4, cell (3064 + j.val) :=
  tile sound 3064 4 (by decide +kernel)
private theorem tile3068 : ∀ j : Fin 4, cell (3068 + j.val) :=
  tile sound 3068 4 (by decide +kernel)

theorem block3008 : ∀ j : Fin 64, cell (3008 + j.val) :=
  (join (p := cell) (o := 3008) (a := 32) (b := 32)
    (join (p := cell) (o := 3008) (a := 16) (b := 16)
    (join (p := cell) (o := 3008) (a := 8) (b := 8)
    (join (p := cell) (o := 3008) (a := 4) (b := 4)
    tile3008 tile3012) (join (p := cell) (o := 3016) (a := 4) (b := 4)
    tile3016 tile3020)) (join (p := cell) (o := 3024) (a := 8) (b := 8)
    (join (p := cell) (o := 3024) (a := 4) (b := 4)
    tile3024 tile3028) (join (p := cell) (o := 3032) (a := 4) (b := 4)
    tile3032 tile3036))) (join (p := cell) (o := 3040) (a := 16) (b := 16)
    (join (p := cell) (o := 3040) (a := 8) (b := 8)
    (join (p := cell) (o := 3040) (a := 4) (b := 4)
    tile3040 tile3044) (join (p := cell) (o := 3048) (a := 4) (b := 4)
    tile3048 tile3052)) (join (p := cell) (o := 3056) (a := 8) (b := 8)
    (join (p := cell) (o := 3056) (a := 4) (b := 4)
    tile3056 tile3060) (join (p := cell) (o := 3064) (a := 4) (b := 4)
    tile3064 tile3068))))

end DeletionCapacity.Upper.High
