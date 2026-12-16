import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3008 : ∀ j : Fin 4, cell (3008+j.val) :=
  tile sound 3008 4 (by decide +kernel)
private theorem t3012 : ∀ j : Fin 4, cell (3012+j.val) :=
  tile sound 3012 4 (by decide +kernel)
private theorem t3016 : ∀ j : Fin 4, cell (3016+j.val) :=
  tile sound 3016 4 (by decide +kernel)
private theorem t3020 : ∀ j : Fin 4, cell (3020+j.val) :=
  tile sound 3020 4 (by decide +kernel)
private theorem t3024 : ∀ j : Fin 4, cell (3024+j.val) :=
  tile sound 3024 4 (by decide +kernel)
private theorem t3028 : ∀ j : Fin 4, cell (3028+j.val) :=
  tile sound 3028 4 (by decide +kernel)
private theorem t3032 : ∀ j : Fin 4, cell (3032+j.val) :=
  tile sound 3032 4 (by decide +kernel)
private theorem t3036 : ∀ j : Fin 4, cell (3036+j.val) :=
  tile sound 3036 4 (by decide +kernel)
private theorem t3040 : ∀ j : Fin 4, cell (3040+j.val) :=
  tile sound 3040 4 (by decide +kernel)
private theorem t3044 : ∀ j : Fin 4, cell (3044+j.val) :=
  tile sound 3044 4 (by decide +kernel)
private theorem t3048 : ∀ j : Fin 4, cell (3048+j.val) :=
  tile sound 3048 4 (by decide +kernel)
private theorem t3052 : ∀ j : Fin 4, cell (3052+j.val) :=
  tile sound 3052 4 (by decide +kernel)
private theorem t3056 : ∀ j : Fin 4, cell (3056+j.val) :=
  tile sound 3056 4 (by decide +kernel)
private theorem t3060 : ∀ j : Fin 4, cell (3060+j.val) :=
  tile sound 3060 4 (by decide +kernel)
private theorem t3064 : ∀ j : Fin 4, cell (3064+j.val) :=
  tile sound 3064 4 (by decide +kernel)
private theorem t3068 : ∀ j : Fin 4, cell (3068+j.val) :=
  tile sound 3068 4 (by decide +kernel)

theorem rows3008 : ∀ j : Fin 64, cell (3008+j.val) :=
  (join (p := cell) (o := 3008) (a := 32) (b := 32)
    (join (p := cell) (o := 3008) (a := 16) (b := 16)
    (join (p := cell) (o := 3008) (a := 8) (b := 8)
    (join (p := cell) (o := 3008) (a := 4) (b := 4)
    t3008 t3012) (join (p := cell) (o := 3016) (a := 4) (b := 4)
    t3016 t3020)) (join (p := cell) (o := 3024) (a := 8) (b := 8)
    (join (p := cell) (o := 3024) (a := 4) (b := 4)
    t3024 t3028) (join (p := cell) (o := 3032) (a := 4) (b := 4)
    t3032 t3036))) (join (p := cell) (o := 3040) (a := 16) (b := 16)
    (join (p := cell) (o := 3040) (a := 8) (b := 8)
    (join (p := cell) (o := 3040) (a := 4) (b := 4)
    t3040 t3044) (join (p := cell) (o := 3048) (a := 4) (b := 4)
    t3048 t3052)) (join (p := cell) (o := 3056) (a := 8) (b := 8)
    (join (p := cell) (o := 3056) (a := 4) (b := 4)
    t3056 t3060) (join (p := cell) (o := 3064) (a := 4) (b := 4)
    t3064 t3068))))

end DeletionCapacity.Upper.SmallDSharp10
