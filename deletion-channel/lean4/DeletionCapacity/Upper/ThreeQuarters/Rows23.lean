import DeletionCapacity.Upper.ThreeQuarters.Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2944 : ∀ j : Fin 8, cell (2944+j.val) :=
  tile sound 2944 8 (by decide +kernel)
private theorem t2952 : ∀ j : Fin 8, cell (2952+j.val) :=
  tile sound 2952 8 (by decide +kernel)
private theorem t2960 : ∀ j : Fin 8, cell (2960+j.val) :=
  tile sound 2960 8 (by decide +kernel)
private theorem t2968 : ∀ j : Fin 8, cell (2968+j.val) :=
  tile sound 2968 8 (by decide +kernel)
private theorem t2976 : ∀ j : Fin 8, cell (2976+j.val) :=
  tile sound 2976 8 (by decide +kernel)
private theorem t2984 : ∀ j : Fin 8, cell (2984+j.val) :=
  tile sound 2984 8 (by decide +kernel)
private theorem t2992 : ∀ j : Fin 8, cell (2992+j.val) :=
  tile sound 2992 8 (by decide +kernel)
private theorem t3000 : ∀ j : Fin 1, cell (3000+j.val) :=
  tile sound 3000 1 (by decide +kernel)

theorem rows2944 : ∀ j : Fin 57, cell (2944+j.val) :=
  (join (p := cell) (o := 2944) (a := 32) (b := 25)
    (join (p := cell) (o := 2944) (a := 16) (b := 16)
    (join (p := cell) (o := 2944) (a := 8) (b := 8)
    t2944 t2952) (join (p := cell) (o := 2960) (a := 8) (b := 8)
    t2960 t2968)) (join (p := cell) (o := 2976) (a := 16) (b := 9)
    (join (p := cell) (o := 2976) (a := 8) (b := 8)
    t2976 t2984) (join (p := cell) (o := 2992) (a := 8) (b := 1)
    t2992 t3000)))

end DeletionCapacity.Upper.ThreeQuarters
