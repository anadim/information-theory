import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile960 : ∀ j : Fin 4, cell (960 + j.val) :=
  tile sound 960 4 (by decide +kernel)
private theorem tile964 : ∀ j : Fin 4, cell (964 + j.val) :=
  tile sound 964 4 (by decide +kernel)
private theorem tile968 : ∀ j : Fin 4, cell (968 + j.val) :=
  tile sound 968 4 (by decide +kernel)
private theorem tile972 : ∀ j : Fin 4, cell (972 + j.val) :=
  tile sound 972 4 (by decide +kernel)
private theorem tile976 : ∀ j : Fin 4, cell (976 + j.val) :=
  tile sound 976 4 (by decide +kernel)
private theorem tile980 : ∀ j : Fin 4, cell (980 + j.val) :=
  tile sound 980 4 (by decide +kernel)
private theorem tile984 : ∀ j : Fin 4, cell (984 + j.val) :=
  tile sound 984 4 (by decide +kernel)
private theorem tile988 : ∀ j : Fin 4, cell (988 + j.val) :=
  tile sound 988 4 (by decide +kernel)
private theorem tile992 : ∀ j : Fin 4, cell (992 + j.val) :=
  tile sound 992 4 (by decide +kernel)
private theorem tile996 : ∀ j : Fin 4, cell (996 + j.val) :=
  tile sound 996 4 (by decide +kernel)
private theorem tile1000 : ∀ j : Fin 4, cell (1000 + j.val) :=
  tile sound 1000 4 (by decide +kernel)
private theorem tile1004 : ∀ j : Fin 4, cell (1004 + j.val) :=
  tile sound 1004 4 (by decide +kernel)
private theorem tile1008 : ∀ j : Fin 4, cell (1008 + j.val) :=
  tile sound 1008 4 (by decide +kernel)
private theorem tile1012 : ∀ j : Fin 4, cell (1012 + j.val) :=
  tile sound 1012 4 (by decide +kernel)
private theorem tile1016 : ∀ j : Fin 4, cell (1016 + j.val) :=
  tile sound 1016 4 (by decide +kernel)
private theorem tile1020 : ∀ j : Fin 4, cell (1020 + j.val) :=
  tile sound 1020 4 (by decide +kernel)

theorem block960 : ∀ j : Fin 64, cell (960 + j.val) :=
  (join (p := cell) (o := 960) (a := 32) (b := 32)
    (join (p := cell) (o := 960) (a := 16) (b := 16)
    (join (p := cell) (o := 960) (a := 8) (b := 8)
    (join (p := cell) (o := 960) (a := 4) (b := 4)
    tile960 tile964) (join (p := cell) (o := 968) (a := 4) (b := 4)
    tile968 tile972)) (join (p := cell) (o := 976) (a := 8) (b := 8)
    (join (p := cell) (o := 976) (a := 4) (b := 4)
    tile976 tile980) (join (p := cell) (o := 984) (a := 4) (b := 4)
    tile984 tile988))) (join (p := cell) (o := 992) (a := 16) (b := 16)
    (join (p := cell) (o := 992) (a := 8) (b := 8)
    (join (p := cell) (o := 992) (a := 4) (b := 4)
    tile992 tile996) (join (p := cell) (o := 1000) (a := 4) (b := 4)
    tile1000 tile1004)) (join (p := cell) (o := 1008) (a := 8) (b := 8)
    (join (p := cell) (o := 1008) (a := 4) (b := 4)
    tile1008 tile1012) (join (p := cell) (o := 1016) (a := 4) (b := 4)
    tile1016 tile1020))))

end DeletionCapacity.Upper.High
