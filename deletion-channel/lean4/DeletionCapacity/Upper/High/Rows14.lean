import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile896 : ∀ j : Fin 4, cell (896 + j.val) :=
  tile sound 896 4 (by decide +kernel)
private theorem tile900 : ∀ j : Fin 4, cell (900 + j.val) :=
  tile sound 900 4 (by decide +kernel)
private theorem tile904 : ∀ j : Fin 4, cell (904 + j.val) :=
  tile sound 904 4 (by decide +kernel)
private theorem tile908 : ∀ j : Fin 4, cell (908 + j.val) :=
  tile sound 908 4 (by decide +kernel)
private theorem tile912 : ∀ j : Fin 4, cell (912 + j.val) :=
  tile sound 912 4 (by decide +kernel)
private theorem tile916 : ∀ j : Fin 4, cell (916 + j.val) :=
  tile sound 916 4 (by decide +kernel)
private theorem tile920 : ∀ j : Fin 4, cell (920 + j.val) :=
  tile sound 920 4 (by decide +kernel)
private theorem tile924 : ∀ j : Fin 4, cell (924 + j.val) :=
  tile sound 924 4 (by decide +kernel)
private theorem tile928 : ∀ j : Fin 4, cell (928 + j.val) :=
  tile sound 928 4 (by decide +kernel)
private theorem tile932 : ∀ j : Fin 4, cell (932 + j.val) :=
  tile sound 932 4 (by decide +kernel)
private theorem tile936 : ∀ j : Fin 4, cell (936 + j.val) :=
  tile sound 936 4 (by decide +kernel)
private theorem tile940 : ∀ j : Fin 4, cell (940 + j.val) :=
  tile sound 940 4 (by decide +kernel)
private theorem tile944 : ∀ j : Fin 4, cell (944 + j.val) :=
  tile sound 944 4 (by decide +kernel)
private theorem tile948 : ∀ j : Fin 4, cell (948 + j.val) :=
  tile sound 948 4 (by decide +kernel)
private theorem tile952 : ∀ j : Fin 4, cell (952 + j.val) :=
  tile sound 952 4 (by decide +kernel)
private theorem tile956 : ∀ j : Fin 4, cell (956 + j.val) :=
  tile sound 956 4 (by decide +kernel)

theorem block896 : ∀ j : Fin 64, cell (896 + j.val) :=
  (join (p := cell) (o := 896) (a := 32) (b := 32)
    (join (p := cell) (o := 896) (a := 16) (b := 16)
    (join (p := cell) (o := 896) (a := 8) (b := 8)
    (join (p := cell) (o := 896) (a := 4) (b := 4)
    tile896 tile900) (join (p := cell) (o := 904) (a := 4) (b := 4)
    tile904 tile908)) (join (p := cell) (o := 912) (a := 8) (b := 8)
    (join (p := cell) (o := 912) (a := 4) (b := 4)
    tile912 tile916) (join (p := cell) (o := 920) (a := 4) (b := 4)
    tile920 tile924))) (join (p := cell) (o := 928) (a := 16) (b := 16)
    (join (p := cell) (o := 928) (a := 8) (b := 8)
    (join (p := cell) (o := 928) (a := 4) (b := 4)
    tile928 tile932) (join (p := cell) (o := 936) (a := 4) (b := 4)
    tile936 tile940)) (join (p := cell) (o := 944) (a := 8) (b := 8)
    (join (p := cell) (o := 944) (a := 4) (b := 4)
    tile944 tile948) (join (p := cell) (o := 952) (a := 4) (b := 4)
    tile952 tile956))))

end DeletionCapacity.Upper.High
