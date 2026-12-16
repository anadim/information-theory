import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t896 : ∀ j : Fin 4, cell (896+j.val) :=
  tile sound 896 4 (by decide +kernel)
private theorem t900 : ∀ j : Fin 4, cell (900+j.val) :=
  tile sound 900 4 (by decide +kernel)
private theorem t904 : ∀ j : Fin 4, cell (904+j.val) :=
  tile sound 904 4 (by decide +kernel)
private theorem t908 : ∀ j : Fin 4, cell (908+j.val) :=
  tile sound 908 4 (by decide +kernel)
private theorem t912 : ∀ j : Fin 4, cell (912+j.val) :=
  tile sound 912 4 (by decide +kernel)
private theorem t916 : ∀ j : Fin 4, cell (916+j.val) :=
  tile sound 916 4 (by decide +kernel)
private theorem t920 : ∀ j : Fin 4, cell (920+j.val) :=
  tile sound 920 4 (by decide +kernel)
private theorem t924 : ∀ j : Fin 4, cell (924+j.val) :=
  tile sound 924 4 (by decide +kernel)
private theorem t928 : ∀ j : Fin 4, cell (928+j.val) :=
  tile sound 928 4 (by decide +kernel)
private theorem t932 : ∀ j : Fin 4, cell (932+j.val) :=
  tile sound 932 4 (by decide +kernel)
private theorem t936 : ∀ j : Fin 4, cell (936+j.val) :=
  tile sound 936 4 (by decide +kernel)
private theorem t940 : ∀ j : Fin 4, cell (940+j.val) :=
  tile sound 940 4 (by decide +kernel)
private theorem t944 : ∀ j : Fin 4, cell (944+j.val) :=
  tile sound 944 4 (by decide +kernel)
private theorem t948 : ∀ j : Fin 4, cell (948+j.val) :=
  tile sound 948 4 (by decide +kernel)
private theorem t952 : ∀ j : Fin 4, cell (952+j.val) :=
  tile sound 952 4 (by decide +kernel)
private theorem t956 : ∀ j : Fin 4, cell (956+j.val) :=
  tile sound 956 4 (by decide +kernel)

theorem rows896 : ∀ j : Fin 64, cell (896+j.val) :=
  (join (p := cell) (o := 896) (a := 32) (b := 32)
    (join (p := cell) (o := 896) (a := 16) (b := 16)
    (join (p := cell) (o := 896) (a := 8) (b := 8)
    (join (p := cell) (o := 896) (a := 4) (b := 4)
    t896 t900) (join (p := cell) (o := 904) (a := 4) (b := 4)
    t904 t908)) (join (p := cell) (o := 912) (a := 8) (b := 8)
    (join (p := cell) (o := 912) (a := 4) (b := 4)
    t912 t916) (join (p := cell) (o := 920) (a := 4) (b := 4)
    t920 t924))) (join (p := cell) (o := 928) (a := 16) (b := 16)
    (join (p := cell) (o := 928) (a := 8) (b := 8)
    (join (p := cell) (o := 928) (a := 4) (b := 4)
    t928 t932) (join (p := cell) (o := 936) (a := 4) (b := 4)
    t936 t940)) (join (p := cell) (o := 944) (a := 8) (b := 8)
    (join (p := cell) (o := 944) (a := 4) (b := 4)
    t944 t948) (join (p := cell) (o := 952) (a := 4) (b := 4)
    t952 t956))))

end DeletionCapacity.Upper.SmallDSharp10
