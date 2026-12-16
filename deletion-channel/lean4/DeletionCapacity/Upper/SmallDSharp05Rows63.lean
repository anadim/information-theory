import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t4032 : ∀ j : Fin 4, cell (4032+j.val) :=
  tile sound 4032 4 (by decide +kernel)
private theorem t4036 : ∀ j : Fin 4, cell (4036+j.val) :=
  tile sound 4036 4 (by decide +kernel)
private theorem t4040 : ∀ j : Fin 4, cell (4040+j.val) :=
  tile sound 4040 4 (by decide +kernel)
private theorem t4044 : ∀ j : Fin 4, cell (4044+j.val) :=
  tile sound 4044 4 (by decide +kernel)
private theorem t4048 : ∀ j : Fin 4, cell (4048+j.val) :=
  tile sound 4048 4 (by decide +kernel)
private theorem t4052 : ∀ j : Fin 4, cell (4052+j.val) :=
  tile sound 4052 4 (by decide +kernel)
private theorem t4056 : ∀ j : Fin 4, cell (4056+j.val) :=
  tile sound 4056 4 (by decide +kernel)
private theorem t4060 : ∀ j : Fin 4, cell (4060+j.val) :=
  tile sound 4060 4 (by decide +kernel)
private theorem t4064 : ∀ j : Fin 4, cell (4064+j.val) :=
  tile sound 4064 4 (by decide +kernel)
private theorem t4068 : ∀ j : Fin 4, cell (4068+j.val) :=
  tile sound 4068 4 (by decide +kernel)
private theorem t4072 : ∀ j : Fin 4, cell (4072+j.val) :=
  tile sound 4072 4 (by decide +kernel)
private theorem t4076 : ∀ j : Fin 4, cell (4076+j.val) :=
  tile sound 4076 4 (by decide +kernel)
private theorem t4080 : ∀ j : Fin 4, cell (4080+j.val) :=
  tile sound 4080 4 (by decide +kernel)
private theorem t4084 : ∀ j : Fin 4, cell (4084+j.val) :=
  tile sound 4084 4 (by decide +kernel)
private theorem t4088 : ∀ j : Fin 4, cell (4088+j.val) :=
  tile sound 4088 4 (by decide +kernel)
private theorem t4092 : ∀ j : Fin 4, cell (4092+j.val) :=
  tile sound 4092 4 (by decide +kernel)

theorem rows4032 : ∀ j : Fin 64, cell (4032+j.val) :=
  (join (p := cell) (o := 4032) (a := 32) (b := 32)
    (join (p := cell) (o := 4032) (a := 16) (b := 16)
    (join (p := cell) (o := 4032) (a := 8) (b := 8)
    (join (p := cell) (o := 4032) (a := 4) (b := 4)
    t4032 t4036) (join (p := cell) (o := 4040) (a := 4) (b := 4)
    t4040 t4044)) (join (p := cell) (o := 4048) (a := 8) (b := 8)
    (join (p := cell) (o := 4048) (a := 4) (b := 4)
    t4048 t4052) (join (p := cell) (o := 4056) (a := 4) (b := 4)
    t4056 t4060))) (join (p := cell) (o := 4064) (a := 16) (b := 16)
    (join (p := cell) (o := 4064) (a := 8) (b := 8)
    (join (p := cell) (o := 4064) (a := 4) (b := 4)
    t4064 t4068) (join (p := cell) (o := 4072) (a := 4) (b := 4)
    t4072 t4076)) (join (p := cell) (o := 4080) (a := 8) (b := 8)
    (join (p := cell) (o := 4080) (a := 4) (b := 4)
    t4080 t4084) (join (p := cell) (o := 4088) (a := 4) (b := 4)
    t4088 t4092))))

end DeletionCapacity.Upper.SmallDSharp05
