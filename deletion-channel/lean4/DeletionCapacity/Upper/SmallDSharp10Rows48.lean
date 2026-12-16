import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3072 : ∀ j : Fin 4, cell (3072+j.val) :=
  tile sound 3072 4 (by decide +kernel)
private theorem t3076 : ∀ j : Fin 4, cell (3076+j.val) :=
  tile sound 3076 4 (by decide +kernel)
private theorem t3080 : ∀ j : Fin 4, cell (3080+j.val) :=
  tile sound 3080 4 (by decide +kernel)
private theorem t3084 : ∀ j : Fin 4, cell (3084+j.val) :=
  tile sound 3084 4 (by decide +kernel)
private theorem t3088 : ∀ j : Fin 4, cell (3088+j.val) :=
  tile sound 3088 4 (by decide +kernel)
private theorem t3092 : ∀ j : Fin 4, cell (3092+j.val) :=
  tile sound 3092 4 (by decide +kernel)
private theorem t3096 : ∀ j : Fin 4, cell (3096+j.val) :=
  tile sound 3096 4 (by decide +kernel)
private theorem t3100 : ∀ j : Fin 4, cell (3100+j.val) :=
  tile sound 3100 4 (by decide +kernel)
private theorem t3104 : ∀ j : Fin 4, cell (3104+j.val) :=
  tile sound 3104 4 (by decide +kernel)
private theorem t3108 : ∀ j : Fin 4, cell (3108+j.val) :=
  tile sound 3108 4 (by decide +kernel)
private theorem t3112 : ∀ j : Fin 4, cell (3112+j.val) :=
  tile sound 3112 4 (by decide +kernel)
private theorem t3116 : ∀ j : Fin 4, cell (3116+j.val) :=
  tile sound 3116 4 (by decide +kernel)
private theorem t3120 : ∀ j : Fin 4, cell (3120+j.val) :=
  tile sound 3120 4 (by decide +kernel)
private theorem t3124 : ∀ j : Fin 4, cell (3124+j.val) :=
  tile sound 3124 4 (by decide +kernel)
private theorem t3128 : ∀ j : Fin 4, cell (3128+j.val) :=
  tile sound 3128 4 (by decide +kernel)
private theorem t3132 : ∀ j : Fin 4, cell (3132+j.val) :=
  tile sound 3132 4 (by decide +kernel)

theorem rows3072 : ∀ j : Fin 64, cell (3072+j.val) :=
  (join (p := cell) (o := 3072) (a := 32) (b := 32)
    (join (p := cell) (o := 3072) (a := 16) (b := 16)
    (join (p := cell) (o := 3072) (a := 8) (b := 8)
    (join (p := cell) (o := 3072) (a := 4) (b := 4)
    t3072 t3076) (join (p := cell) (o := 3080) (a := 4) (b := 4)
    t3080 t3084)) (join (p := cell) (o := 3088) (a := 8) (b := 8)
    (join (p := cell) (o := 3088) (a := 4) (b := 4)
    t3088 t3092) (join (p := cell) (o := 3096) (a := 4) (b := 4)
    t3096 t3100))) (join (p := cell) (o := 3104) (a := 16) (b := 16)
    (join (p := cell) (o := 3104) (a := 8) (b := 8)
    (join (p := cell) (o := 3104) (a := 4) (b := 4)
    t3104 t3108) (join (p := cell) (o := 3112) (a := 4) (b := 4)
    t3112 t3116)) (join (p := cell) (o := 3120) (a := 8) (b := 8)
    (join (p := cell) (o := 3120) (a := 4) (b := 4)
    t3120 t3124) (join (p := cell) (o := 3128) (a := 4) (b := 4)
    t3128 t3132))))

end DeletionCapacity.Upper.SmallDSharp10
