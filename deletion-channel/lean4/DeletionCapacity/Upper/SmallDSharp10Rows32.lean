import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t2048 : ∀ j : Fin 4, cell (2048+j.val) :=
  tile sound 2048 4 (by decide +kernel)
private theorem t2052 : ∀ j : Fin 4, cell (2052+j.val) :=
  tile sound 2052 4 (by decide +kernel)
private theorem t2056 : ∀ j : Fin 4, cell (2056+j.val) :=
  tile sound 2056 4 (by decide +kernel)
private theorem t2060 : ∀ j : Fin 4, cell (2060+j.val) :=
  tile sound 2060 4 (by decide +kernel)
private theorem t2064 : ∀ j : Fin 4, cell (2064+j.val) :=
  tile sound 2064 4 (by decide +kernel)
private theorem t2068 : ∀ j : Fin 4, cell (2068+j.val) :=
  tile sound 2068 4 (by decide +kernel)
private theorem t2072 : ∀ j : Fin 4, cell (2072+j.val) :=
  tile sound 2072 4 (by decide +kernel)
private theorem t2076 : ∀ j : Fin 4, cell (2076+j.val) :=
  tile sound 2076 4 (by decide +kernel)
private theorem t2080 : ∀ j : Fin 4, cell (2080+j.val) :=
  tile sound 2080 4 (by decide +kernel)
private theorem t2084 : ∀ j : Fin 4, cell (2084+j.val) :=
  tile sound 2084 4 (by decide +kernel)
private theorem t2088 : ∀ j : Fin 4, cell (2088+j.val) :=
  tile sound 2088 4 (by decide +kernel)
private theorem t2092 : ∀ j : Fin 4, cell (2092+j.val) :=
  tile sound 2092 4 (by decide +kernel)
private theorem t2096 : ∀ j : Fin 4, cell (2096+j.val) :=
  tile sound 2096 4 (by decide +kernel)
private theorem t2100 : ∀ j : Fin 4, cell (2100+j.val) :=
  tile sound 2100 4 (by decide +kernel)
private theorem t2104 : ∀ j : Fin 4, cell (2104+j.val) :=
  tile sound 2104 4 (by decide +kernel)
private theorem t2108 : ∀ j : Fin 4, cell (2108+j.val) :=
  tile sound 2108 4 (by decide +kernel)

theorem rows2048 : ∀ j : Fin 64, cell (2048+j.val) :=
  (join (p := cell) (o := 2048) (a := 32) (b := 32)
    (join (p := cell) (o := 2048) (a := 16) (b := 16)
    (join (p := cell) (o := 2048) (a := 8) (b := 8)
    (join (p := cell) (o := 2048) (a := 4) (b := 4)
    t2048 t2052) (join (p := cell) (o := 2056) (a := 4) (b := 4)
    t2056 t2060)) (join (p := cell) (o := 2064) (a := 8) (b := 8)
    (join (p := cell) (o := 2064) (a := 4) (b := 4)
    t2064 t2068) (join (p := cell) (o := 2072) (a := 4) (b := 4)
    t2072 t2076))) (join (p := cell) (o := 2080) (a := 16) (b := 16)
    (join (p := cell) (o := 2080) (a := 8) (b := 8)
    (join (p := cell) (o := 2080) (a := 4) (b := 4)
    t2080 t2084) (join (p := cell) (o := 2088) (a := 4) (b := 4)
    t2088 t2092)) (join (p := cell) (o := 2096) (a := 8) (b := 8)
    (join (p := cell) (o := 2096) (a := 4) (b := 4)
    t2096 t2100) (join (p := cell) (o := 2104) (a := 4) (b := 4)
    t2104 t2108))))

end DeletionCapacity.Upper.SmallDSharp10
