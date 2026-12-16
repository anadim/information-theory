import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1920 : ∀ j : Fin 4, cell (1920+j.val) :=
  tile sound 1920 4 (by decide +kernel)
private theorem t1924 : ∀ j : Fin 4, cell (1924+j.val) :=
  tile sound 1924 4 (by decide +kernel)
private theorem t1928 : ∀ j : Fin 4, cell (1928+j.val) :=
  tile sound 1928 4 (by decide +kernel)
private theorem t1932 : ∀ j : Fin 4, cell (1932+j.val) :=
  tile sound 1932 4 (by decide +kernel)
private theorem t1936 : ∀ j : Fin 4, cell (1936+j.val) :=
  tile sound 1936 4 (by decide +kernel)
private theorem t1940 : ∀ j : Fin 4, cell (1940+j.val) :=
  tile sound 1940 4 (by decide +kernel)
private theorem t1944 : ∀ j : Fin 4, cell (1944+j.val) :=
  tile sound 1944 4 (by decide +kernel)
private theorem t1948 : ∀ j : Fin 4, cell (1948+j.val) :=
  tile sound 1948 4 (by decide +kernel)
private theorem t1952 : ∀ j : Fin 4, cell (1952+j.val) :=
  tile sound 1952 4 (by decide +kernel)
private theorem t1956 : ∀ j : Fin 4, cell (1956+j.val) :=
  tile sound 1956 4 (by decide +kernel)
private theorem t1960 : ∀ j : Fin 4, cell (1960+j.val) :=
  tile sound 1960 4 (by decide +kernel)
private theorem t1964 : ∀ j : Fin 4, cell (1964+j.val) :=
  tile sound 1964 4 (by decide +kernel)
private theorem t1968 : ∀ j : Fin 4, cell (1968+j.val) :=
  tile sound 1968 4 (by decide +kernel)
private theorem t1972 : ∀ j : Fin 4, cell (1972+j.val) :=
  tile sound 1972 4 (by decide +kernel)
private theorem t1976 : ∀ j : Fin 4, cell (1976+j.val) :=
  tile sound 1976 4 (by decide +kernel)
private theorem t1980 : ∀ j : Fin 4, cell (1980+j.val) :=
  tile sound 1980 4 (by decide +kernel)

theorem rows1920 : ∀ j : Fin 64, cell (1920+j.val) :=
  (join (p := cell) (o := 1920) (a := 32) (b := 32)
    (join (p := cell) (o := 1920) (a := 16) (b := 16)
    (join (p := cell) (o := 1920) (a := 8) (b := 8)
    (join (p := cell) (o := 1920) (a := 4) (b := 4)
    t1920 t1924) (join (p := cell) (o := 1928) (a := 4) (b := 4)
    t1928 t1932)) (join (p := cell) (o := 1936) (a := 8) (b := 8)
    (join (p := cell) (o := 1936) (a := 4) (b := 4)
    t1936 t1940) (join (p := cell) (o := 1944) (a := 4) (b := 4)
    t1944 t1948))) (join (p := cell) (o := 1952) (a := 16) (b := 16)
    (join (p := cell) (o := 1952) (a := 8) (b := 8)
    (join (p := cell) (o := 1952) (a := 4) (b := 4)
    t1952 t1956) (join (p := cell) (o := 1960) (a := 4) (b := 4)
    t1960 t1964)) (join (p := cell) (o := 1968) (a := 8) (b := 8)
    (join (p := cell) (o := 1968) (a := 4) (b := 4)
    t1968 t1972) (join (p := cell) (o := 1976) (a := 4) (b := 4)
    t1976 t1980))))

end DeletionCapacity.Upper.SmallDSharp05
