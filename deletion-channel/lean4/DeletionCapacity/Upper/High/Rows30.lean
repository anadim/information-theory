import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1920 : ∀ j : Fin 4, cell (1920 + j.val) :=
  tile sound 1920 4 (by decide +kernel)
private theorem tile1924 : ∀ j : Fin 4, cell (1924 + j.val) :=
  tile sound 1924 4 (by decide +kernel)
private theorem tile1928 : ∀ j : Fin 4, cell (1928 + j.val) :=
  tile sound 1928 4 (by decide +kernel)
private theorem tile1932 : ∀ j : Fin 4, cell (1932 + j.val) :=
  tile sound 1932 4 (by decide +kernel)
private theorem tile1936 : ∀ j : Fin 4, cell (1936 + j.val) :=
  tile sound 1936 4 (by decide +kernel)
private theorem tile1940 : ∀ j : Fin 4, cell (1940 + j.val) :=
  tile sound 1940 4 (by decide +kernel)
private theorem tile1944 : ∀ j : Fin 4, cell (1944 + j.val) :=
  tile sound 1944 4 (by decide +kernel)
private theorem tile1948 : ∀ j : Fin 4, cell (1948 + j.val) :=
  tile sound 1948 4 (by decide +kernel)
private theorem tile1952 : ∀ j : Fin 4, cell (1952 + j.val) :=
  tile sound 1952 4 (by decide +kernel)
private theorem tile1956 : ∀ j : Fin 4, cell (1956 + j.val) :=
  tile sound 1956 4 (by decide +kernel)
private theorem tile1960 : ∀ j : Fin 4, cell (1960 + j.val) :=
  tile sound 1960 4 (by decide +kernel)
private theorem tile1964 : ∀ j : Fin 4, cell (1964 + j.val) :=
  tile sound 1964 4 (by decide +kernel)
private theorem tile1968 : ∀ j : Fin 4, cell (1968 + j.val) :=
  tile sound 1968 4 (by decide +kernel)
private theorem tile1972 : ∀ j : Fin 4, cell (1972 + j.val) :=
  tile sound 1972 4 (by decide +kernel)
private theorem tile1976 : ∀ j : Fin 4, cell (1976 + j.val) :=
  tile sound 1976 4 (by decide +kernel)
private theorem tile1980 : ∀ j : Fin 4, cell (1980 + j.val) :=
  tile sound 1980 4 (by decide +kernel)

theorem block1920 : ∀ j : Fin 64, cell (1920 + j.val) :=
  (join (p := cell) (o := 1920) (a := 32) (b := 32)
    (join (p := cell) (o := 1920) (a := 16) (b := 16)
    (join (p := cell) (o := 1920) (a := 8) (b := 8)
    (join (p := cell) (o := 1920) (a := 4) (b := 4)
    tile1920 tile1924) (join (p := cell) (o := 1928) (a := 4) (b := 4)
    tile1928 tile1932)) (join (p := cell) (o := 1936) (a := 8) (b := 8)
    (join (p := cell) (o := 1936) (a := 4) (b := 4)
    tile1936 tile1940) (join (p := cell) (o := 1944) (a := 4) (b := 4)
    tile1944 tile1948))) (join (p := cell) (o := 1952) (a := 16) (b := 16)
    (join (p := cell) (o := 1952) (a := 8) (b := 8)
    (join (p := cell) (o := 1952) (a := 4) (b := 4)
    tile1952 tile1956) (join (p := cell) (o := 1960) (a := 4) (b := 4)
    tile1960 tile1964)) (join (p := cell) (o := 1968) (a := 8) (b := 8)
    (join (p := cell) (o := 1968) (a := 4) (b := 4)
    tile1968 tile1972) (join (p := cell) (o := 1976) (a := 4) (b := 4)
    tile1976 tile1980))))

end DeletionCapacity.Upper.High
