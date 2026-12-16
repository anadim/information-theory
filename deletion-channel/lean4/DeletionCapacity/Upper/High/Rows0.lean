import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile0 : ∀ j : Fin 4, cell (0 + j.val) :=
  tile sound 0 4 (by decide +kernel)
private theorem tile4 : ∀ j : Fin 4, cell (4 + j.val) :=
  tile sound 4 4 (by decide +kernel)
private theorem tile8 : ∀ j : Fin 4, cell (8 + j.val) :=
  tile sound 8 4 (by decide +kernel)
private theorem tile12 : ∀ j : Fin 4, cell (12 + j.val) :=
  tile sound 12 4 (by decide +kernel)
private theorem tile16 : ∀ j : Fin 4, cell (16 + j.val) :=
  tile sound 16 4 (by decide +kernel)
private theorem tile20 : ∀ j : Fin 4, cell (20 + j.val) :=
  tile sound 20 4 (by decide +kernel)
private theorem tile24 : ∀ j : Fin 4, cell (24 + j.val) :=
  tile sound 24 4 (by decide +kernel)
private theorem tile28 : ∀ j : Fin 4, cell (28 + j.val) :=
  tile sound 28 4 (by decide +kernel)
private theorem tile32 : ∀ j : Fin 4, cell (32 + j.val) :=
  tile sound 32 4 (by decide +kernel)
private theorem tile36 : ∀ j : Fin 4, cell (36 + j.val) :=
  tile sound 36 4 (by decide +kernel)
private theorem tile40 : ∀ j : Fin 4, cell (40 + j.val) :=
  tile sound 40 4 (by decide +kernel)
private theorem tile44 : ∀ j : Fin 4, cell (44 + j.val) :=
  tile sound 44 4 (by decide +kernel)
private theorem tile48 : ∀ j : Fin 4, cell (48 + j.val) :=
  tile sound 48 4 (by decide +kernel)
private theorem tile52 : ∀ j : Fin 4, cell (52 + j.val) :=
  tile sound 52 4 (by decide +kernel)
private theorem tile56 : ∀ j : Fin 4, cell (56 + j.val) :=
  tile sound 56 4 (by decide +kernel)
private theorem tile60 : ∀ j : Fin 4, cell (60 + j.val) :=
  tile sound 60 4 (by decide +kernel)

theorem block0 : ∀ j : Fin 64, cell (0 + j.val) :=
  (join (p := cell) (o := 0) (a := 32) (b := 32)
    (join (p := cell) (o := 0) (a := 16) (b := 16)
    (join (p := cell) (o := 0) (a := 8) (b := 8)
    (join (p := cell) (o := 0) (a := 4) (b := 4)
    tile0 tile4) (join (p := cell) (o := 8) (a := 4) (b := 4)
    tile8 tile12)) (join (p := cell) (o := 16) (a := 8) (b := 8)
    (join (p := cell) (o := 16) (a := 4) (b := 4)
    tile16 tile20) (join (p := cell) (o := 24) (a := 4) (b := 4)
    tile24 tile28))) (join (p := cell) (o := 32) (a := 16) (b := 16)
    (join (p := cell) (o := 32) (a := 8) (b := 8)
    (join (p := cell) (o := 32) (a := 4) (b := 4)
    tile32 tile36) (join (p := cell) (o := 40) (a := 4) (b := 4)
    tile40 tile44)) (join (p := cell) (o := 48) (a := 8) (b := 8)
    (join (p := cell) (o := 48) (a := 4) (b := 4)
    tile48 tile52) (join (p := cell) (o := 56) (a := 4) (b := 4)
    tile56 tile60))))

end DeletionCapacity.Upper.High
