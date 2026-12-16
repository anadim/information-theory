import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile2944 : ∀ j : Fin 4, cell (2944 + j.val) :=
  tile sound 2944 4 (by decide +kernel)
private theorem tile2948 : ∀ j : Fin 4, cell (2948 + j.val) :=
  tile sound 2948 4 (by decide +kernel)
private theorem tile2952 : ∀ j : Fin 4, cell (2952 + j.val) :=
  tile sound 2952 4 (by decide +kernel)
private theorem tile2956 : ∀ j : Fin 4, cell (2956 + j.val) :=
  tile sound 2956 4 (by decide +kernel)
private theorem tile2960 : ∀ j : Fin 4, cell (2960 + j.val) :=
  tile sound 2960 4 (by decide +kernel)
private theorem tile2964 : ∀ j : Fin 4, cell (2964 + j.val) :=
  tile sound 2964 4 (by decide +kernel)
private theorem tile2968 : ∀ j : Fin 4, cell (2968 + j.val) :=
  tile sound 2968 4 (by decide +kernel)
private theorem tile2972 : ∀ j : Fin 4, cell (2972 + j.val) :=
  tile sound 2972 4 (by decide +kernel)
private theorem tile2976 : ∀ j : Fin 4, cell (2976 + j.val) :=
  tile sound 2976 4 (by decide +kernel)
private theorem tile2980 : ∀ j : Fin 4, cell (2980 + j.val) :=
  tile sound 2980 4 (by decide +kernel)
private theorem tile2984 : ∀ j : Fin 4, cell (2984 + j.val) :=
  tile sound 2984 4 (by decide +kernel)
private theorem tile2988 : ∀ j : Fin 4, cell (2988 + j.val) :=
  tile sound 2988 4 (by decide +kernel)
private theorem tile2992 : ∀ j : Fin 4, cell (2992 + j.val) :=
  tile sound 2992 4 (by decide +kernel)
private theorem tile2996 : ∀ j : Fin 4, cell (2996 + j.val) :=
  tile sound 2996 4 (by decide +kernel)
private theorem tile3000 : ∀ j : Fin 4, cell (3000 + j.val) :=
  tile sound 3000 4 (by decide +kernel)
private theorem tile3004 : ∀ j : Fin 4, cell (3004 + j.val) :=
  tile sound 3004 4 (by decide +kernel)

theorem block2944 : ∀ j : Fin 64, cell (2944 + j.val) :=
  (join (p := cell) (o := 2944) (a := 32) (b := 32)
    (join (p := cell) (o := 2944) (a := 16) (b := 16)
    (join (p := cell) (o := 2944) (a := 8) (b := 8)
    (join (p := cell) (o := 2944) (a := 4) (b := 4)
    tile2944 tile2948) (join (p := cell) (o := 2952) (a := 4) (b := 4)
    tile2952 tile2956)) (join (p := cell) (o := 2960) (a := 8) (b := 8)
    (join (p := cell) (o := 2960) (a := 4) (b := 4)
    tile2960 tile2964) (join (p := cell) (o := 2968) (a := 4) (b := 4)
    tile2968 tile2972))) (join (p := cell) (o := 2976) (a := 16) (b := 16)
    (join (p := cell) (o := 2976) (a := 8) (b := 8)
    (join (p := cell) (o := 2976) (a := 4) (b := 4)
    tile2976 tile2980) (join (p := cell) (o := 2984) (a := 4) (b := 4)
    tile2984 tile2988)) (join (p := cell) (o := 2992) (a := 8) (b := 8)
    (join (p := cell) (o := 2992) (a := 4) (b := 4)
    tile2992 tile2996) (join (p := cell) (o := 3000) (a := 4) (b := 4)
    tile3000 tile3004))))

end DeletionCapacity.Upper.High
