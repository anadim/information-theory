import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile576 : ∀ j : Fin 4, cell (576 + j.val) :=
  tile sound 576 4 (by decide +kernel)
private theorem tile580 : ∀ j : Fin 4, cell (580 + j.val) :=
  tile sound 580 4 (by decide +kernel)
private theorem tile584 : ∀ j : Fin 4, cell (584 + j.val) :=
  tile sound 584 4 (by decide +kernel)
private theorem tile588 : ∀ j : Fin 4, cell (588 + j.val) :=
  tile sound 588 4 (by decide +kernel)
private theorem tile592 : ∀ j : Fin 4, cell (592 + j.val) :=
  tile sound 592 4 (by decide +kernel)
private theorem tile596 : ∀ j : Fin 4, cell (596 + j.val) :=
  tile sound 596 4 (by decide +kernel)
private theorem tile600 : ∀ j : Fin 4, cell (600 + j.val) :=
  tile sound 600 4 (by decide +kernel)
private theorem tile604 : ∀ j : Fin 4, cell (604 + j.val) :=
  tile sound 604 4 (by decide +kernel)
private theorem tile608 : ∀ j : Fin 4, cell (608 + j.val) :=
  tile sound 608 4 (by decide +kernel)
private theorem tile612 : ∀ j : Fin 4, cell (612 + j.val) :=
  tile sound 612 4 (by decide +kernel)
private theorem tile616 : ∀ j : Fin 4, cell (616 + j.val) :=
  tile sound 616 4 (by decide +kernel)
private theorem tile620 : ∀ j : Fin 4, cell (620 + j.val) :=
  tile sound 620 4 (by decide +kernel)
private theorem tile624 : ∀ j : Fin 4, cell (624 + j.val) :=
  tile sound 624 4 (by decide +kernel)
private theorem tile628 : ∀ j : Fin 4, cell (628 + j.val) :=
  tile sound 628 4 (by decide +kernel)
private theorem tile632 : ∀ j : Fin 4, cell (632 + j.val) :=
  tile sound 632 4 (by decide +kernel)
private theorem tile636 : ∀ j : Fin 4, cell (636 + j.val) :=
  tile sound 636 4 (by decide +kernel)

theorem block576 : ∀ j : Fin 64, cell (576 + j.val) :=
  (join (p := cell) (o := 576) (a := 32) (b := 32)
    (join (p := cell) (o := 576) (a := 16) (b := 16)
    (join (p := cell) (o := 576) (a := 8) (b := 8)
    (join (p := cell) (o := 576) (a := 4) (b := 4)
    tile576 tile580) (join (p := cell) (o := 584) (a := 4) (b := 4)
    tile584 tile588)) (join (p := cell) (o := 592) (a := 8) (b := 8)
    (join (p := cell) (o := 592) (a := 4) (b := 4)
    tile592 tile596) (join (p := cell) (o := 600) (a := 4) (b := 4)
    tile600 tile604))) (join (p := cell) (o := 608) (a := 16) (b := 16)
    (join (p := cell) (o := 608) (a := 8) (b := 8)
    (join (p := cell) (o := 608) (a := 4) (b := 4)
    tile608 tile612) (join (p := cell) (o := 616) (a := 4) (b := 4)
    tile616 tile620)) (join (p := cell) (o := 624) (a := 8) (b := 8)
    (join (p := cell) (o := 624) (a := 4) (b := 4)
    tile624 tile628) (join (p := cell) (o := 632) (a := 4) (b := 4)
    tile632 tile636))))

end DeletionCapacity.Upper.High
