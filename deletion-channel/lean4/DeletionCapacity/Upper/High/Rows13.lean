import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile832 : ∀ j : Fin 4, cell (832 + j.val) :=
  tile sound 832 4 (by decide +kernel)
private theorem tile836 : ∀ j : Fin 4, cell (836 + j.val) :=
  tile sound 836 4 (by decide +kernel)
private theorem tile840 : ∀ j : Fin 4, cell (840 + j.val) :=
  tile sound 840 4 (by decide +kernel)
private theorem tile844 : ∀ j : Fin 4, cell (844 + j.val) :=
  tile sound 844 4 (by decide +kernel)
private theorem tile848 : ∀ j : Fin 4, cell (848 + j.val) :=
  tile sound 848 4 (by decide +kernel)
private theorem tile852 : ∀ j : Fin 4, cell (852 + j.val) :=
  tile sound 852 4 (by decide +kernel)
private theorem tile856 : ∀ j : Fin 4, cell (856 + j.val) :=
  tile sound 856 4 (by decide +kernel)
private theorem tile860 : ∀ j : Fin 4, cell (860 + j.val) :=
  tile sound 860 4 (by decide +kernel)
private theorem tile864 : ∀ j : Fin 4, cell (864 + j.val) :=
  tile sound 864 4 (by decide +kernel)
private theorem tile868 : ∀ j : Fin 4, cell (868 + j.val) :=
  tile sound 868 4 (by decide +kernel)
private theorem tile872 : ∀ j : Fin 4, cell (872 + j.val) :=
  tile sound 872 4 (by decide +kernel)
private theorem tile876 : ∀ j : Fin 4, cell (876 + j.val) :=
  tile sound 876 4 (by decide +kernel)
private theorem tile880 : ∀ j : Fin 4, cell (880 + j.val) :=
  tile sound 880 4 (by decide +kernel)
private theorem tile884 : ∀ j : Fin 4, cell (884 + j.val) :=
  tile sound 884 4 (by decide +kernel)
private theorem tile888 : ∀ j : Fin 4, cell (888 + j.val) :=
  tile sound 888 4 (by decide +kernel)
private theorem tile892 : ∀ j : Fin 4, cell (892 + j.val) :=
  tile sound 892 4 (by decide +kernel)

theorem block832 : ∀ j : Fin 64, cell (832 + j.val) :=
  (join (p := cell) (o := 832) (a := 32) (b := 32)
    (join (p := cell) (o := 832) (a := 16) (b := 16)
    (join (p := cell) (o := 832) (a := 8) (b := 8)
    (join (p := cell) (o := 832) (a := 4) (b := 4)
    tile832 tile836) (join (p := cell) (o := 840) (a := 4) (b := 4)
    tile840 tile844)) (join (p := cell) (o := 848) (a := 8) (b := 8)
    (join (p := cell) (o := 848) (a := 4) (b := 4)
    tile848 tile852) (join (p := cell) (o := 856) (a := 4) (b := 4)
    tile856 tile860))) (join (p := cell) (o := 864) (a := 16) (b := 16)
    (join (p := cell) (o := 864) (a := 8) (b := 8)
    (join (p := cell) (o := 864) (a := 4) (b := 4)
    tile864 tile868) (join (p := cell) (o := 872) (a := 4) (b := 4)
    tile872 tile876)) (join (p := cell) (o := 880) (a := 8) (b := 8)
    (join (p := cell) (o := 880) (a := 4) (b := 4)
    tile880 tile884) (join (p := cell) (o := 888) (a := 4) (b := 4)
    tile888 tile892))))

end DeletionCapacity.Upper.High
