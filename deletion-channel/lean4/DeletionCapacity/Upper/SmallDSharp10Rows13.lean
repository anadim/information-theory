import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t832 : ∀ j : Fin 4, cell (832+j.val) :=
  tile sound 832 4 (by decide +kernel)
private theorem t836 : ∀ j : Fin 4, cell (836+j.val) :=
  tile sound 836 4 (by decide +kernel)
private theorem t840 : ∀ j : Fin 4, cell (840+j.val) :=
  tile sound 840 4 (by decide +kernel)
private theorem t844 : ∀ j : Fin 4, cell (844+j.val) :=
  tile sound 844 4 (by decide +kernel)
private theorem t848 : ∀ j : Fin 4, cell (848+j.val) :=
  tile sound 848 4 (by decide +kernel)
private theorem t852 : ∀ j : Fin 4, cell (852+j.val) :=
  tile sound 852 4 (by decide +kernel)
private theorem t856 : ∀ j : Fin 4, cell (856+j.val) :=
  tile sound 856 4 (by decide +kernel)
private theorem t860 : ∀ j : Fin 4, cell (860+j.val) :=
  tile sound 860 4 (by decide +kernel)
private theorem t864 : ∀ j : Fin 4, cell (864+j.val) :=
  tile sound 864 4 (by decide +kernel)
private theorem t868 : ∀ j : Fin 4, cell (868+j.val) :=
  tile sound 868 4 (by decide +kernel)
private theorem t872 : ∀ j : Fin 4, cell (872+j.val) :=
  tile sound 872 4 (by decide +kernel)
private theorem t876 : ∀ j : Fin 4, cell (876+j.val) :=
  tile sound 876 4 (by decide +kernel)
private theorem t880 : ∀ j : Fin 4, cell (880+j.val) :=
  tile sound 880 4 (by decide +kernel)
private theorem t884 : ∀ j : Fin 4, cell (884+j.val) :=
  tile sound 884 4 (by decide +kernel)
private theorem t888 : ∀ j : Fin 4, cell (888+j.val) :=
  tile sound 888 4 (by decide +kernel)
private theorem t892 : ∀ j : Fin 4, cell (892+j.val) :=
  tile sound 892 4 (by decide +kernel)

theorem rows832 : ∀ j : Fin 64, cell (832+j.val) :=
  (join (p := cell) (o := 832) (a := 32) (b := 32)
    (join (p := cell) (o := 832) (a := 16) (b := 16)
    (join (p := cell) (o := 832) (a := 8) (b := 8)
    (join (p := cell) (o := 832) (a := 4) (b := 4)
    t832 t836) (join (p := cell) (o := 840) (a := 4) (b := 4)
    t840 t844)) (join (p := cell) (o := 848) (a := 8) (b := 8)
    (join (p := cell) (o := 848) (a := 4) (b := 4)
    t848 t852) (join (p := cell) (o := 856) (a := 4) (b := 4)
    t856 t860))) (join (p := cell) (o := 864) (a := 16) (b := 16)
    (join (p := cell) (o := 864) (a := 8) (b := 8)
    (join (p := cell) (o := 864) (a := 4) (b := 4)
    t864 t868) (join (p := cell) (o := 872) (a := 4) (b := 4)
    t872 t876)) (join (p := cell) (o := 880) (a := 8) (b := 8)
    (join (p := cell) (o := 880) (a := 4) (b := 4)
    t880 t884) (join (p := cell) (o := 888) (a := 4) (b := 4)
    t888 t892))))

end DeletionCapacity.Upper.SmallDSharp10
