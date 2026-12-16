import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t3840 : ∀ j : Fin 4, cell (3840+j.val) :=
  tile sound 3840 4 (by decide +kernel)
private theorem t3844 : ∀ j : Fin 4, cell (3844+j.val) :=
  tile sound 3844 4 (by decide +kernel)
private theorem t3848 : ∀ j : Fin 4, cell (3848+j.val) :=
  tile sound 3848 4 (by decide +kernel)
private theorem t3852 : ∀ j : Fin 4, cell (3852+j.val) :=
  tile sound 3852 4 (by decide +kernel)
private theorem t3856 : ∀ j : Fin 4, cell (3856+j.val) :=
  tile sound 3856 4 (by decide +kernel)
private theorem t3860 : ∀ j : Fin 4, cell (3860+j.val) :=
  tile sound 3860 4 (by decide +kernel)
private theorem t3864 : ∀ j : Fin 4, cell (3864+j.val) :=
  tile sound 3864 4 (by decide +kernel)
private theorem t3868 : ∀ j : Fin 4, cell (3868+j.val) :=
  tile sound 3868 4 (by decide +kernel)
private theorem t3872 : ∀ j : Fin 4, cell (3872+j.val) :=
  tile sound 3872 4 (by decide +kernel)
private theorem t3876 : ∀ j : Fin 4, cell (3876+j.val) :=
  tile sound 3876 4 (by decide +kernel)
private theorem t3880 : ∀ j : Fin 4, cell (3880+j.val) :=
  tile sound 3880 4 (by decide +kernel)
private theorem t3884 : ∀ j : Fin 4, cell (3884+j.val) :=
  tile sound 3884 4 (by decide +kernel)
private theorem t3888 : ∀ j : Fin 4, cell (3888+j.val) :=
  tile sound 3888 4 (by decide +kernel)
private theorem t3892 : ∀ j : Fin 4, cell (3892+j.val) :=
  tile sound 3892 4 (by decide +kernel)
private theorem t3896 : ∀ j : Fin 4, cell (3896+j.val) :=
  tile sound 3896 4 (by decide +kernel)
private theorem t3900 : ∀ j : Fin 4, cell (3900+j.val) :=
  tile sound 3900 4 (by decide +kernel)

theorem rows3840 : ∀ j : Fin 64, cell (3840+j.val) :=
  (join (p := cell) (o := 3840) (a := 32) (b := 32)
    (join (p := cell) (o := 3840) (a := 16) (b := 16)
    (join (p := cell) (o := 3840) (a := 8) (b := 8)
    (join (p := cell) (o := 3840) (a := 4) (b := 4)
    t3840 t3844) (join (p := cell) (o := 3848) (a := 4) (b := 4)
    t3848 t3852)) (join (p := cell) (o := 3856) (a := 8) (b := 8)
    (join (p := cell) (o := 3856) (a := 4) (b := 4)
    t3856 t3860) (join (p := cell) (o := 3864) (a := 4) (b := 4)
    t3864 t3868))) (join (p := cell) (o := 3872) (a := 16) (b := 16)
    (join (p := cell) (o := 3872) (a := 8) (b := 8)
    (join (p := cell) (o := 3872) (a := 4) (b := 4)
    t3872 t3876) (join (p := cell) (o := 3880) (a := 4) (b := 4)
    t3880 t3884)) (join (p := cell) (o := 3888) (a := 8) (b := 8)
    (join (p := cell) (o := 3888) (a := 4) (b := 4)
    t3888 t3892) (join (p := cell) (o := 3896) (a := 4) (b := 4)
    t3896 t3900))))

end DeletionCapacity.Upper.SmallDSharp10
