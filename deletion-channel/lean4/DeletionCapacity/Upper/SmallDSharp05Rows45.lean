import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2880 : ∀ j : Fin 4, cell (2880+j.val) :=
  tile sound 2880 4 (by decide +kernel)
private theorem t2884 : ∀ j : Fin 4, cell (2884+j.val) :=
  tile sound 2884 4 (by decide +kernel)
private theorem t2888 : ∀ j : Fin 4, cell (2888+j.val) :=
  tile sound 2888 4 (by decide +kernel)
private theorem t2892 : ∀ j : Fin 4, cell (2892+j.val) :=
  tile sound 2892 4 (by decide +kernel)
private theorem t2896 : ∀ j : Fin 4, cell (2896+j.val) :=
  tile sound 2896 4 (by decide +kernel)
private theorem t2900 : ∀ j : Fin 4, cell (2900+j.val) :=
  tile sound 2900 4 (by decide +kernel)
private theorem t2904 : ∀ j : Fin 4, cell (2904+j.val) :=
  tile sound 2904 4 (by decide +kernel)
private theorem t2908 : ∀ j : Fin 4, cell (2908+j.val) :=
  tile sound 2908 4 (by decide +kernel)
private theorem t2912 : ∀ j : Fin 4, cell (2912+j.val) :=
  tile sound 2912 4 (by decide +kernel)
private theorem t2916 : ∀ j : Fin 4, cell (2916+j.val) :=
  tile sound 2916 4 (by decide +kernel)
private theorem t2920 : ∀ j : Fin 4, cell (2920+j.val) :=
  tile sound 2920 4 (by decide +kernel)
private theorem t2924 : ∀ j : Fin 4, cell (2924+j.val) :=
  tile sound 2924 4 (by decide +kernel)
private theorem t2928 : ∀ j : Fin 4, cell (2928+j.val) :=
  tile sound 2928 4 (by decide +kernel)
private theorem t2932 : ∀ j : Fin 4, cell (2932+j.val) :=
  tile sound 2932 4 (by decide +kernel)
private theorem t2936 : ∀ j : Fin 4, cell (2936+j.val) :=
  tile sound 2936 4 (by decide +kernel)
private theorem t2940 : ∀ j : Fin 4, cell (2940+j.val) :=
  tile sound 2940 4 (by decide +kernel)

theorem rows2880 : ∀ j : Fin 64, cell (2880+j.val) :=
  (join (p := cell) (o := 2880) (a := 32) (b := 32)
    (join (p := cell) (o := 2880) (a := 16) (b := 16)
    (join (p := cell) (o := 2880) (a := 8) (b := 8)
    (join (p := cell) (o := 2880) (a := 4) (b := 4)
    t2880 t2884) (join (p := cell) (o := 2888) (a := 4) (b := 4)
    t2888 t2892)) (join (p := cell) (o := 2896) (a := 8) (b := 8)
    (join (p := cell) (o := 2896) (a := 4) (b := 4)
    t2896 t2900) (join (p := cell) (o := 2904) (a := 4) (b := 4)
    t2904 t2908))) (join (p := cell) (o := 2912) (a := 16) (b := 16)
    (join (p := cell) (o := 2912) (a := 8) (b := 8)
    (join (p := cell) (o := 2912) (a := 4) (b := 4)
    t2912 t2916) (join (p := cell) (o := 2920) (a := 4) (b := 4)
    t2920 t2924)) (join (p := cell) (o := 2928) (a := 8) (b := 8)
    (join (p := cell) (o := 2928) (a := 4) (b := 4)
    t2928 t2932) (join (p := cell) (o := 2936) (a := 4) (b := 4)
    t2936 t2940))))

end DeletionCapacity.Upper.SmallDSharp05
