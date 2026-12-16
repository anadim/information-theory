import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t2816 : ∀ j : Fin 4, cell (2816+j.val) :=
  tile sound 2816 4 (by decide +kernel)
private theorem t2820 : ∀ j : Fin 4, cell (2820+j.val) :=
  tile sound 2820 4 (by decide +kernel)
private theorem t2824 : ∀ j : Fin 4, cell (2824+j.val) :=
  tile sound 2824 4 (by decide +kernel)
private theorem t2828 : ∀ j : Fin 4, cell (2828+j.val) :=
  tile sound 2828 4 (by decide +kernel)
private theorem t2832 : ∀ j : Fin 4, cell (2832+j.val) :=
  tile sound 2832 4 (by decide +kernel)
private theorem t2836 : ∀ j : Fin 4, cell (2836+j.val) :=
  tile sound 2836 4 (by decide +kernel)
private theorem t2840 : ∀ j : Fin 4, cell (2840+j.val) :=
  tile sound 2840 4 (by decide +kernel)
private theorem t2844 : ∀ j : Fin 4, cell (2844+j.val) :=
  tile sound 2844 4 (by decide +kernel)
private theorem t2848 : ∀ j : Fin 4, cell (2848+j.val) :=
  tile sound 2848 4 (by decide +kernel)
private theorem t2852 : ∀ j : Fin 4, cell (2852+j.val) :=
  tile sound 2852 4 (by decide +kernel)
private theorem t2856 : ∀ j : Fin 4, cell (2856+j.val) :=
  tile sound 2856 4 (by decide +kernel)
private theorem t2860 : ∀ j : Fin 4, cell (2860+j.val) :=
  tile sound 2860 4 (by decide +kernel)
private theorem t2864 : ∀ j : Fin 4, cell (2864+j.val) :=
  tile sound 2864 4 (by decide +kernel)
private theorem t2868 : ∀ j : Fin 4, cell (2868+j.val) :=
  tile sound 2868 4 (by decide +kernel)
private theorem t2872 : ∀ j : Fin 4, cell (2872+j.val) :=
  tile sound 2872 4 (by decide +kernel)
private theorem t2876 : ∀ j : Fin 4, cell (2876+j.val) :=
  tile sound 2876 4 (by decide +kernel)

theorem rows2816 : ∀ j : Fin 64, cell (2816+j.val) :=
  (join (p := cell) (o := 2816) (a := 32) (b := 32)
    (join (p := cell) (o := 2816) (a := 16) (b := 16)
    (join (p := cell) (o := 2816) (a := 8) (b := 8)
    (join (p := cell) (o := 2816) (a := 4) (b := 4)
    t2816 t2820) (join (p := cell) (o := 2824) (a := 4) (b := 4)
    t2824 t2828)) (join (p := cell) (o := 2832) (a := 8) (b := 8)
    (join (p := cell) (o := 2832) (a := 4) (b := 4)
    t2832 t2836) (join (p := cell) (o := 2840) (a := 4) (b := 4)
    t2840 t2844))) (join (p := cell) (o := 2848) (a := 16) (b := 16)
    (join (p := cell) (o := 2848) (a := 8) (b := 8)
    (join (p := cell) (o := 2848) (a := 4) (b := 4)
    t2848 t2852) (join (p := cell) (o := 2856) (a := 4) (b := 4)
    t2856 t2860)) (join (p := cell) (o := 2864) (a := 8) (b := 8)
    (join (p := cell) (o := 2864) (a := 4) (b := 4)
    t2864 t2868) (join (p := cell) (o := 2872) (a := 4) (b := 4)
    t2872 t2876))))

end DeletionCapacity.Upper.SmallDSharp10
