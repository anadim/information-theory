import DeletionCapacity.Upper.ThreeQuarters.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2816 : ∀ j : Fin 8, cell (2816+j.val) :=
  tile quick_sound 2816 8 (by decide +kernel)
private theorem t2824 : ∀ j : Fin 8, cell (2824+j.val) :=
  tile quick_sound 2824 8 (by decide +kernel)
private theorem t2832 : ∀ j : Fin 8, cell (2832+j.val) :=
  tile quick_sound 2832 8 (by decide +kernel)
private theorem t2840 : ∀ j : Fin 8, cell (2840+j.val) :=
  tile quick_sound 2840 8 (by decide +kernel)
private theorem t2848 : ∀ j : Fin 8, cell (2848+j.val) :=
  tile quick_sound 2848 8 (by decide +kernel)
private theorem t2856 : ∀ j : Fin 8, cell (2856+j.val) :=
  tile quick_sound 2856 8 (by decide +kernel)
private theorem t2864 : ∀ j : Fin 8, cell (2864+j.val) :=
  tile quick_sound 2864 8 (by decide +kernel)
private theorem t2872 : ∀ j : Fin 8, cell (2872+j.val) :=
  tile quick_sound 2872 8 (by decide +kernel)
private theorem t2880 : ∀ j : Fin 8, cell (2880+j.val) :=
  tile quick_sound 2880 8 (by decide +kernel)
private theorem t2888 : ∀ j : Fin 8, cell (2888+j.val) :=
  tile quick_sound 2888 8 (by decide +kernel)
private theorem t2896 : ∀ j : Fin 8, cell (2896+j.val) :=
  tile quick_sound 2896 8 (by decide +kernel)
private theorem t2904 : ∀ j : Fin 8, cell (2904+j.val) :=
  tile quick_sound 2904 8 (by decide +kernel)
private theorem t2912 : ∀ j : Fin 8, cell (2912+j.val) :=
  tile quick_sound 2912 8 (by decide +kernel)
private theorem t2920 : ∀ j : Fin 8, cell (2920+j.val) :=
  tile quick_sound 2920 8 (by decide +kernel)
private theorem t2928 : ∀ j : Fin 8, cell (2928+j.val) :=
  tile quick_sound 2928 8 (by decide +kernel)
private theorem t2936 : ∀ j : Fin 8, cell (2936+j.val) :=
  tile quick_sound 2936 8 (by decide +kernel)

theorem rows2816 : ∀ j : Fin 128, cell (2816+j.val) :=
  (join (p := cell) (o := 2816) (a := 64) (b := 64)
    (join (p := cell) (o := 2816) (a := 32) (b := 32)
    (join (p := cell) (o := 2816) (a := 16) (b := 16)
    (join (p := cell) (o := 2816) (a := 8) (b := 8)
    t2816 t2824) (join (p := cell) (o := 2832) (a := 8) (b := 8)
    t2832 t2840)) (join (p := cell) (o := 2848) (a := 16) (b := 16)
    (join (p := cell) (o := 2848) (a := 8) (b := 8)
    t2848 t2856) (join (p := cell) (o := 2864) (a := 8) (b := 8)
    t2864 t2872))) (join (p := cell) (o := 2880) (a := 32) (b := 32)
    (join (p := cell) (o := 2880) (a := 16) (b := 16)
    (join (p := cell) (o := 2880) (a := 8) (b := 8)
    t2880 t2888) (join (p := cell) (o := 2896) (a := 8) (b := 8)
    t2896 t2904)) (join (p := cell) (o := 2912) (a := 16) (b := 16)
    (join (p := cell) (o := 2912) (a := 8) (b := 8)
    t2912 t2920) (join (p := cell) (o := 2928) (a := 8) (b := 8)
    t2928 t2936))))

end DeletionCapacity.Upper.ThreeQuarters
