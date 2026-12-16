import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1792 : ∀ j : Fin 8, cell (1792+j.val) :=
  tile packed_sound 1792 8 (by decide +kernel)
private theorem t1800 : ∀ j : Fin 8, cell (1800+j.val) :=
  tile packed_sound 1800 8 (by decide +kernel)
private theorem t1808 : ∀ j : Fin 8, cell (1808+j.val) :=
  tile packed_sound 1808 8 (by decide +kernel)
private theorem t1816 : ∀ j : Fin 8, cell (1816+j.val) :=
  tile packed_sound 1816 8 (by decide +kernel)
private theorem t1824 : ∀ j : Fin 8, cell (1824+j.val) :=
  tile packed_sound 1824 8 (by decide +kernel)
private theorem t1832 : ∀ j : Fin 8, cell (1832+j.val) :=
  tile packed_sound 1832 8 (by decide +kernel)
private theorem t1840 : ∀ j : Fin 8, cell (1840+j.val) :=
  tile packed_sound 1840 8 (by decide +kernel)
private theorem t1848 : ∀ j : Fin 8, cell (1848+j.val) :=
  tile packed_sound 1848 8 (by decide +kernel)
private theorem t1856 : ∀ j : Fin 8, cell (1856+j.val) :=
  tile packed_sound 1856 8 (by decide +kernel)
private theorem t1864 : ∀ j : Fin 8, cell (1864+j.val) :=
  tile packed_sound 1864 8 (by decide +kernel)
private theorem t1872 : ∀ j : Fin 8, cell (1872+j.val) :=
  tile packed_sound 1872 8 (by decide +kernel)
private theorem t1880 : ∀ j : Fin 8, cell (1880+j.val) :=
  tile packed_sound 1880 8 (by decide +kernel)
private theorem t1888 : ∀ j : Fin 8, cell (1888+j.val) :=
  tile packed_sound 1888 8 (by decide +kernel)
private theorem t1896 : ∀ j : Fin 8, cell (1896+j.val) :=
  tile packed_sound 1896 8 (by decide +kernel)
private theorem t1904 : ∀ j : Fin 8, cell (1904+j.val) :=
  tile packed_sound 1904 8 (by decide +kernel)
private theorem t1912 : ∀ j : Fin 8, cell (1912+j.val) :=
  tile packed_sound 1912 8 (by decide +kernel)

theorem rows1792 : ∀ j : Fin 128, cell (1792+j.val) :=
  (join (p := cell) (o := 1792) (a := 64) (b := 64)
    (join (p := cell) (o := 1792) (a := 32) (b := 32)
    (join (p := cell) (o := 1792) (a := 16) (b := 16)
    (join (p := cell) (o := 1792) (a := 8) (b := 8)
    t1792 t1800) (join (p := cell) (o := 1808) (a := 8) (b := 8)
    t1808 t1816)) (join (p := cell) (o := 1824) (a := 16) (b := 16)
    (join (p := cell) (o := 1824) (a := 8) (b := 8)
    t1824 t1832) (join (p := cell) (o := 1840) (a := 8) (b := 8)
    t1840 t1848))) (join (p := cell) (o := 1856) (a := 32) (b := 32)
    (join (p := cell) (o := 1856) (a := 16) (b := 16)
    (join (p := cell) (o := 1856) (a := 8) (b := 8)
    t1856 t1864) (join (p := cell) (o := 1872) (a := 8) (b := 8)
    t1872 t1880)) (join (p := cell) (o := 1888) (a := 16) (b := 16)
    (join (p := cell) (o := 1888) (a := 8) (b := 8)
    t1888 t1896) (join (p := cell) (o := 1904) (a := 8) (b := 8)
    t1904 t1912))))

end DeletionCapacity.Upper.BelowFifth
