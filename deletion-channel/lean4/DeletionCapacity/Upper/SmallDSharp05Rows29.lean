import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t1856 : ∀ j : Fin 4, cell (1856+j.val) :=
  tile sound 1856 4 (by decide +kernel)
private theorem t1860 : ∀ j : Fin 4, cell (1860+j.val) :=
  tile sound 1860 4 (by decide +kernel)
private theorem t1864 : ∀ j : Fin 4, cell (1864+j.val) :=
  tile sound 1864 4 (by decide +kernel)
private theorem t1868 : ∀ j : Fin 4, cell (1868+j.val) :=
  tile sound 1868 4 (by decide +kernel)
private theorem t1872 : ∀ j : Fin 4, cell (1872+j.val) :=
  tile sound 1872 4 (by decide +kernel)
private theorem t1876 : ∀ j : Fin 4, cell (1876+j.val) :=
  tile sound 1876 4 (by decide +kernel)
private theorem t1880 : ∀ j : Fin 4, cell (1880+j.val) :=
  tile sound 1880 4 (by decide +kernel)
private theorem t1884 : ∀ j : Fin 4, cell (1884+j.val) :=
  tile sound 1884 4 (by decide +kernel)
private theorem t1888 : ∀ j : Fin 4, cell (1888+j.val) :=
  tile sound 1888 4 (by decide +kernel)
private theorem t1892 : ∀ j : Fin 4, cell (1892+j.val) :=
  tile sound 1892 4 (by decide +kernel)
private theorem t1896 : ∀ j : Fin 4, cell (1896+j.val) :=
  tile sound 1896 4 (by decide +kernel)
private theorem t1900 : ∀ j : Fin 4, cell (1900+j.val) :=
  tile sound 1900 4 (by decide +kernel)
private theorem t1904 : ∀ j : Fin 4, cell (1904+j.val) :=
  tile sound 1904 4 (by decide +kernel)
private theorem t1908 : ∀ j : Fin 4, cell (1908+j.val) :=
  tile sound 1908 4 (by decide +kernel)
private theorem t1912 : ∀ j : Fin 4, cell (1912+j.val) :=
  tile sound 1912 4 (by decide +kernel)
private theorem t1916 : ∀ j : Fin 4, cell (1916+j.val) :=
  tile sound 1916 4 (by decide +kernel)

theorem rows1856 : ∀ j : Fin 64, cell (1856+j.val) :=
  (join (p := cell) (o := 1856) (a := 32) (b := 32)
    (join (p := cell) (o := 1856) (a := 16) (b := 16)
    (join (p := cell) (o := 1856) (a := 8) (b := 8)
    (join (p := cell) (o := 1856) (a := 4) (b := 4)
    t1856 t1860) (join (p := cell) (o := 1864) (a := 4) (b := 4)
    t1864 t1868)) (join (p := cell) (o := 1872) (a := 8) (b := 8)
    (join (p := cell) (o := 1872) (a := 4) (b := 4)
    t1872 t1876) (join (p := cell) (o := 1880) (a := 4) (b := 4)
    t1880 t1884))) (join (p := cell) (o := 1888) (a := 16) (b := 16)
    (join (p := cell) (o := 1888) (a := 8) (b := 8)
    (join (p := cell) (o := 1888) (a := 4) (b := 4)
    t1888 t1892) (join (p := cell) (o := 1896) (a := 4) (b := 4)
    t1896 t1900)) (join (p := cell) (o := 1904) (a := 8) (b := 8)
    (join (p := cell) (o := 1904) (a := 4) (b := 4)
    t1904 t1908) (join (p := cell) (o := 1912) (a := 4) (b := 4)
    t1912 t1916))))

end DeletionCapacity.Upper.SmallDSharp05
