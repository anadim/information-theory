import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t1792 : ∀ j : Fin 4, cell (1792+j.val) :=
  tile sound 1792 4 (by decide +kernel)
private theorem t1796 : ∀ j : Fin 4, cell (1796+j.val) :=
  tile sound 1796 4 (by decide +kernel)
private theorem t1800 : ∀ j : Fin 4, cell (1800+j.val) :=
  tile sound 1800 4 (by decide +kernel)
private theorem t1804 : ∀ j : Fin 4, cell (1804+j.val) :=
  tile sound 1804 4 (by decide +kernel)
private theorem t1808 : ∀ j : Fin 4, cell (1808+j.val) :=
  tile sound 1808 4 (by decide +kernel)
private theorem t1812 : ∀ j : Fin 4, cell (1812+j.val) :=
  tile sound 1812 4 (by decide +kernel)
private theorem t1816 : ∀ j : Fin 4, cell (1816+j.val) :=
  tile sound 1816 4 (by decide +kernel)
private theorem t1820 : ∀ j : Fin 4, cell (1820+j.val) :=
  tile sound 1820 4 (by decide +kernel)
private theorem t1824 : ∀ j : Fin 4, cell (1824+j.val) :=
  tile sound 1824 4 (by decide +kernel)
private theorem t1828 : ∀ j : Fin 4, cell (1828+j.val) :=
  tile sound 1828 4 (by decide +kernel)
private theorem t1832 : ∀ j : Fin 4, cell (1832+j.val) :=
  tile sound 1832 4 (by decide +kernel)
private theorem t1836 : ∀ j : Fin 4, cell (1836+j.val) :=
  tile sound 1836 4 (by decide +kernel)
private theorem t1840 : ∀ j : Fin 4, cell (1840+j.val) :=
  tile sound 1840 4 (by decide +kernel)
private theorem t1844 : ∀ j : Fin 4, cell (1844+j.val) :=
  tile sound 1844 4 (by decide +kernel)
private theorem t1848 : ∀ j : Fin 4, cell (1848+j.val) :=
  tile sound 1848 4 (by decide +kernel)
private theorem t1852 : ∀ j : Fin 4, cell (1852+j.val) :=
  tile sound 1852 4 (by decide +kernel)

theorem rows1792 : ∀ j : Fin 64, cell (1792+j.val) :=
  (join (p := cell) (o := 1792) (a := 32) (b := 32)
    (join (p := cell) (o := 1792) (a := 16) (b := 16)
    (join (p := cell) (o := 1792) (a := 8) (b := 8)
    (join (p := cell) (o := 1792) (a := 4) (b := 4)
    t1792 t1796) (join (p := cell) (o := 1800) (a := 4) (b := 4)
    t1800 t1804)) (join (p := cell) (o := 1808) (a := 8) (b := 8)
    (join (p := cell) (o := 1808) (a := 4) (b := 4)
    t1808 t1812) (join (p := cell) (o := 1816) (a := 4) (b := 4)
    t1816 t1820))) (join (p := cell) (o := 1824) (a := 16) (b := 16)
    (join (p := cell) (o := 1824) (a := 8) (b := 8)
    (join (p := cell) (o := 1824) (a := 4) (b := 4)
    t1824 t1828) (join (p := cell) (o := 1832) (a := 4) (b := 4)
    t1832 t1836)) (join (p := cell) (o := 1840) (a := 8) (b := 8)
    (join (p := cell) (o := 1840) (a := 4) (b := 4)
    t1840 t1844) (join (p := cell) (o := 1848) (a := 4) (b := 4)
    t1848 t1852))))

end DeletionCapacity.Upper.SmallDSharp10
