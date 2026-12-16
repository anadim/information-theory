import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile1792 : ∀ j : Fin 4, cell (1792 + j.val) :=
  tile sound 1792 4 (by decide +kernel)
private theorem tile1796 : ∀ j : Fin 4, cell (1796 + j.val) :=
  tile sound 1796 4 (by decide +kernel)
private theorem tile1800 : ∀ j : Fin 4, cell (1800 + j.val) :=
  tile sound 1800 4 (by decide +kernel)
private theorem tile1804 : ∀ j : Fin 4, cell (1804 + j.val) :=
  tile sound 1804 4 (by decide +kernel)
private theorem tile1808 : ∀ j : Fin 4, cell (1808 + j.val) :=
  tile sound 1808 4 (by decide +kernel)
private theorem tile1812 : ∀ j : Fin 4, cell (1812 + j.val) :=
  tile sound 1812 4 (by decide +kernel)
private theorem tile1816 : ∀ j : Fin 4, cell (1816 + j.val) :=
  tile sound 1816 4 (by decide +kernel)
private theorem tile1820 : ∀ j : Fin 4, cell (1820 + j.val) :=
  tile sound 1820 4 (by decide +kernel)
private theorem tile1824 : ∀ j : Fin 4, cell (1824 + j.val) :=
  tile sound 1824 4 (by decide +kernel)
private theorem tile1828 : ∀ j : Fin 4, cell (1828 + j.val) :=
  tile sound 1828 4 (by decide +kernel)
private theorem tile1832 : ∀ j : Fin 4, cell (1832 + j.val) :=
  tile sound 1832 4 (by decide +kernel)
private theorem tile1836 : ∀ j : Fin 4, cell (1836 + j.val) :=
  tile sound 1836 4 (by decide +kernel)
private theorem tile1840 : ∀ j : Fin 4, cell (1840 + j.val) :=
  tile sound 1840 4 (by decide +kernel)
private theorem tile1844 : ∀ j : Fin 4, cell (1844 + j.val) :=
  tile sound 1844 4 (by decide +kernel)
private theorem tile1848 : ∀ j : Fin 4, cell (1848 + j.val) :=
  tile sound 1848 4 (by decide +kernel)
private theorem tile1852 : ∀ j : Fin 4, cell (1852 + j.val) :=
  tile sound 1852 4 (by decide +kernel)

theorem block1792 : ∀ j : Fin 64, cell (1792 + j.val) :=
  (join (p := cell) (o := 1792) (a := 32) (b := 32)
    (join (p := cell) (o := 1792) (a := 16) (b := 16)
    (join (p := cell) (o := 1792) (a := 8) (b := 8)
    (join (p := cell) (o := 1792) (a := 4) (b := 4)
    tile1792 tile1796) (join (p := cell) (o := 1800) (a := 4) (b := 4)
    tile1800 tile1804)) (join (p := cell) (o := 1808) (a := 8) (b := 8)
    (join (p := cell) (o := 1808) (a := 4) (b := 4)
    tile1808 tile1812) (join (p := cell) (o := 1816) (a := 4) (b := 4)
    tile1816 tile1820))) (join (p := cell) (o := 1824) (a := 16) (b := 16)
    (join (p := cell) (o := 1824) (a := 8) (b := 8)
    (join (p := cell) (o := 1824) (a := 4) (b := 4)
    tile1824 tile1828) (join (p := cell) (o := 1832) (a := 4) (b := 4)
    tile1832 tile1836)) (join (p := cell) (o := 1840) (a := 8) (b := 8)
    (join (p := cell) (o := 1840) (a := 4) (b := 4)
    tile1840 tile1844) (join (p := cell) (o := 1848) (a := 4) (b := 4)
    tile1848 tile1852))))

end DeletionCapacity.Upper.High
