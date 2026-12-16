import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1920 : ∀ j : Fin 8, cell (1920+j.val) :=
  tile packed_sound 1920 8 (by decide +kernel)
private theorem t1928 : ∀ j : Fin 8, cell (1928+j.val) :=
  tile packed_sound 1928 8 (by decide +kernel)
private theorem t1936 : ∀ j : Fin 8, cell (1936+j.val) :=
  tile packed_sound 1936 8 (by decide +kernel)
private theorem t1944 : ∀ j : Fin 8, cell (1944+j.val) :=
  tile packed_sound 1944 8 (by decide +kernel)
private theorem t1952 : ∀ j : Fin 8, cell (1952+j.val) :=
  tile packed_sound 1952 8 (by decide +kernel)
private theorem t1960 : ∀ j : Fin 8, cell (1960+j.val) :=
  tile packed_sound 1960 8 (by decide +kernel)
private theorem t1968 : ∀ j : Fin 8, cell (1968+j.val) :=
  tile packed_sound 1968 8 (by decide +kernel)
private theorem t1976 : ∀ j : Fin 8, cell (1976+j.val) :=
  tile packed_sound 1976 8 (by decide +kernel)
private theorem t1984 : ∀ j : Fin 8, cell (1984+j.val) :=
  tile packed_sound 1984 8 (by decide +kernel)
private theorem t1992 : ∀ j : Fin 8, cell (1992+j.val) :=
  tile packed_sound 1992 8 (by decide +kernel)
private theorem t2000 : ∀ j : Fin 8, cell (2000+j.val) :=
  tile packed_sound 2000 8 (by decide +kernel)
private theorem t2008 : ∀ j : Fin 8, cell (2008+j.val) :=
  tile packed_sound 2008 8 (by decide +kernel)
private theorem t2016 : ∀ j : Fin 8, cell (2016+j.val) :=
  tile packed_sound 2016 8 (by decide +kernel)
private theorem t2024 : ∀ j : Fin 8, cell (2024+j.val) :=
  tile packed_sound 2024 8 (by decide +kernel)
private theorem t2032 : ∀ j : Fin 8, cell (2032+j.val) :=
  tile packed_sound 2032 8 (by decide +kernel)
private theorem t2040 : ∀ j : Fin 8, cell (2040+j.val) :=
  tile packed_sound 2040 8 (by decide +kernel)

theorem rows1920 : ∀ j : Fin 128, cell (1920+j.val) :=
  (join (p := cell) (o := 1920) (a := 64) (b := 64)
    (join (p := cell) (o := 1920) (a := 32) (b := 32)
    (join (p := cell) (o := 1920) (a := 16) (b := 16)
    (join (p := cell) (o := 1920) (a := 8) (b := 8)
    t1920 t1928) (join (p := cell) (o := 1936) (a := 8) (b := 8)
    t1936 t1944)) (join (p := cell) (o := 1952) (a := 16) (b := 16)
    (join (p := cell) (o := 1952) (a := 8) (b := 8)
    t1952 t1960) (join (p := cell) (o := 1968) (a := 8) (b := 8)
    t1968 t1976))) (join (p := cell) (o := 1984) (a := 32) (b := 32)
    (join (p := cell) (o := 1984) (a := 16) (b := 16)
    (join (p := cell) (o := 1984) (a := 8) (b := 8)
    t1984 t1992) (join (p := cell) (o := 2000) (a := 8) (b := 8)
    t2000 t2008)) (join (p := cell) (o := 2016) (a := 16) (b := 16)
    (join (p := cell) (o := 2016) (a := 8) (b := 8)
    t2016 t2024) (join (p := cell) (o := 2032) (a := 8) (b := 8)
    t2032 t2040))))

end DeletionCapacity.Upper.BelowFifth
