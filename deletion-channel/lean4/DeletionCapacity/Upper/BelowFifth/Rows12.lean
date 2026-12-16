import DeletionCapacity.Upper.BelowFifth.PackedCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

private theorem t1536 : ∀ j : Fin 8, cell (1536+j.val) :=
  tile packed_sound 1536 8 (by decide +kernel)
private theorem t1544 : ∀ j : Fin 8, cell (1544+j.val) :=
  tile packed_sound 1544 8 (by decide +kernel)
private theorem t1552 : ∀ j : Fin 8, cell (1552+j.val) :=
  tile packed_sound 1552 8 (by decide +kernel)
private theorem t1560 : ∀ j : Fin 8, cell (1560+j.val) :=
  tile packed_sound 1560 8 (by decide +kernel)
private theorem t1568 : ∀ j : Fin 8, cell (1568+j.val) :=
  tile packed_sound 1568 8 (by decide +kernel)
private theorem t1576 : ∀ j : Fin 8, cell (1576+j.val) :=
  tile packed_sound 1576 8 (by decide +kernel)
private theorem t1584 : ∀ j : Fin 8, cell (1584+j.val) :=
  tile packed_sound 1584 8 (by decide +kernel)
private theorem t1592 : ∀ j : Fin 8, cell (1592+j.val) :=
  tile packed_sound 1592 8 (by decide +kernel)
private theorem t1600 : ∀ j : Fin 8, cell (1600+j.val) :=
  tile packed_sound 1600 8 (by decide +kernel)
private theorem t1608 : ∀ j : Fin 8, cell (1608+j.val) :=
  tile packed_sound 1608 8 (by decide +kernel)
private theorem t1616 : ∀ j : Fin 8, cell (1616+j.val) :=
  tile packed_sound 1616 8 (by decide +kernel)
private theorem t1624 : ∀ j : Fin 8, cell (1624+j.val) :=
  tile packed_sound 1624 8 (by decide +kernel)
private theorem t1632 : ∀ j : Fin 8, cell (1632+j.val) :=
  tile packed_sound 1632 8 (by decide +kernel)
private theorem t1640 : ∀ j : Fin 8, cell (1640+j.val) :=
  tile packed_sound 1640 8 (by decide +kernel)
private theorem t1648 : ∀ j : Fin 8, cell (1648+j.val) :=
  tile packed_sound 1648 8 (by decide +kernel)
private theorem t1656 : ∀ j : Fin 8, cell (1656+j.val) :=
  tile packed_sound 1656 8 (by decide +kernel)

theorem rows1536 : ∀ j : Fin 128, cell (1536+j.val) :=
  (join (p := cell) (o := 1536) (a := 64) (b := 64)
    (join (p := cell) (o := 1536) (a := 32) (b := 32)
    (join (p := cell) (o := 1536) (a := 16) (b := 16)
    (join (p := cell) (o := 1536) (a := 8) (b := 8)
    t1536 t1544) (join (p := cell) (o := 1552) (a := 8) (b := 8)
    t1552 t1560)) (join (p := cell) (o := 1568) (a := 16) (b := 16)
    (join (p := cell) (o := 1568) (a := 8) (b := 8)
    t1568 t1576) (join (p := cell) (o := 1584) (a := 8) (b := 8)
    t1584 t1592))) (join (p := cell) (o := 1600) (a := 32) (b := 32)
    (join (p := cell) (o := 1600) (a := 16) (b := 16)
    (join (p := cell) (o := 1600) (a := 8) (b := 8)
    t1600 t1608) (join (p := cell) (o := 1616) (a := 8) (b := 8)
    t1616 t1624)) (join (p := cell) (o := 1632) (a := 16) (b := 16)
    (join (p := cell) (o := 1632) (a := 8) (b := 8)
    t1632 t1640) (join (p := cell) (o := 1648) (a := 8) (b := 8)
    t1648 t1656))))

end DeletionCapacity.Upper.BelowFifth
