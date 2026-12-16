import DeletionCapacity.Upper.High.Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

private theorem tile128 : ∀ j : Fin 4, cell (128 + j.val) :=
  tile sound 128 4 (by decide +kernel)
private theorem tile132 : ∀ j : Fin 4, cell (132 + j.val) :=
  tile sound 132 4 (by decide +kernel)
private theorem tile136 : ∀ j : Fin 4, cell (136 + j.val) :=
  tile sound 136 4 (by decide +kernel)
private theorem tile140 : ∀ j : Fin 4, cell (140 + j.val) :=
  tile sound 140 4 (by decide +kernel)
private theorem tile144 : ∀ j : Fin 4, cell (144 + j.val) :=
  tile sound 144 4 (by decide +kernel)
private theorem tile148 : ∀ j : Fin 4, cell (148 + j.val) :=
  tile sound 148 4 (by decide +kernel)
private theorem tile152 : ∀ j : Fin 4, cell (152 + j.val) :=
  tile sound 152 4 (by decide +kernel)
private theorem tile156 : ∀ j : Fin 4, cell (156 + j.val) :=
  tile sound 156 4 (by decide +kernel)
private theorem tile160 : ∀ j : Fin 4, cell (160 + j.val) :=
  tile sound 160 4 (by decide +kernel)
private theorem tile164 : ∀ j : Fin 4, cell (164 + j.val) :=
  tile sound 164 4 (by decide +kernel)
private theorem tile168 : ∀ j : Fin 4, cell (168 + j.val) :=
  tile sound 168 4 (by decide +kernel)
private theorem tile172 : ∀ j : Fin 4, cell (172 + j.val) :=
  tile sound 172 4 (by decide +kernel)
private theorem tile176 : ∀ j : Fin 4, cell (176 + j.val) :=
  tile sound 176 4 (by decide +kernel)
private theorem tile180 : ∀ j : Fin 4, cell (180 + j.val) :=
  tile sound 180 4 (by decide +kernel)
private theorem tile184 : ∀ j : Fin 4, cell (184 + j.val) :=
  tile sound 184 4 (by decide +kernel)
private theorem tile188 : ∀ j : Fin 4, cell (188 + j.val) :=
  tile sound 188 4 (by decide +kernel)

theorem block128 : ∀ j : Fin 64, cell (128 + j.val) :=
  (join (p := cell) (o := 128) (a := 32) (b := 32)
    (join (p := cell) (o := 128) (a := 16) (b := 16)
    (join (p := cell) (o := 128) (a := 8) (b := 8)
    (join (p := cell) (o := 128) (a := 4) (b := 4)
    tile128 tile132) (join (p := cell) (o := 136) (a := 4) (b := 4)
    tile136 tile140)) (join (p := cell) (o := 144) (a := 8) (b := 8)
    (join (p := cell) (o := 144) (a := 4) (b := 4)
    tile144 tile148) (join (p := cell) (o := 152) (a := 4) (b := 4)
    tile152 tile156))) (join (p := cell) (o := 160) (a := 16) (b := 16)
    (join (p := cell) (o := 160) (a := 8) (b := 8)
    (join (p := cell) (o := 160) (a := 4) (b := 4)
    tile160 tile164) (join (p := cell) (o := 168) (a := 4) (b := 4)
    tile168 tile172)) (join (p := cell) (o := 176) (a := 8) (b := 8)
    (join (p := cell) (o := 176) (a := 4) (b := 4)
    tile176 tile180) (join (p := cell) (o := 184) (a := 4) (b := 4)
    tile184 tile188))))

end DeletionCapacity.Upper.High
