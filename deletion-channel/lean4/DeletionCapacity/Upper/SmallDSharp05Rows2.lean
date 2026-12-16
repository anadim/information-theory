import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t128 : ∀ j : Fin 4, cell (128+j.val) :=
  tile sound 128 4 (by decide +kernel)
private theorem t132 : ∀ j : Fin 4, cell (132+j.val) :=
  tile sound 132 4 (by decide +kernel)
private theorem t136 : ∀ j : Fin 4, cell (136+j.val) :=
  tile sound 136 4 (by decide +kernel)
private theorem t140 : ∀ j : Fin 4, cell (140+j.val) :=
  tile sound 140 4 (by decide +kernel)
private theorem t144 : ∀ j : Fin 4, cell (144+j.val) :=
  tile sound 144 4 (by decide +kernel)
private theorem t148 : ∀ j : Fin 4, cell (148+j.val) :=
  tile sound 148 4 (by decide +kernel)
private theorem t152 : ∀ j : Fin 4, cell (152+j.val) :=
  tile sound 152 4 (by decide +kernel)
private theorem t156 : ∀ j : Fin 4, cell (156+j.val) :=
  tile sound 156 4 (by decide +kernel)
private theorem t160 : ∀ j : Fin 4, cell (160+j.val) :=
  tile sound 160 4 (by decide +kernel)
private theorem t164 : ∀ j : Fin 4, cell (164+j.val) :=
  tile sound 164 4 (by decide +kernel)
private theorem t168 : ∀ j : Fin 4, cell (168+j.val) :=
  tile sound 168 4 (by decide +kernel)
private theorem t172 : ∀ j : Fin 4, cell (172+j.val) :=
  tile sound 172 4 (by decide +kernel)
private theorem t176 : ∀ j : Fin 4, cell (176+j.val) :=
  tile sound 176 4 (by decide +kernel)
private theorem t180 : ∀ j : Fin 4, cell (180+j.val) :=
  tile sound 180 4 (by decide +kernel)
private theorem t184 : ∀ j : Fin 4, cell (184+j.val) :=
  tile sound 184 4 (by decide +kernel)
private theorem t188 : ∀ j : Fin 4, cell (188+j.val) :=
  tile sound 188 4 (by decide +kernel)

theorem rows128 : ∀ j : Fin 64, cell (128+j.val) :=
  (join (p := cell) (o := 128) (a := 32) (b := 32)
    (join (p := cell) (o := 128) (a := 16) (b := 16)
    (join (p := cell) (o := 128) (a := 8) (b := 8)
    (join (p := cell) (o := 128) (a := 4) (b := 4)
    t128 t132) (join (p := cell) (o := 136) (a := 4) (b := 4)
    t136 t140)) (join (p := cell) (o := 144) (a := 8) (b := 8)
    (join (p := cell) (o := 144) (a := 4) (b := 4)
    t144 t148) (join (p := cell) (o := 152) (a := 4) (b := 4)
    t152 t156))) (join (p := cell) (o := 160) (a := 16) (b := 16)
    (join (p := cell) (o := 160) (a := 8) (b := 8)
    (join (p := cell) (o := 160) (a := 4) (b := 4)
    t160 t164) (join (p := cell) (o := 168) (a := 4) (b := 4)
    t168 t172)) (join (p := cell) (o := 176) (a := 8) (b := 8)
    (join (p := cell) (o := 176) (a := 4) (b := 4)
    t176 t180) (join (p := cell) (o := 184) (a := 4) (b := 4)
    t184 t188))))

end DeletionCapacity.Upper.SmallDSharp05
