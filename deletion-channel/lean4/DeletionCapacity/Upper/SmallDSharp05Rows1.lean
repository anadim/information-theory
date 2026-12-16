import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t64 : ∀ j : Fin 4, cell (64+j.val) :=
  tile sound 64 4 (by decide +kernel)
private theorem t68 : ∀ j : Fin 4, cell (68+j.val) :=
  tile sound 68 4 (by decide +kernel)
private theorem t72 : ∀ j : Fin 4, cell (72+j.val) :=
  tile sound 72 4 (by decide +kernel)
private theorem t76 : ∀ j : Fin 4, cell (76+j.val) :=
  tile sound 76 4 (by decide +kernel)
private theorem t80 : ∀ j : Fin 4, cell (80+j.val) :=
  tile sound 80 4 (by decide +kernel)
private theorem t84 : ∀ j : Fin 4, cell (84+j.val) :=
  tile sound 84 4 (by decide +kernel)
private theorem t88 : ∀ j : Fin 4, cell (88+j.val) :=
  tile sound 88 4 (by decide +kernel)
private theorem t92 : ∀ j : Fin 4, cell (92+j.val) :=
  tile sound 92 4 (by decide +kernel)
private theorem t96 : ∀ j : Fin 4, cell (96+j.val) :=
  tile sound 96 4 (by decide +kernel)
private theorem t100 : ∀ j : Fin 4, cell (100+j.val) :=
  tile sound 100 4 (by decide +kernel)
private theorem t104 : ∀ j : Fin 4, cell (104+j.val) :=
  tile sound 104 4 (by decide +kernel)
private theorem t108 : ∀ j : Fin 4, cell (108+j.val) :=
  tile sound 108 4 (by decide +kernel)
private theorem t112 : ∀ j : Fin 4, cell (112+j.val) :=
  tile sound 112 4 (by decide +kernel)
private theorem t116 : ∀ j : Fin 4, cell (116+j.val) :=
  tile sound 116 4 (by decide +kernel)
private theorem t120 : ∀ j : Fin 4, cell (120+j.val) :=
  tile sound 120 4 (by decide +kernel)
private theorem t124 : ∀ j : Fin 4, cell (124+j.val) :=
  tile sound 124 4 (by decide +kernel)

theorem rows64 : ∀ j : Fin 64, cell (64+j.val) :=
  (join (p := cell) (o := 64) (a := 32) (b := 32)
    (join (p := cell) (o := 64) (a := 16) (b := 16)
    (join (p := cell) (o := 64) (a := 8) (b := 8)
    (join (p := cell) (o := 64) (a := 4) (b := 4)
    t64 t68) (join (p := cell) (o := 72) (a := 4) (b := 4)
    t72 t76)) (join (p := cell) (o := 80) (a := 8) (b := 8)
    (join (p := cell) (o := 80) (a := 4) (b := 4)
    t80 t84) (join (p := cell) (o := 88) (a := 4) (b := 4)
    t88 t92))) (join (p := cell) (o := 96) (a := 16) (b := 16)
    (join (p := cell) (o := 96) (a := 8) (b := 8)
    (join (p := cell) (o := 96) (a := 4) (b := 4)
    t96 t100) (join (p := cell) (o := 104) (a := 4) (b := 4)
    t104 t108)) (join (p := cell) (o := 112) (a := 8) (b := 8)
    (join (p := cell) (o := 112) (a := 4) (b := 4)
    t112 t116) (join (p := cell) (o := 120) (a := 4) (b := 4)
    t120 t124))))

end DeletionCapacity.Upper.SmallDSharp05
