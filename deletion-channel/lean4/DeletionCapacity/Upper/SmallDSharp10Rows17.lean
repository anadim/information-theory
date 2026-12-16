import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t1088 : ∀ j : Fin 4, cell (1088+j.val) :=
  tile sound 1088 4 (by decide +kernel)
private theorem t1092 : ∀ j : Fin 4, cell (1092+j.val) :=
  tile sound 1092 4 (by decide +kernel)
private theorem t1096 : ∀ j : Fin 4, cell (1096+j.val) :=
  tile sound 1096 4 (by decide +kernel)
private theorem t1100 : ∀ j : Fin 4, cell (1100+j.val) :=
  tile sound 1100 4 (by decide +kernel)
private theorem t1104 : ∀ j : Fin 4, cell (1104+j.val) :=
  tile sound 1104 4 (by decide +kernel)
private theorem t1108 : ∀ j : Fin 4, cell (1108+j.val) :=
  tile sound 1108 4 (by decide +kernel)
private theorem t1112 : ∀ j : Fin 4, cell (1112+j.val) :=
  tile sound 1112 4 (by decide +kernel)
private theorem t1116 : ∀ j : Fin 4, cell (1116+j.val) :=
  tile sound 1116 4 (by decide +kernel)
private theorem t1120 : ∀ j : Fin 4, cell (1120+j.val) :=
  tile sound 1120 4 (by decide +kernel)
private theorem t1124 : ∀ j : Fin 4, cell (1124+j.val) :=
  tile sound 1124 4 (by decide +kernel)
private theorem t1128 : ∀ j : Fin 4, cell (1128+j.val) :=
  tile sound 1128 4 (by decide +kernel)
private theorem t1132 : ∀ j : Fin 4, cell (1132+j.val) :=
  tile sound 1132 4 (by decide +kernel)
private theorem t1136 : ∀ j : Fin 4, cell (1136+j.val) :=
  tile sound 1136 4 (by decide +kernel)
private theorem t1140 : ∀ j : Fin 4, cell (1140+j.val) :=
  tile sound 1140 4 (by decide +kernel)
private theorem t1144 : ∀ j : Fin 4, cell (1144+j.val) :=
  tile sound 1144 4 (by decide +kernel)
private theorem t1148 : ∀ j : Fin 4, cell (1148+j.val) :=
  tile sound 1148 4 (by decide +kernel)

theorem rows1088 : ∀ j : Fin 64, cell (1088+j.val) :=
  (join (p := cell) (o := 1088) (a := 32) (b := 32)
    (join (p := cell) (o := 1088) (a := 16) (b := 16)
    (join (p := cell) (o := 1088) (a := 8) (b := 8)
    (join (p := cell) (o := 1088) (a := 4) (b := 4)
    t1088 t1092) (join (p := cell) (o := 1096) (a := 4) (b := 4)
    t1096 t1100)) (join (p := cell) (o := 1104) (a := 8) (b := 8)
    (join (p := cell) (o := 1104) (a := 4) (b := 4)
    t1104 t1108) (join (p := cell) (o := 1112) (a := 4) (b := 4)
    t1112 t1116))) (join (p := cell) (o := 1120) (a := 16) (b := 16)
    (join (p := cell) (o := 1120) (a := 8) (b := 8)
    (join (p := cell) (o := 1120) (a := 4) (b := 4)
    t1120 t1124) (join (p := cell) (o := 1128) (a := 4) (b := 4)
    t1128 t1132)) (join (p := cell) (o := 1136) (a := 8) (b := 8)
    (join (p := cell) (o := 1136) (a := 4) (b := 4)
    t1136 t1140) (join (p := cell) (o := 1144) (a := 4) (b := 4)
    t1144 t1148))))

end DeletionCapacity.Upper.SmallDSharp10
