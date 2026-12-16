import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t256 : ∀ j : Fin 4, cell (256+j.val) :=
  tile sound 256 4 (by decide +kernel)
private theorem t260 : ∀ j : Fin 4, cell (260+j.val) :=
  tile sound 260 4 (by decide +kernel)
private theorem t264 : ∀ j : Fin 4, cell (264+j.val) :=
  tile sound 264 4 (by decide +kernel)
private theorem t268 : ∀ j : Fin 4, cell (268+j.val) :=
  tile sound 268 4 (by decide +kernel)
private theorem t272 : ∀ j : Fin 4, cell (272+j.val) :=
  tile sound 272 4 (by decide +kernel)
private theorem t276 : ∀ j : Fin 4, cell (276+j.val) :=
  tile sound 276 4 (by decide +kernel)
private theorem t280 : ∀ j : Fin 4, cell (280+j.val) :=
  tile sound 280 4 (by decide +kernel)
private theorem t284 : ∀ j : Fin 4, cell (284+j.val) :=
  tile sound 284 4 (by decide +kernel)
private theorem t288 : ∀ j : Fin 4, cell (288+j.val) :=
  tile sound 288 4 (by decide +kernel)
private theorem t292 : ∀ j : Fin 4, cell (292+j.val) :=
  tile sound 292 4 (by decide +kernel)
private theorem t296 : ∀ j : Fin 4, cell (296+j.val) :=
  tile sound 296 4 (by decide +kernel)
private theorem t300 : ∀ j : Fin 4, cell (300+j.val) :=
  tile sound 300 4 (by decide +kernel)
private theorem t304 : ∀ j : Fin 4, cell (304+j.val) :=
  tile sound 304 4 (by decide +kernel)
private theorem t308 : ∀ j : Fin 4, cell (308+j.val) :=
  tile sound 308 4 (by decide +kernel)
private theorem t312 : ∀ j : Fin 4, cell (312+j.val) :=
  tile sound 312 4 (by decide +kernel)
private theorem t316 : ∀ j : Fin 4, cell (316+j.val) :=
  tile sound 316 4 (by decide +kernel)

theorem rows256 : ∀ j : Fin 64, cell (256+j.val) :=
  (join (p := cell) (o := 256) (a := 32) (b := 32)
    (join (p := cell) (o := 256) (a := 16) (b := 16)
    (join (p := cell) (o := 256) (a := 8) (b := 8)
    (join (p := cell) (o := 256) (a := 4) (b := 4)
    t256 t260) (join (p := cell) (o := 264) (a := 4) (b := 4)
    t264 t268)) (join (p := cell) (o := 272) (a := 8) (b := 8)
    (join (p := cell) (o := 272) (a := 4) (b := 4)
    t272 t276) (join (p := cell) (o := 280) (a := 4) (b := 4)
    t280 t284))) (join (p := cell) (o := 288) (a := 16) (b := 16)
    (join (p := cell) (o := 288) (a := 8) (b := 8)
    (join (p := cell) (o := 288) (a := 4) (b := 4)
    t288 t292) (join (p := cell) (o := 296) (a := 4) (b := 4)
    t296 t300)) (join (p := cell) (o := 304) (a := 8) (b := 8)
    (join (p := cell) (o := 304) (a := 4) (b := 4)
    t304 t308) (join (p := cell) (o := 312) (a := 4) (b := 4)
    t312 t316))))

end DeletionCapacity.Upper.SmallDSharp10
