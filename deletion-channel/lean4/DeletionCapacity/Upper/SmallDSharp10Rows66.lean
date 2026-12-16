import DeletionCapacity.Upper.SmallDSharp10Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp10
open BdcUpper BDCFormal

private theorem t4224 : ∀ j : Fin 4, cell (4224+j.val) :=
  tile sound 4224 4 (by decide +kernel)
private theorem t4228 : ∀ j : Fin 4, cell (4228+j.val) :=
  tile sound 4228 4 (by decide +kernel)
private theorem t4232 : ∀ j : Fin 4, cell (4232+j.val) :=
  tile sound 4232 4 (by decide +kernel)
private theorem t4236 : ∀ j : Fin 4, cell (4236+j.val) :=
  tile sound 4236 4 (by decide +kernel)
private theorem t4240 : ∀ j : Fin 4, cell (4240+j.val) :=
  tile sound 4240 4 (by decide +kernel)
private theorem t4244 : ∀ j : Fin 4, cell (4244+j.val) :=
  tile sound 4244 4 (by decide +kernel)
private theorem t4248 : ∀ j : Fin 4, cell (4248+j.val) :=
  tile sound 4248 4 (by decide +kernel)
private theorem t4252 : ∀ j : Fin 4, cell (4252+j.val) :=
  tile sound 4252 4 (by decide +kernel)
private theorem t4256 : ∀ j : Fin 4, cell (4256+j.val) :=
  tile sound 4256 4 (by decide +kernel)
private theorem t4260 : ∀ j : Fin 4, cell (4260+j.val) :=
  tile sound 4260 4 (by decide +kernel)
private theorem t4264 : ∀ j : Fin 4, cell (4264+j.val) :=
  tile sound 4264 4 (by decide +kernel)
private theorem t4268 : ∀ j : Fin 4, cell (4268+j.val) :=
  tile sound 4268 4 (by decide +kernel)
private theorem t4272 : ∀ j : Fin 4, cell (4272+j.val) :=
  tile sound 4272 4 (by decide +kernel)
private theorem t4276 : ∀ j : Fin 4, cell (4276+j.val) :=
  tile sound 4276 4 (by decide +kernel)
private theorem t4280 : ∀ j : Fin 4, cell (4280+j.val) :=
  tile sound 4280 4 (by decide +kernel)
private theorem t4284 : ∀ j : Fin 4, cell (4284+j.val) :=
  tile sound 4284 4 (by decide +kernel)

theorem rows4224 : ∀ j : Fin 64, cell (4224+j.val) :=
  (join (p := cell) (o := 4224) (a := 32) (b := 32)
    (join (p := cell) (o := 4224) (a := 16) (b := 16)
    (join (p := cell) (o := 4224) (a := 8) (b := 8)
    (join (p := cell) (o := 4224) (a := 4) (b := 4)
    t4224 t4228) (join (p := cell) (o := 4232) (a := 4) (b := 4)
    t4232 t4236)) (join (p := cell) (o := 4240) (a := 8) (b := 8)
    (join (p := cell) (o := 4240) (a := 4) (b := 4)
    t4240 t4244) (join (p := cell) (o := 4248) (a := 4) (b := 4)
    t4248 t4252))) (join (p := cell) (o := 4256) (a := 16) (b := 16)
    (join (p := cell) (o := 4256) (a := 8) (b := 8)
    (join (p := cell) (o := 4256) (a := 4) (b := 4)
    t4256 t4260) (join (p := cell) (o := 4264) (a := 4) (b := 4)
    t4264 t4268)) (join (p := cell) (o := 4272) (a := 8) (b := 8)
    (join (p := cell) (o := 4272) (a := 4) (b := 4)
    t4272 t4276) (join (p := cell) (o := 4280) (a := 4) (b := 4)
    t4280 t4284))))

end DeletionCapacity.Upper.SmallDSharp10
