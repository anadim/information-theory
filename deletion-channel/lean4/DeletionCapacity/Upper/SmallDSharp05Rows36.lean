import DeletionCapacity.Upper.SmallDSharp05Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

private theorem t2304 : ∀ j : Fin 4, cell (2304+j.val) :=
  tile sound 2304 4 (by decide +kernel)
private theorem t2308 : ∀ j : Fin 4, cell (2308+j.val) :=
  tile sound 2308 4 (by decide +kernel)
private theorem t2312 : ∀ j : Fin 4, cell (2312+j.val) :=
  tile sound 2312 4 (by decide +kernel)
private theorem t2316 : ∀ j : Fin 4, cell (2316+j.val) :=
  tile sound 2316 4 (by decide +kernel)
private theorem t2320 : ∀ j : Fin 4, cell (2320+j.val) :=
  tile sound 2320 4 (by decide +kernel)
private theorem t2324 : ∀ j : Fin 4, cell (2324+j.val) :=
  tile sound 2324 4 (by decide +kernel)
private theorem t2328 : ∀ j : Fin 4, cell (2328+j.val) :=
  tile sound 2328 4 (by decide +kernel)
private theorem t2332 : ∀ j : Fin 4, cell (2332+j.val) :=
  tile sound 2332 4 (by decide +kernel)
private theorem t2336 : ∀ j : Fin 4, cell (2336+j.val) :=
  tile sound 2336 4 (by decide +kernel)
private theorem t2340 : ∀ j : Fin 4, cell (2340+j.val) :=
  tile sound 2340 4 (by decide +kernel)
private theorem t2344 : ∀ j : Fin 4, cell (2344+j.val) :=
  tile sound 2344 4 (by decide +kernel)
private theorem t2348 : ∀ j : Fin 4, cell (2348+j.val) :=
  tile sound 2348 4 (by decide +kernel)
private theorem t2352 : ∀ j : Fin 4, cell (2352+j.val) :=
  tile sound 2352 4 (by decide +kernel)
private theorem t2356 : ∀ j : Fin 4, cell (2356+j.val) :=
  tile sound 2356 4 (by decide +kernel)
private theorem t2360 : ∀ j : Fin 4, cell (2360+j.val) :=
  tile sound 2360 4 (by decide +kernel)
private theorem t2364 : ∀ j : Fin 4, cell (2364+j.val) :=
  tile sound 2364 4 (by decide +kernel)

theorem rows2304 : ∀ j : Fin 64, cell (2304+j.val) :=
  (join (p := cell) (o := 2304) (a := 32) (b := 32)
    (join (p := cell) (o := 2304) (a := 16) (b := 16)
    (join (p := cell) (o := 2304) (a := 8) (b := 8)
    (join (p := cell) (o := 2304) (a := 4) (b := 4)
    t2304 t2308) (join (p := cell) (o := 2312) (a := 4) (b := 4)
    t2312 t2316)) (join (p := cell) (o := 2320) (a := 8) (b := 8)
    (join (p := cell) (o := 2320) (a := 4) (b := 4)
    t2320 t2324) (join (p := cell) (o := 2328) (a := 4) (b := 4)
    t2328 t2332))) (join (p := cell) (o := 2336) (a := 16) (b := 16)
    (join (p := cell) (o := 2336) (a := 8) (b := 8)
    (join (p := cell) (o := 2336) (a := 4) (b := 4)
    t2336 t2340) (join (p := cell) (o := 2344) (a := 4) (b := 4)
    t2344 t2348)) (join (p := cell) (o := 2352) (a := 8) (b := 8)
    (join (p := cell) (o := 2352) (a := 4) (b := 4)
    t2352 t2356) (join (p := cell) (o := 2360) (a := 4) (b := 4)
    t2360 t2364))))

end DeletionCapacity.Upper.SmallDSharp05
