import DeletionCapacity.Upper.ThreeQuarters.QuickCells

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

private theorem t2304 : ∀ j : Fin 8, cell (2304+j.val) :=
  tile quick_sound 2304 8 (by decide +kernel)
private theorem t2312 : ∀ j : Fin 8, cell (2312+j.val) :=
  tile quick_sound 2312 8 (by decide +kernel)
private theorem t2320 : ∀ j : Fin 8, cell (2320+j.val) :=
  tile quick_sound 2320 8 (by decide +kernel)
private theorem t2328 : ∀ j : Fin 8, cell (2328+j.val) :=
  tile quick_sound 2328 8 (by decide +kernel)
private theorem t2336 : ∀ j : Fin 8, cell (2336+j.val) :=
  tile quick_sound 2336 8 (by decide +kernel)
private theorem t2344 : ∀ j : Fin 8, cell (2344+j.val) :=
  tile quick_sound 2344 8 (by decide +kernel)
private theorem t2352 : ∀ j : Fin 8, cell (2352+j.val) :=
  tile quick_sound 2352 8 (by decide +kernel)
private theorem t2360 : ∀ j : Fin 8, cell (2360+j.val) :=
  tile quick_sound 2360 8 (by decide +kernel)
private theorem t2368 : ∀ j : Fin 8, cell (2368+j.val) :=
  tile quick_sound 2368 8 (by decide +kernel)
private theorem t2376 : ∀ j : Fin 8, cell (2376+j.val) :=
  tile quick_sound 2376 8 (by decide +kernel)
private theorem t2384 : ∀ j : Fin 8, cell (2384+j.val) :=
  tile quick_sound 2384 8 (by decide +kernel)
private theorem t2392 : ∀ j : Fin 8, cell (2392+j.val) :=
  tile quick_sound 2392 8 (by decide +kernel)
private theorem t2400 : ∀ j : Fin 8, cell (2400+j.val) :=
  tile quick_sound 2400 8 (by decide +kernel)
private theorem t2408 : ∀ j : Fin 8, cell (2408+j.val) :=
  tile quick_sound 2408 8 (by decide +kernel)
private theorem t2416 : ∀ j : Fin 8, cell (2416+j.val) :=
  tile quick_sound 2416 8 (by decide +kernel)
private theorem t2424 : ∀ j : Fin 8, cell (2424+j.val) :=
  tile quick_sound 2424 8 (by decide +kernel)

theorem rows2304 : ∀ j : Fin 128, cell (2304+j.val) :=
  (join (p := cell) (o := 2304) (a := 64) (b := 64)
    (join (p := cell) (o := 2304) (a := 32) (b := 32)
    (join (p := cell) (o := 2304) (a := 16) (b := 16)
    (join (p := cell) (o := 2304) (a := 8) (b := 8)
    t2304 t2312) (join (p := cell) (o := 2320) (a := 8) (b := 8)
    t2320 t2328)) (join (p := cell) (o := 2336) (a := 16) (b := 16)
    (join (p := cell) (o := 2336) (a := 8) (b := 8)
    t2336 t2344) (join (p := cell) (o := 2352) (a := 8) (b := 8)
    t2352 t2360))) (join (p := cell) (o := 2368) (a := 32) (b := 32)
    (join (p := cell) (o := 2368) (a := 16) (b := 16)
    (join (p := cell) (o := 2368) (a := 8) (b := 8)
    t2368 t2376) (join (p := cell) (o := 2384) (a := 8) (b := 8)
    t2384 t2392)) (join (p := cell) (o := 2400) (a := 16) (b := 16)
    (join (p := cell) (o := 2400) (a := 8) (b := 8)
    t2400 t2408) (join (p := cell) (o := 2416) (a := 8) (b := 8)
    t2416 t2424))))

end DeletionCapacity.Upper.ThreeQuarters
