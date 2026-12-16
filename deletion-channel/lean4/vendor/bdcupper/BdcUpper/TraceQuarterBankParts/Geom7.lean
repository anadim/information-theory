import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg448 : transition 448 := by decide +kernel
private theorem cg449 : transition 449 := by decide +kernel
private theorem cg450 : transition 450 := by decide +kernel
private theorem cg451 : transition 451 := by decide +kernel
private theorem cg452 : transition 452 := by decide +kernel
private theorem cg453 : transition 453 := by decide +kernel
private theorem cg454 : transition 454 := by decide +kernel
private theorem cg455 : transition 455 := by decide +kernel
private theorem cg456 : transition 456 := by decide +kernel
private theorem cg457 : transition 457 := by decide +kernel
private theorem cg458 : transition 458 := by decide +kernel
private theorem cg459 : transition 459 := by decide +kernel
private theorem cg460 : transition 460 := by decide +kernel
private theorem cg461 : transition 461 := by decide +kernel
private theorem cg462 : transition 462 := by decide +kernel
private theorem cg463 : transition 463 := by decide +kernel
private theorem cg464 : transition 464 := by decide +kernel
private theorem cg465 : transition 465 := by decide +kernel
private theorem cg466 : transition 466 := by decide +kernel
private theorem cg467 : transition 467 := by decide +kernel
private theorem cg468 : transition 468 := by decide +kernel
private theorem cg469 : transition 469 := by decide +kernel
private theorem cg470 : transition 470 := by decide +kernel
private theorem cg471 : transition 471 := by decide +kernel
private theorem cg472 : transition 472 := by decide +kernel
private theorem cg473 : transition 473 := by decide +kernel
private theorem cg474 : transition 474 := by decide +kernel
private theorem cg475 : transition 475 := by decide +kernel
private theorem cg476 : transition 476 := by decide +kernel
private theorem cg477 : transition 477 := by decide +kernel
private theorem cg478 : transition 478 := by decide +kernel
private theorem cg479 : transition 479 := by decide +kernel
private theorem cg480 : transition 480 := by decide +kernel
private theorem cg481 : transition 481 := by decide +kernel
private theorem cg482 : transition 482 := by decide +kernel
private theorem cg483 : transition 483 := by decide +kernel
private theorem cg484 : transition 484 := by decide +kernel
private theorem cg485 : transition 485 := by decide +kernel
private theorem cg486 : transition 486 := by decide +kernel
private theorem cg487 : transition 487 := by decide +kernel
private theorem cg488 : transition 488 := by decide +kernel
private theorem cg489 : transition 489 := by decide +kernel
private theorem cg490 : transition 490 := by decide +kernel
private theorem cg491 : transition 491 := by decide +kernel
private theorem cg492 : transition 492 := by decide +kernel
private theorem cg493 : transition 493 := by decide +kernel
private theorem cg494 : transition 494 := by decide +kernel
private theorem cg495 : transition 495 := by decide +kernel
private theorem cg496 : transition 496 := by decide +kernel
private theorem cg497 : transition 497 := by decide +kernel
private theorem cg498 : transition 498 := by decide +kernel
private theorem cg499 : transition 499 := by decide +kernel
private theorem cg500 : transition 500 := by decide +kernel
private theorem cg501 : transition 501 := by decide +kernel
private theorem cg502 : transition 502 := by decide +kernel
private theorem cg503 : transition 503 := by decide +kernel
private theorem cg504 : transition 504 := by decide +kernel
private theorem cg505 : transition 505 := by decide +kernel
private theorem cg506 : transition 506 := by decide +kernel
private theorem cg507 : transition 507 := by decide +kernel
private theorem cg508 : transition 508 := by decide +kernel
private theorem cg509 : transition 509 := by decide +kernel
private theorem cg510 : transition 510 := by decide +kernel
private theorem cg511 : transition 511 := by decide +kernel
private theorem cs512 : ∀ i : Fin 0, transition (512+i.val) := fun i => Fin.elim0 i
private theorem cs511 : ∀ i : Fin 1, transition (511+i.val) := tile_cons (P := transition) (o := 511) cg511 cs512
private theorem cs510 : ∀ i : Fin 2, transition (510+i.val) := tile_cons (P := transition) (o := 510) cg510 cs511
private theorem cs509 : ∀ i : Fin 3, transition (509+i.val) := tile_cons (P := transition) (o := 509) cg509 cs510
private theorem cs508 : ∀ i : Fin 4, transition (508+i.val) := tile_cons (P := transition) (o := 508) cg508 cs509
private theorem cs507 : ∀ i : Fin 5, transition (507+i.val) := tile_cons (P := transition) (o := 507) cg507 cs508
private theorem cs506 : ∀ i : Fin 6, transition (506+i.val) := tile_cons (P := transition) (o := 506) cg506 cs507
private theorem cs505 : ∀ i : Fin 7, transition (505+i.val) := tile_cons (P := transition) (o := 505) cg505 cs506
private theorem cs504 : ∀ i : Fin 8, transition (504+i.val) := tile_cons (P := transition) (o := 504) cg504 cs505
private theorem cs503 : ∀ i : Fin 9, transition (503+i.val) := tile_cons (P := transition) (o := 503) cg503 cs504
private theorem cs502 : ∀ i : Fin 10, transition (502+i.val) := tile_cons (P := transition) (o := 502) cg502 cs503
private theorem cs501 : ∀ i : Fin 11, transition (501+i.val) := tile_cons (P := transition) (o := 501) cg501 cs502
private theorem cs500 : ∀ i : Fin 12, transition (500+i.val) := tile_cons (P := transition) (o := 500) cg500 cs501
private theorem cs499 : ∀ i : Fin 13, transition (499+i.val) := tile_cons (P := transition) (o := 499) cg499 cs500
private theorem cs498 : ∀ i : Fin 14, transition (498+i.val) := tile_cons (P := transition) (o := 498) cg498 cs499
private theorem cs497 : ∀ i : Fin 15, transition (497+i.val) := tile_cons (P := transition) (o := 497) cg497 cs498
private theorem cs496 : ∀ i : Fin 16, transition (496+i.val) := tile_cons (P := transition) (o := 496) cg496 cs497
private theorem cs495 : ∀ i : Fin 17, transition (495+i.val) := tile_cons (P := transition) (o := 495) cg495 cs496
private theorem cs494 : ∀ i : Fin 18, transition (494+i.val) := tile_cons (P := transition) (o := 494) cg494 cs495
private theorem cs493 : ∀ i : Fin 19, transition (493+i.val) := tile_cons (P := transition) (o := 493) cg493 cs494
private theorem cs492 : ∀ i : Fin 20, transition (492+i.val) := tile_cons (P := transition) (o := 492) cg492 cs493
private theorem cs491 : ∀ i : Fin 21, transition (491+i.val) := tile_cons (P := transition) (o := 491) cg491 cs492
private theorem cs490 : ∀ i : Fin 22, transition (490+i.val) := tile_cons (P := transition) (o := 490) cg490 cs491
private theorem cs489 : ∀ i : Fin 23, transition (489+i.val) := tile_cons (P := transition) (o := 489) cg489 cs490
private theorem cs488 : ∀ i : Fin 24, transition (488+i.val) := tile_cons (P := transition) (o := 488) cg488 cs489
private theorem cs487 : ∀ i : Fin 25, transition (487+i.val) := tile_cons (P := transition) (o := 487) cg487 cs488
private theorem cs486 : ∀ i : Fin 26, transition (486+i.val) := tile_cons (P := transition) (o := 486) cg486 cs487
private theorem cs485 : ∀ i : Fin 27, transition (485+i.val) := tile_cons (P := transition) (o := 485) cg485 cs486
private theorem cs484 : ∀ i : Fin 28, transition (484+i.val) := tile_cons (P := transition) (o := 484) cg484 cs485
private theorem cs483 : ∀ i : Fin 29, transition (483+i.val) := tile_cons (P := transition) (o := 483) cg483 cs484
private theorem cs482 : ∀ i : Fin 30, transition (482+i.val) := tile_cons (P := transition) (o := 482) cg482 cs483
private theorem cs481 : ∀ i : Fin 31, transition (481+i.val) := tile_cons (P := transition) (o := 481) cg481 cs482
private theorem cs480 : ∀ i : Fin 32, transition (480+i.val) := tile_cons (P := transition) (o := 480) cg480 cs481
private theorem cs479 : ∀ i : Fin 33, transition (479+i.val) := tile_cons (P := transition) (o := 479) cg479 cs480
private theorem cs478 : ∀ i : Fin 34, transition (478+i.val) := tile_cons (P := transition) (o := 478) cg478 cs479
private theorem cs477 : ∀ i : Fin 35, transition (477+i.val) := tile_cons (P := transition) (o := 477) cg477 cs478
private theorem cs476 : ∀ i : Fin 36, transition (476+i.val) := tile_cons (P := transition) (o := 476) cg476 cs477
private theorem cs475 : ∀ i : Fin 37, transition (475+i.val) := tile_cons (P := transition) (o := 475) cg475 cs476
private theorem cs474 : ∀ i : Fin 38, transition (474+i.val) := tile_cons (P := transition) (o := 474) cg474 cs475
private theorem cs473 : ∀ i : Fin 39, transition (473+i.val) := tile_cons (P := transition) (o := 473) cg473 cs474
private theorem cs472 : ∀ i : Fin 40, transition (472+i.val) := tile_cons (P := transition) (o := 472) cg472 cs473
private theorem cs471 : ∀ i : Fin 41, transition (471+i.val) := tile_cons (P := transition) (o := 471) cg471 cs472
private theorem cs470 : ∀ i : Fin 42, transition (470+i.val) := tile_cons (P := transition) (o := 470) cg470 cs471
private theorem cs469 : ∀ i : Fin 43, transition (469+i.val) := tile_cons (P := transition) (o := 469) cg469 cs470
private theorem cs468 : ∀ i : Fin 44, transition (468+i.val) := tile_cons (P := transition) (o := 468) cg468 cs469
private theorem cs467 : ∀ i : Fin 45, transition (467+i.val) := tile_cons (P := transition) (o := 467) cg467 cs468
private theorem cs466 : ∀ i : Fin 46, transition (466+i.val) := tile_cons (P := transition) (o := 466) cg466 cs467
private theorem cs465 : ∀ i : Fin 47, transition (465+i.val) := tile_cons (P := transition) (o := 465) cg465 cs466
private theorem cs464 : ∀ i : Fin 48, transition (464+i.val) := tile_cons (P := transition) (o := 464) cg464 cs465
private theorem cs463 : ∀ i : Fin 49, transition (463+i.val) := tile_cons (P := transition) (o := 463) cg463 cs464
private theorem cs462 : ∀ i : Fin 50, transition (462+i.val) := tile_cons (P := transition) (o := 462) cg462 cs463
private theorem cs461 : ∀ i : Fin 51, transition (461+i.val) := tile_cons (P := transition) (o := 461) cg461 cs462
private theorem cs460 : ∀ i : Fin 52, transition (460+i.val) := tile_cons (P := transition) (o := 460) cg460 cs461
private theorem cs459 : ∀ i : Fin 53, transition (459+i.val) := tile_cons (P := transition) (o := 459) cg459 cs460
private theorem cs458 : ∀ i : Fin 54, transition (458+i.val) := tile_cons (P := transition) (o := 458) cg458 cs459
private theorem cs457 : ∀ i : Fin 55, transition (457+i.val) := tile_cons (P := transition) (o := 457) cg457 cs458
private theorem cs456 : ∀ i : Fin 56, transition (456+i.val) := tile_cons (P := transition) (o := 456) cg456 cs457
private theorem cs455 : ∀ i : Fin 57, transition (455+i.val) := tile_cons (P := transition) (o := 455) cg455 cs456
private theorem cs454 : ∀ i : Fin 58, transition (454+i.val) := tile_cons (P := transition) (o := 454) cg454 cs455
private theorem cs453 : ∀ i : Fin 59, transition (453+i.val) := tile_cons (P := transition) (o := 453) cg453 cs454
private theorem cs452 : ∀ i : Fin 60, transition (452+i.val) := tile_cons (P := transition) (o := 452) cg452 cs453
private theorem cs451 : ∀ i : Fin 61, transition (451+i.val) := tile_cons (P := transition) (o := 451) cg451 cs452
private theorem cs450 : ∀ i : Fin 62, transition (450+i.val) := tile_cons (P := transition) (o := 450) cg450 cs451
private theorem cs449 : ∀ i : Fin 63, transition (449+i.val) := tile_cons (P := transition) (o := 449) cg449 cs450
theorem geomBlock7 : ∀ i : Fin 64, transition (448+i.val) := tile_cons (P := transition) (o := 448) cg448 cs449
end BdcUpper.TraceQuarterBank
