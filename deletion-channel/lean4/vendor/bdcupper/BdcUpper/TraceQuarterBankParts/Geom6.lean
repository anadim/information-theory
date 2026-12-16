import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg384 : transition 384 := by decide +kernel
private theorem cg385 : transition 385 := by decide +kernel
private theorem cg386 : transition 386 := by decide +kernel
private theorem cg387 : transition 387 := by decide +kernel
private theorem cg388 : transition 388 := by decide +kernel
private theorem cg389 : transition 389 := by decide +kernel
private theorem cg390 : transition 390 := by decide +kernel
private theorem cg391 : transition 391 := by decide +kernel
private theorem cg392 : transition 392 := by decide +kernel
private theorem cg393 : transition 393 := by decide +kernel
private theorem cg394 : transition 394 := by decide +kernel
private theorem cg395 : transition 395 := by decide +kernel
private theorem cg396 : transition 396 := by decide +kernel
private theorem cg397 : transition 397 := by decide +kernel
private theorem cg398 : transition 398 := by decide +kernel
private theorem cg399 : transition 399 := by decide +kernel
private theorem cg400 : transition 400 := by decide +kernel
private theorem cg401 : transition 401 := by decide +kernel
private theorem cg402 : transition 402 := by decide +kernel
private theorem cg403 : transition 403 := by decide +kernel
private theorem cg404 : transition 404 := by decide +kernel
private theorem cg405 : transition 405 := by decide +kernel
private theorem cg406 : transition 406 := by decide +kernel
private theorem cg407 : transition 407 := by decide +kernel
private theorem cg408 : transition 408 := by decide +kernel
private theorem cg409 : transition 409 := by decide +kernel
private theorem cg410 : transition 410 := by decide +kernel
private theorem cg411 : transition 411 := by decide +kernel
private theorem cg412 : transition 412 := by decide +kernel
private theorem cg413 : transition 413 := by decide +kernel
private theorem cg414 : transition 414 := by decide +kernel
private theorem cg415 : transition 415 := by decide +kernel
private theorem cg416 : transition 416 := by decide +kernel
private theorem cg417 : transition 417 := by decide +kernel
private theorem cg418 : transition 418 := by decide +kernel
private theorem cg419 : transition 419 := by decide +kernel
private theorem cg420 : transition 420 := by decide +kernel
private theorem cg421 : transition 421 := by decide +kernel
private theorem cg422 : transition 422 := by decide +kernel
private theorem cg423 : transition 423 := by decide +kernel
private theorem cg424 : transition 424 := by decide +kernel
private theorem cg425 : transition 425 := by decide +kernel
private theorem cg426 : transition 426 := by decide +kernel
private theorem cg427 : transition 427 := by decide +kernel
private theorem cg428 : transition 428 := by decide +kernel
private theorem cg429 : transition 429 := by decide +kernel
private theorem cg430 : transition 430 := by decide +kernel
private theorem cg431 : transition 431 := by decide +kernel
private theorem cg432 : transition 432 := by decide +kernel
private theorem cg433 : transition 433 := by decide +kernel
private theorem cg434 : transition 434 := by decide +kernel
private theorem cg435 : transition 435 := by decide +kernel
private theorem cg436 : transition 436 := by decide +kernel
private theorem cg437 : transition 437 := by decide +kernel
private theorem cg438 : transition 438 := by decide +kernel
private theorem cg439 : transition 439 := by decide +kernel
private theorem cg440 : transition 440 := by decide +kernel
private theorem cg441 : transition 441 := by decide +kernel
private theorem cg442 : transition 442 := by decide +kernel
private theorem cg443 : transition 443 := by decide +kernel
private theorem cg444 : transition 444 := by decide +kernel
private theorem cg445 : transition 445 := by decide +kernel
private theorem cg446 : transition 446 := by decide +kernel
private theorem cg447 : transition 447 := by decide +kernel
private theorem cs448 : ∀ i : Fin 0, transition (448+i.val) := fun i => Fin.elim0 i
private theorem cs447 : ∀ i : Fin 1, transition (447+i.val) := tile_cons (P := transition) (o := 447) cg447 cs448
private theorem cs446 : ∀ i : Fin 2, transition (446+i.val) := tile_cons (P := transition) (o := 446) cg446 cs447
private theorem cs445 : ∀ i : Fin 3, transition (445+i.val) := tile_cons (P := transition) (o := 445) cg445 cs446
private theorem cs444 : ∀ i : Fin 4, transition (444+i.val) := tile_cons (P := transition) (o := 444) cg444 cs445
private theorem cs443 : ∀ i : Fin 5, transition (443+i.val) := tile_cons (P := transition) (o := 443) cg443 cs444
private theorem cs442 : ∀ i : Fin 6, transition (442+i.val) := tile_cons (P := transition) (o := 442) cg442 cs443
private theorem cs441 : ∀ i : Fin 7, transition (441+i.val) := tile_cons (P := transition) (o := 441) cg441 cs442
private theorem cs440 : ∀ i : Fin 8, transition (440+i.val) := tile_cons (P := transition) (o := 440) cg440 cs441
private theorem cs439 : ∀ i : Fin 9, transition (439+i.val) := tile_cons (P := transition) (o := 439) cg439 cs440
private theorem cs438 : ∀ i : Fin 10, transition (438+i.val) := tile_cons (P := transition) (o := 438) cg438 cs439
private theorem cs437 : ∀ i : Fin 11, transition (437+i.val) := tile_cons (P := transition) (o := 437) cg437 cs438
private theorem cs436 : ∀ i : Fin 12, transition (436+i.val) := tile_cons (P := transition) (o := 436) cg436 cs437
private theorem cs435 : ∀ i : Fin 13, transition (435+i.val) := tile_cons (P := transition) (o := 435) cg435 cs436
private theorem cs434 : ∀ i : Fin 14, transition (434+i.val) := tile_cons (P := transition) (o := 434) cg434 cs435
private theorem cs433 : ∀ i : Fin 15, transition (433+i.val) := tile_cons (P := transition) (o := 433) cg433 cs434
private theorem cs432 : ∀ i : Fin 16, transition (432+i.val) := tile_cons (P := transition) (o := 432) cg432 cs433
private theorem cs431 : ∀ i : Fin 17, transition (431+i.val) := tile_cons (P := transition) (o := 431) cg431 cs432
private theorem cs430 : ∀ i : Fin 18, transition (430+i.val) := tile_cons (P := transition) (o := 430) cg430 cs431
private theorem cs429 : ∀ i : Fin 19, transition (429+i.val) := tile_cons (P := transition) (o := 429) cg429 cs430
private theorem cs428 : ∀ i : Fin 20, transition (428+i.val) := tile_cons (P := transition) (o := 428) cg428 cs429
private theorem cs427 : ∀ i : Fin 21, transition (427+i.val) := tile_cons (P := transition) (o := 427) cg427 cs428
private theorem cs426 : ∀ i : Fin 22, transition (426+i.val) := tile_cons (P := transition) (o := 426) cg426 cs427
private theorem cs425 : ∀ i : Fin 23, transition (425+i.val) := tile_cons (P := transition) (o := 425) cg425 cs426
private theorem cs424 : ∀ i : Fin 24, transition (424+i.val) := tile_cons (P := transition) (o := 424) cg424 cs425
private theorem cs423 : ∀ i : Fin 25, transition (423+i.val) := tile_cons (P := transition) (o := 423) cg423 cs424
private theorem cs422 : ∀ i : Fin 26, transition (422+i.val) := tile_cons (P := transition) (o := 422) cg422 cs423
private theorem cs421 : ∀ i : Fin 27, transition (421+i.val) := tile_cons (P := transition) (o := 421) cg421 cs422
private theorem cs420 : ∀ i : Fin 28, transition (420+i.val) := tile_cons (P := transition) (o := 420) cg420 cs421
private theorem cs419 : ∀ i : Fin 29, transition (419+i.val) := tile_cons (P := transition) (o := 419) cg419 cs420
private theorem cs418 : ∀ i : Fin 30, transition (418+i.val) := tile_cons (P := transition) (o := 418) cg418 cs419
private theorem cs417 : ∀ i : Fin 31, transition (417+i.val) := tile_cons (P := transition) (o := 417) cg417 cs418
private theorem cs416 : ∀ i : Fin 32, transition (416+i.val) := tile_cons (P := transition) (o := 416) cg416 cs417
private theorem cs415 : ∀ i : Fin 33, transition (415+i.val) := tile_cons (P := transition) (o := 415) cg415 cs416
private theorem cs414 : ∀ i : Fin 34, transition (414+i.val) := tile_cons (P := transition) (o := 414) cg414 cs415
private theorem cs413 : ∀ i : Fin 35, transition (413+i.val) := tile_cons (P := transition) (o := 413) cg413 cs414
private theorem cs412 : ∀ i : Fin 36, transition (412+i.val) := tile_cons (P := transition) (o := 412) cg412 cs413
private theorem cs411 : ∀ i : Fin 37, transition (411+i.val) := tile_cons (P := transition) (o := 411) cg411 cs412
private theorem cs410 : ∀ i : Fin 38, transition (410+i.val) := tile_cons (P := transition) (o := 410) cg410 cs411
private theorem cs409 : ∀ i : Fin 39, transition (409+i.val) := tile_cons (P := transition) (o := 409) cg409 cs410
private theorem cs408 : ∀ i : Fin 40, transition (408+i.val) := tile_cons (P := transition) (o := 408) cg408 cs409
private theorem cs407 : ∀ i : Fin 41, transition (407+i.val) := tile_cons (P := transition) (o := 407) cg407 cs408
private theorem cs406 : ∀ i : Fin 42, transition (406+i.val) := tile_cons (P := transition) (o := 406) cg406 cs407
private theorem cs405 : ∀ i : Fin 43, transition (405+i.val) := tile_cons (P := transition) (o := 405) cg405 cs406
private theorem cs404 : ∀ i : Fin 44, transition (404+i.val) := tile_cons (P := transition) (o := 404) cg404 cs405
private theorem cs403 : ∀ i : Fin 45, transition (403+i.val) := tile_cons (P := transition) (o := 403) cg403 cs404
private theorem cs402 : ∀ i : Fin 46, transition (402+i.val) := tile_cons (P := transition) (o := 402) cg402 cs403
private theorem cs401 : ∀ i : Fin 47, transition (401+i.val) := tile_cons (P := transition) (o := 401) cg401 cs402
private theorem cs400 : ∀ i : Fin 48, transition (400+i.val) := tile_cons (P := transition) (o := 400) cg400 cs401
private theorem cs399 : ∀ i : Fin 49, transition (399+i.val) := tile_cons (P := transition) (o := 399) cg399 cs400
private theorem cs398 : ∀ i : Fin 50, transition (398+i.val) := tile_cons (P := transition) (o := 398) cg398 cs399
private theorem cs397 : ∀ i : Fin 51, transition (397+i.val) := tile_cons (P := transition) (o := 397) cg397 cs398
private theorem cs396 : ∀ i : Fin 52, transition (396+i.val) := tile_cons (P := transition) (o := 396) cg396 cs397
private theorem cs395 : ∀ i : Fin 53, transition (395+i.val) := tile_cons (P := transition) (o := 395) cg395 cs396
private theorem cs394 : ∀ i : Fin 54, transition (394+i.val) := tile_cons (P := transition) (o := 394) cg394 cs395
private theorem cs393 : ∀ i : Fin 55, transition (393+i.val) := tile_cons (P := transition) (o := 393) cg393 cs394
private theorem cs392 : ∀ i : Fin 56, transition (392+i.val) := tile_cons (P := transition) (o := 392) cg392 cs393
private theorem cs391 : ∀ i : Fin 57, transition (391+i.val) := tile_cons (P := transition) (o := 391) cg391 cs392
private theorem cs390 : ∀ i : Fin 58, transition (390+i.val) := tile_cons (P := transition) (o := 390) cg390 cs391
private theorem cs389 : ∀ i : Fin 59, transition (389+i.val) := tile_cons (P := transition) (o := 389) cg389 cs390
private theorem cs388 : ∀ i : Fin 60, transition (388+i.val) := tile_cons (P := transition) (o := 388) cg388 cs389
private theorem cs387 : ∀ i : Fin 61, transition (387+i.val) := tile_cons (P := transition) (o := 387) cg387 cs388
private theorem cs386 : ∀ i : Fin 62, transition (386+i.val) := tile_cons (P := transition) (o := 386) cg386 cs387
private theorem cs385 : ∀ i : Fin 63, transition (385+i.val) := tile_cons (P := transition) (o := 385) cg385 cs386
theorem geomBlock6 : ∀ i : Fin 64, transition (384+i.val) := tile_cons (P := transition) (o := 384) cg384 cs385
end BdcUpper.TraceQuarterBank
