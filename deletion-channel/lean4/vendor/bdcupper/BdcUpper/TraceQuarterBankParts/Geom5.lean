import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg320 : transition 320 := by decide +kernel
private theorem cg321 : transition 321 := by decide +kernel
private theorem cg322 : transition 322 := by decide +kernel
private theorem cg323 : transition 323 := by decide +kernel
private theorem cg324 : transition 324 := by decide +kernel
private theorem cg325 : transition 325 := by decide +kernel
private theorem cg326 : transition 326 := by decide +kernel
private theorem cg327 : transition 327 := by decide +kernel
private theorem cg328 : transition 328 := by decide +kernel
private theorem cg329 : transition 329 := by decide +kernel
private theorem cg330 : transition 330 := by decide +kernel
private theorem cg331 : transition 331 := by decide +kernel
private theorem cg332 : transition 332 := by decide +kernel
private theorem cg333 : transition 333 := by decide +kernel
private theorem cg334 : transition 334 := by decide +kernel
private theorem cg335 : transition 335 := by decide +kernel
private theorem cg336 : transition 336 := by decide +kernel
private theorem cg337 : transition 337 := by decide +kernel
private theorem cg338 : transition 338 := by decide +kernel
private theorem cg339 : transition 339 := by decide +kernel
private theorem cg340 : transition 340 := by decide +kernel
private theorem cg341 : transition 341 := by decide +kernel
private theorem cg342 : transition 342 := by decide +kernel
private theorem cg343 : transition 343 := by decide +kernel
private theorem cg344 : transition 344 := by decide +kernel
private theorem cg345 : transition 345 := by decide +kernel
private theorem cg346 : transition 346 := by decide +kernel
private theorem cg347 : transition 347 := by decide +kernel
private theorem cg348 : transition 348 := by decide +kernel
private theorem cg349 : transition 349 := by decide +kernel
private theorem cg350 : transition 350 := by decide +kernel
private theorem cg351 : transition 351 := by decide +kernel
private theorem cg352 : transition 352 := by decide +kernel
private theorem cg353 : transition 353 := by decide +kernel
private theorem cg354 : transition 354 := by decide +kernel
private theorem cg355 : transition 355 := by decide +kernel
private theorem cg356 : transition 356 := by decide +kernel
private theorem cg357 : transition 357 := by decide +kernel
private theorem cg358 : transition 358 := by decide +kernel
private theorem cg359 : transition 359 := by decide +kernel
private theorem cg360 : transition 360 := by decide +kernel
private theorem cg361 : transition 361 := by decide +kernel
private theorem cg362 : transition 362 := by decide +kernel
private theorem cg363 : transition 363 := by decide +kernel
private theorem cg364 : transition 364 := by decide +kernel
private theorem cg365 : transition 365 := by decide +kernel
private theorem cg366 : transition 366 := by decide +kernel
private theorem cg367 : transition 367 := by decide +kernel
private theorem cg368 : transition 368 := by decide +kernel
private theorem cg369 : transition 369 := by decide +kernel
private theorem cg370 : transition 370 := by decide +kernel
private theorem cg371 : transition 371 := by decide +kernel
private theorem cg372 : transition 372 := by decide +kernel
private theorem cg373 : transition 373 := by decide +kernel
private theorem cg374 : transition 374 := by decide +kernel
private theorem cg375 : transition 375 := by decide +kernel
private theorem cg376 : transition 376 := by decide +kernel
private theorem cg377 : transition 377 := by decide +kernel
private theorem cg378 : transition 378 := by decide +kernel
private theorem cg379 : transition 379 := by decide +kernel
private theorem cg380 : transition 380 := by decide +kernel
private theorem cg381 : transition 381 := by decide +kernel
private theorem cg382 : transition 382 := by decide +kernel
private theorem cg383 : transition 383 := by decide +kernel
private theorem cs384 : ∀ i : Fin 0, transition (384+i.val) := fun i => Fin.elim0 i
private theorem cs383 : ∀ i : Fin 1, transition (383+i.val) := tile_cons (P := transition) (o := 383) cg383 cs384
private theorem cs382 : ∀ i : Fin 2, transition (382+i.val) := tile_cons (P := transition) (o := 382) cg382 cs383
private theorem cs381 : ∀ i : Fin 3, transition (381+i.val) := tile_cons (P := transition) (o := 381) cg381 cs382
private theorem cs380 : ∀ i : Fin 4, transition (380+i.val) := tile_cons (P := transition) (o := 380) cg380 cs381
private theorem cs379 : ∀ i : Fin 5, transition (379+i.val) := tile_cons (P := transition) (o := 379) cg379 cs380
private theorem cs378 : ∀ i : Fin 6, transition (378+i.val) := tile_cons (P := transition) (o := 378) cg378 cs379
private theorem cs377 : ∀ i : Fin 7, transition (377+i.val) := tile_cons (P := transition) (o := 377) cg377 cs378
private theorem cs376 : ∀ i : Fin 8, transition (376+i.val) := tile_cons (P := transition) (o := 376) cg376 cs377
private theorem cs375 : ∀ i : Fin 9, transition (375+i.val) := tile_cons (P := transition) (o := 375) cg375 cs376
private theorem cs374 : ∀ i : Fin 10, transition (374+i.val) := tile_cons (P := transition) (o := 374) cg374 cs375
private theorem cs373 : ∀ i : Fin 11, transition (373+i.val) := tile_cons (P := transition) (o := 373) cg373 cs374
private theorem cs372 : ∀ i : Fin 12, transition (372+i.val) := tile_cons (P := transition) (o := 372) cg372 cs373
private theorem cs371 : ∀ i : Fin 13, transition (371+i.val) := tile_cons (P := transition) (o := 371) cg371 cs372
private theorem cs370 : ∀ i : Fin 14, transition (370+i.val) := tile_cons (P := transition) (o := 370) cg370 cs371
private theorem cs369 : ∀ i : Fin 15, transition (369+i.val) := tile_cons (P := transition) (o := 369) cg369 cs370
private theorem cs368 : ∀ i : Fin 16, transition (368+i.val) := tile_cons (P := transition) (o := 368) cg368 cs369
private theorem cs367 : ∀ i : Fin 17, transition (367+i.val) := tile_cons (P := transition) (o := 367) cg367 cs368
private theorem cs366 : ∀ i : Fin 18, transition (366+i.val) := tile_cons (P := transition) (o := 366) cg366 cs367
private theorem cs365 : ∀ i : Fin 19, transition (365+i.val) := tile_cons (P := transition) (o := 365) cg365 cs366
private theorem cs364 : ∀ i : Fin 20, transition (364+i.val) := tile_cons (P := transition) (o := 364) cg364 cs365
private theorem cs363 : ∀ i : Fin 21, transition (363+i.val) := tile_cons (P := transition) (o := 363) cg363 cs364
private theorem cs362 : ∀ i : Fin 22, transition (362+i.val) := tile_cons (P := transition) (o := 362) cg362 cs363
private theorem cs361 : ∀ i : Fin 23, transition (361+i.val) := tile_cons (P := transition) (o := 361) cg361 cs362
private theorem cs360 : ∀ i : Fin 24, transition (360+i.val) := tile_cons (P := transition) (o := 360) cg360 cs361
private theorem cs359 : ∀ i : Fin 25, transition (359+i.val) := tile_cons (P := transition) (o := 359) cg359 cs360
private theorem cs358 : ∀ i : Fin 26, transition (358+i.val) := tile_cons (P := transition) (o := 358) cg358 cs359
private theorem cs357 : ∀ i : Fin 27, transition (357+i.val) := tile_cons (P := transition) (o := 357) cg357 cs358
private theorem cs356 : ∀ i : Fin 28, transition (356+i.val) := tile_cons (P := transition) (o := 356) cg356 cs357
private theorem cs355 : ∀ i : Fin 29, transition (355+i.val) := tile_cons (P := transition) (o := 355) cg355 cs356
private theorem cs354 : ∀ i : Fin 30, transition (354+i.val) := tile_cons (P := transition) (o := 354) cg354 cs355
private theorem cs353 : ∀ i : Fin 31, transition (353+i.val) := tile_cons (P := transition) (o := 353) cg353 cs354
private theorem cs352 : ∀ i : Fin 32, transition (352+i.val) := tile_cons (P := transition) (o := 352) cg352 cs353
private theorem cs351 : ∀ i : Fin 33, transition (351+i.val) := tile_cons (P := transition) (o := 351) cg351 cs352
private theorem cs350 : ∀ i : Fin 34, transition (350+i.val) := tile_cons (P := transition) (o := 350) cg350 cs351
private theorem cs349 : ∀ i : Fin 35, transition (349+i.val) := tile_cons (P := transition) (o := 349) cg349 cs350
private theorem cs348 : ∀ i : Fin 36, transition (348+i.val) := tile_cons (P := transition) (o := 348) cg348 cs349
private theorem cs347 : ∀ i : Fin 37, transition (347+i.val) := tile_cons (P := transition) (o := 347) cg347 cs348
private theorem cs346 : ∀ i : Fin 38, transition (346+i.val) := tile_cons (P := transition) (o := 346) cg346 cs347
private theorem cs345 : ∀ i : Fin 39, transition (345+i.val) := tile_cons (P := transition) (o := 345) cg345 cs346
private theorem cs344 : ∀ i : Fin 40, transition (344+i.val) := tile_cons (P := transition) (o := 344) cg344 cs345
private theorem cs343 : ∀ i : Fin 41, transition (343+i.val) := tile_cons (P := transition) (o := 343) cg343 cs344
private theorem cs342 : ∀ i : Fin 42, transition (342+i.val) := tile_cons (P := transition) (o := 342) cg342 cs343
private theorem cs341 : ∀ i : Fin 43, transition (341+i.val) := tile_cons (P := transition) (o := 341) cg341 cs342
private theorem cs340 : ∀ i : Fin 44, transition (340+i.val) := tile_cons (P := transition) (o := 340) cg340 cs341
private theorem cs339 : ∀ i : Fin 45, transition (339+i.val) := tile_cons (P := transition) (o := 339) cg339 cs340
private theorem cs338 : ∀ i : Fin 46, transition (338+i.val) := tile_cons (P := transition) (o := 338) cg338 cs339
private theorem cs337 : ∀ i : Fin 47, transition (337+i.val) := tile_cons (P := transition) (o := 337) cg337 cs338
private theorem cs336 : ∀ i : Fin 48, transition (336+i.val) := tile_cons (P := transition) (o := 336) cg336 cs337
private theorem cs335 : ∀ i : Fin 49, transition (335+i.val) := tile_cons (P := transition) (o := 335) cg335 cs336
private theorem cs334 : ∀ i : Fin 50, transition (334+i.val) := tile_cons (P := transition) (o := 334) cg334 cs335
private theorem cs333 : ∀ i : Fin 51, transition (333+i.val) := tile_cons (P := transition) (o := 333) cg333 cs334
private theorem cs332 : ∀ i : Fin 52, transition (332+i.val) := tile_cons (P := transition) (o := 332) cg332 cs333
private theorem cs331 : ∀ i : Fin 53, transition (331+i.val) := tile_cons (P := transition) (o := 331) cg331 cs332
private theorem cs330 : ∀ i : Fin 54, transition (330+i.val) := tile_cons (P := transition) (o := 330) cg330 cs331
private theorem cs329 : ∀ i : Fin 55, transition (329+i.val) := tile_cons (P := transition) (o := 329) cg329 cs330
private theorem cs328 : ∀ i : Fin 56, transition (328+i.val) := tile_cons (P := transition) (o := 328) cg328 cs329
private theorem cs327 : ∀ i : Fin 57, transition (327+i.val) := tile_cons (P := transition) (o := 327) cg327 cs328
private theorem cs326 : ∀ i : Fin 58, transition (326+i.val) := tile_cons (P := transition) (o := 326) cg326 cs327
private theorem cs325 : ∀ i : Fin 59, transition (325+i.val) := tile_cons (P := transition) (o := 325) cg325 cs326
private theorem cs324 : ∀ i : Fin 60, transition (324+i.val) := tile_cons (P := transition) (o := 324) cg324 cs325
private theorem cs323 : ∀ i : Fin 61, transition (323+i.val) := tile_cons (P := transition) (o := 323) cg323 cs324
private theorem cs322 : ∀ i : Fin 62, transition (322+i.val) := tile_cons (P := transition) (o := 322) cg322 cs323
private theorem cs321 : ∀ i : Fin 63, transition (321+i.val) := tile_cons (P := transition) (o := 321) cg321 cs322
theorem geomBlock5 : ∀ i : Fin 64, transition (320+i.val) := tile_cons (P := transition) (o := 320) cg320 cs321
end BdcUpper.TraceQuarterBank
