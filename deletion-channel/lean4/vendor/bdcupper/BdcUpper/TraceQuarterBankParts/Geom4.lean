import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg256 : transition 256 := by decide +kernel
private theorem cg257 : transition 257 := by decide +kernel
private theorem cg258 : transition 258 := by decide +kernel
private theorem cg259 : transition 259 := by decide +kernel
private theorem cg260 : transition 260 := by decide +kernel
private theorem cg261 : transition 261 := by decide +kernel
private theorem cg262 : transition 262 := by decide +kernel
private theorem cg263 : transition 263 := by decide +kernel
private theorem cg264 : transition 264 := by decide +kernel
private theorem cg265 : transition 265 := by decide +kernel
private theorem cg266 : transition 266 := by decide +kernel
private theorem cg267 : transition 267 := by decide +kernel
private theorem cg268 : transition 268 := by decide +kernel
private theorem cg269 : transition 269 := by decide +kernel
private theorem cg270 : transition 270 := by decide +kernel
private theorem cg271 : transition 271 := by decide +kernel
private theorem cg272 : transition 272 := by decide +kernel
private theorem cg273 : transition 273 := by decide +kernel
private theorem cg274 : transition 274 := by decide +kernel
private theorem cg275 : transition 275 := by decide +kernel
private theorem cg276 : transition 276 := by decide +kernel
private theorem cg277 : transition 277 := by decide +kernel
private theorem cg278 : transition 278 := by decide +kernel
private theorem cg279 : transition 279 := by decide +kernel
private theorem cg280 : transition 280 := by decide +kernel
private theorem cg281 : transition 281 := by decide +kernel
private theorem cg282 : transition 282 := by decide +kernel
private theorem cg283 : transition 283 := by decide +kernel
private theorem cg284 : transition 284 := by decide +kernel
private theorem cg285 : transition 285 := by decide +kernel
private theorem cg286 : transition 286 := by decide +kernel
private theorem cg287 : transition 287 := by decide +kernel
private theorem cg288 : transition 288 := by decide +kernel
private theorem cg289 : transition 289 := by decide +kernel
private theorem cg290 : transition 290 := by decide +kernel
private theorem cg291 : transition 291 := by decide +kernel
private theorem cg292 : transition 292 := by decide +kernel
private theorem cg293 : transition 293 := by decide +kernel
private theorem cg294 : transition 294 := by decide +kernel
private theorem cg295 : transition 295 := by decide +kernel
private theorem cg296 : transition 296 := by decide +kernel
private theorem cg297 : transition 297 := by decide +kernel
private theorem cg298 : transition 298 := by decide +kernel
private theorem cg299 : transition 299 := by decide +kernel
private theorem cg300 : transition 300 := by decide +kernel
private theorem cg301 : transition 301 := by decide +kernel
private theorem cg302 : transition 302 := by decide +kernel
private theorem cg303 : transition 303 := by decide +kernel
private theorem cg304 : transition 304 := by decide +kernel
private theorem cg305 : transition 305 := by decide +kernel
private theorem cg306 : transition 306 := by decide +kernel
private theorem cg307 : transition 307 := by decide +kernel
private theorem cg308 : transition 308 := by decide +kernel
private theorem cg309 : transition 309 := by decide +kernel
private theorem cg310 : transition 310 := by decide +kernel
private theorem cg311 : transition 311 := by decide +kernel
private theorem cg312 : transition 312 := by decide +kernel
private theorem cg313 : transition 313 := by decide +kernel
private theorem cg314 : transition 314 := by decide +kernel
private theorem cg315 : transition 315 := by decide +kernel
private theorem cg316 : transition 316 := by decide +kernel
private theorem cg317 : transition 317 := by decide +kernel
private theorem cg318 : transition 318 := by decide +kernel
private theorem cg319 : transition 319 := by decide +kernel
private theorem cs320 : ∀ i : Fin 0, transition (320+i.val) := fun i => Fin.elim0 i
private theorem cs319 : ∀ i : Fin 1, transition (319+i.val) := tile_cons (P := transition) (o := 319) cg319 cs320
private theorem cs318 : ∀ i : Fin 2, transition (318+i.val) := tile_cons (P := transition) (o := 318) cg318 cs319
private theorem cs317 : ∀ i : Fin 3, transition (317+i.val) := tile_cons (P := transition) (o := 317) cg317 cs318
private theorem cs316 : ∀ i : Fin 4, transition (316+i.val) := tile_cons (P := transition) (o := 316) cg316 cs317
private theorem cs315 : ∀ i : Fin 5, transition (315+i.val) := tile_cons (P := transition) (o := 315) cg315 cs316
private theorem cs314 : ∀ i : Fin 6, transition (314+i.val) := tile_cons (P := transition) (o := 314) cg314 cs315
private theorem cs313 : ∀ i : Fin 7, transition (313+i.val) := tile_cons (P := transition) (o := 313) cg313 cs314
private theorem cs312 : ∀ i : Fin 8, transition (312+i.val) := tile_cons (P := transition) (o := 312) cg312 cs313
private theorem cs311 : ∀ i : Fin 9, transition (311+i.val) := tile_cons (P := transition) (o := 311) cg311 cs312
private theorem cs310 : ∀ i : Fin 10, transition (310+i.val) := tile_cons (P := transition) (o := 310) cg310 cs311
private theorem cs309 : ∀ i : Fin 11, transition (309+i.val) := tile_cons (P := transition) (o := 309) cg309 cs310
private theorem cs308 : ∀ i : Fin 12, transition (308+i.val) := tile_cons (P := transition) (o := 308) cg308 cs309
private theorem cs307 : ∀ i : Fin 13, transition (307+i.val) := tile_cons (P := transition) (o := 307) cg307 cs308
private theorem cs306 : ∀ i : Fin 14, transition (306+i.val) := tile_cons (P := transition) (o := 306) cg306 cs307
private theorem cs305 : ∀ i : Fin 15, transition (305+i.val) := tile_cons (P := transition) (o := 305) cg305 cs306
private theorem cs304 : ∀ i : Fin 16, transition (304+i.val) := tile_cons (P := transition) (o := 304) cg304 cs305
private theorem cs303 : ∀ i : Fin 17, transition (303+i.val) := tile_cons (P := transition) (o := 303) cg303 cs304
private theorem cs302 : ∀ i : Fin 18, transition (302+i.val) := tile_cons (P := transition) (o := 302) cg302 cs303
private theorem cs301 : ∀ i : Fin 19, transition (301+i.val) := tile_cons (P := transition) (o := 301) cg301 cs302
private theorem cs300 : ∀ i : Fin 20, transition (300+i.val) := tile_cons (P := transition) (o := 300) cg300 cs301
private theorem cs299 : ∀ i : Fin 21, transition (299+i.val) := tile_cons (P := transition) (o := 299) cg299 cs300
private theorem cs298 : ∀ i : Fin 22, transition (298+i.val) := tile_cons (P := transition) (o := 298) cg298 cs299
private theorem cs297 : ∀ i : Fin 23, transition (297+i.val) := tile_cons (P := transition) (o := 297) cg297 cs298
private theorem cs296 : ∀ i : Fin 24, transition (296+i.val) := tile_cons (P := transition) (o := 296) cg296 cs297
private theorem cs295 : ∀ i : Fin 25, transition (295+i.val) := tile_cons (P := transition) (o := 295) cg295 cs296
private theorem cs294 : ∀ i : Fin 26, transition (294+i.val) := tile_cons (P := transition) (o := 294) cg294 cs295
private theorem cs293 : ∀ i : Fin 27, transition (293+i.val) := tile_cons (P := transition) (o := 293) cg293 cs294
private theorem cs292 : ∀ i : Fin 28, transition (292+i.val) := tile_cons (P := transition) (o := 292) cg292 cs293
private theorem cs291 : ∀ i : Fin 29, transition (291+i.val) := tile_cons (P := transition) (o := 291) cg291 cs292
private theorem cs290 : ∀ i : Fin 30, transition (290+i.val) := tile_cons (P := transition) (o := 290) cg290 cs291
private theorem cs289 : ∀ i : Fin 31, transition (289+i.val) := tile_cons (P := transition) (o := 289) cg289 cs290
private theorem cs288 : ∀ i : Fin 32, transition (288+i.val) := tile_cons (P := transition) (o := 288) cg288 cs289
private theorem cs287 : ∀ i : Fin 33, transition (287+i.val) := tile_cons (P := transition) (o := 287) cg287 cs288
private theorem cs286 : ∀ i : Fin 34, transition (286+i.val) := tile_cons (P := transition) (o := 286) cg286 cs287
private theorem cs285 : ∀ i : Fin 35, transition (285+i.val) := tile_cons (P := transition) (o := 285) cg285 cs286
private theorem cs284 : ∀ i : Fin 36, transition (284+i.val) := tile_cons (P := transition) (o := 284) cg284 cs285
private theorem cs283 : ∀ i : Fin 37, transition (283+i.val) := tile_cons (P := transition) (o := 283) cg283 cs284
private theorem cs282 : ∀ i : Fin 38, transition (282+i.val) := tile_cons (P := transition) (o := 282) cg282 cs283
private theorem cs281 : ∀ i : Fin 39, transition (281+i.val) := tile_cons (P := transition) (o := 281) cg281 cs282
private theorem cs280 : ∀ i : Fin 40, transition (280+i.val) := tile_cons (P := transition) (o := 280) cg280 cs281
private theorem cs279 : ∀ i : Fin 41, transition (279+i.val) := tile_cons (P := transition) (o := 279) cg279 cs280
private theorem cs278 : ∀ i : Fin 42, transition (278+i.val) := tile_cons (P := transition) (o := 278) cg278 cs279
private theorem cs277 : ∀ i : Fin 43, transition (277+i.val) := tile_cons (P := transition) (o := 277) cg277 cs278
private theorem cs276 : ∀ i : Fin 44, transition (276+i.val) := tile_cons (P := transition) (o := 276) cg276 cs277
private theorem cs275 : ∀ i : Fin 45, transition (275+i.val) := tile_cons (P := transition) (o := 275) cg275 cs276
private theorem cs274 : ∀ i : Fin 46, transition (274+i.val) := tile_cons (P := transition) (o := 274) cg274 cs275
private theorem cs273 : ∀ i : Fin 47, transition (273+i.val) := tile_cons (P := transition) (o := 273) cg273 cs274
private theorem cs272 : ∀ i : Fin 48, transition (272+i.val) := tile_cons (P := transition) (o := 272) cg272 cs273
private theorem cs271 : ∀ i : Fin 49, transition (271+i.val) := tile_cons (P := transition) (o := 271) cg271 cs272
private theorem cs270 : ∀ i : Fin 50, transition (270+i.val) := tile_cons (P := transition) (o := 270) cg270 cs271
private theorem cs269 : ∀ i : Fin 51, transition (269+i.val) := tile_cons (P := transition) (o := 269) cg269 cs270
private theorem cs268 : ∀ i : Fin 52, transition (268+i.val) := tile_cons (P := transition) (o := 268) cg268 cs269
private theorem cs267 : ∀ i : Fin 53, transition (267+i.val) := tile_cons (P := transition) (o := 267) cg267 cs268
private theorem cs266 : ∀ i : Fin 54, transition (266+i.val) := tile_cons (P := transition) (o := 266) cg266 cs267
private theorem cs265 : ∀ i : Fin 55, transition (265+i.val) := tile_cons (P := transition) (o := 265) cg265 cs266
private theorem cs264 : ∀ i : Fin 56, transition (264+i.val) := tile_cons (P := transition) (o := 264) cg264 cs265
private theorem cs263 : ∀ i : Fin 57, transition (263+i.val) := tile_cons (P := transition) (o := 263) cg263 cs264
private theorem cs262 : ∀ i : Fin 58, transition (262+i.val) := tile_cons (P := transition) (o := 262) cg262 cs263
private theorem cs261 : ∀ i : Fin 59, transition (261+i.val) := tile_cons (P := transition) (o := 261) cg261 cs262
private theorem cs260 : ∀ i : Fin 60, transition (260+i.val) := tile_cons (P := transition) (o := 260) cg260 cs261
private theorem cs259 : ∀ i : Fin 61, transition (259+i.val) := tile_cons (P := transition) (o := 259) cg259 cs260
private theorem cs258 : ∀ i : Fin 62, transition (258+i.val) := tile_cons (P := transition) (o := 258) cg258 cs259
private theorem cs257 : ∀ i : Fin 63, transition (257+i.val) := tile_cons (P := transition) (o := 257) cg257 cs258
theorem geomBlock4 : ∀ i : Fin 64, transition (256+i.val) := tile_cons (P := transition) (o := 256) cg256 cs257
end BdcUpper.TraceQuarterBank
