import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg0 : transition 0 := by decide +kernel
private theorem cg1 : transition 1 := by decide +kernel
private theorem cg2 : transition 2 := by decide +kernel
private theorem cg3 : transition 3 := by decide +kernel
private theorem cg4 : transition 4 := by decide +kernel
private theorem cg5 : transition 5 := by decide +kernel
private theorem cg6 : transition 6 := by decide +kernel
private theorem cg7 : transition 7 := by decide +kernel
private theorem cg8 : transition 8 := by decide +kernel
private theorem cg9 : transition 9 := by decide +kernel
private theorem cg10 : transition 10 := by decide +kernel
private theorem cg11 : transition 11 := by decide +kernel
private theorem cg12 : transition 12 := by decide +kernel
private theorem cg13 : transition 13 := by decide +kernel
private theorem cg14 : transition 14 := by decide +kernel
private theorem cg15 : transition 15 := by decide +kernel
private theorem cg16 : transition 16 := by decide +kernel
private theorem cg17 : transition 17 := by decide +kernel
private theorem cg18 : transition 18 := by decide +kernel
private theorem cg19 : transition 19 := by decide +kernel
private theorem cg20 : transition 20 := by decide +kernel
private theorem cg21 : transition 21 := by decide +kernel
private theorem cg22 : transition 22 := by decide +kernel
private theorem cg23 : transition 23 := by decide +kernel
private theorem cg24 : transition 24 := by decide +kernel
private theorem cg25 : transition 25 := by decide +kernel
private theorem cg26 : transition 26 := by decide +kernel
private theorem cg27 : transition 27 := by decide +kernel
private theorem cg28 : transition 28 := by decide +kernel
private theorem cg29 : transition 29 := by decide +kernel
private theorem cg30 : transition 30 := by decide +kernel
private theorem cg31 : transition 31 := by decide +kernel
private theorem cg32 : transition 32 := by decide +kernel
private theorem cg33 : transition 33 := by decide +kernel
private theorem cg34 : transition 34 := by decide +kernel
private theorem cg35 : transition 35 := by decide +kernel
private theorem cg36 : transition 36 := by decide +kernel
private theorem cg37 : transition 37 := by decide +kernel
private theorem cg38 : transition 38 := by decide +kernel
private theorem cg39 : transition 39 := by decide +kernel
private theorem cg40 : transition 40 := by decide +kernel
private theorem cg41 : transition 41 := by decide +kernel
private theorem cg42 : transition 42 := by decide +kernel
private theorem cg43 : transition 43 := by decide +kernel
private theorem cg44 : transition 44 := by decide +kernel
private theorem cg45 : transition 45 := by decide +kernel
private theorem cg46 : transition 46 := by decide +kernel
private theorem cg47 : transition 47 := by decide +kernel
private theorem cg48 : transition 48 := by decide +kernel
private theorem cg49 : transition 49 := by decide +kernel
private theorem cg50 : transition 50 := by decide +kernel
private theorem cg51 : transition 51 := by decide +kernel
private theorem cg52 : transition 52 := by decide +kernel
private theorem cg53 : transition 53 := by decide +kernel
private theorem cg54 : transition 54 := by decide +kernel
private theorem cg55 : transition 55 := by decide +kernel
private theorem cg56 : transition 56 := by decide +kernel
private theorem cg57 : transition 57 := by decide +kernel
private theorem cg58 : transition 58 := by decide +kernel
private theorem cg59 : transition 59 := by decide +kernel
private theorem cg60 : transition 60 := by decide +kernel
private theorem cg61 : transition 61 := by decide +kernel
private theorem cg62 : transition 62 := by decide +kernel
private theorem cg63 : transition 63 := by decide +kernel
private theorem cs64 : ∀ i : Fin 0, transition (64+i.val) := fun i => Fin.elim0 i
private theorem cs63 : ∀ i : Fin 1, transition (63+i.val) := tile_cons (P := transition) (o := 63) cg63 cs64
private theorem cs62 : ∀ i : Fin 2, transition (62+i.val) := tile_cons (P := transition) (o := 62) cg62 cs63
private theorem cs61 : ∀ i : Fin 3, transition (61+i.val) := tile_cons (P := transition) (o := 61) cg61 cs62
private theorem cs60 : ∀ i : Fin 4, transition (60+i.val) := tile_cons (P := transition) (o := 60) cg60 cs61
private theorem cs59 : ∀ i : Fin 5, transition (59+i.val) := tile_cons (P := transition) (o := 59) cg59 cs60
private theorem cs58 : ∀ i : Fin 6, transition (58+i.val) := tile_cons (P := transition) (o := 58) cg58 cs59
private theorem cs57 : ∀ i : Fin 7, transition (57+i.val) := tile_cons (P := transition) (o := 57) cg57 cs58
private theorem cs56 : ∀ i : Fin 8, transition (56+i.val) := tile_cons (P := transition) (o := 56) cg56 cs57
private theorem cs55 : ∀ i : Fin 9, transition (55+i.val) := tile_cons (P := transition) (o := 55) cg55 cs56
private theorem cs54 : ∀ i : Fin 10, transition (54+i.val) := tile_cons (P := transition) (o := 54) cg54 cs55
private theorem cs53 : ∀ i : Fin 11, transition (53+i.val) := tile_cons (P := transition) (o := 53) cg53 cs54
private theorem cs52 : ∀ i : Fin 12, transition (52+i.val) := tile_cons (P := transition) (o := 52) cg52 cs53
private theorem cs51 : ∀ i : Fin 13, transition (51+i.val) := tile_cons (P := transition) (o := 51) cg51 cs52
private theorem cs50 : ∀ i : Fin 14, transition (50+i.val) := tile_cons (P := transition) (o := 50) cg50 cs51
private theorem cs49 : ∀ i : Fin 15, transition (49+i.val) := tile_cons (P := transition) (o := 49) cg49 cs50
private theorem cs48 : ∀ i : Fin 16, transition (48+i.val) := tile_cons (P := transition) (o := 48) cg48 cs49
private theorem cs47 : ∀ i : Fin 17, transition (47+i.val) := tile_cons (P := transition) (o := 47) cg47 cs48
private theorem cs46 : ∀ i : Fin 18, transition (46+i.val) := tile_cons (P := transition) (o := 46) cg46 cs47
private theorem cs45 : ∀ i : Fin 19, transition (45+i.val) := tile_cons (P := transition) (o := 45) cg45 cs46
private theorem cs44 : ∀ i : Fin 20, transition (44+i.val) := tile_cons (P := transition) (o := 44) cg44 cs45
private theorem cs43 : ∀ i : Fin 21, transition (43+i.val) := tile_cons (P := transition) (o := 43) cg43 cs44
private theorem cs42 : ∀ i : Fin 22, transition (42+i.val) := tile_cons (P := transition) (o := 42) cg42 cs43
private theorem cs41 : ∀ i : Fin 23, transition (41+i.val) := tile_cons (P := transition) (o := 41) cg41 cs42
private theorem cs40 : ∀ i : Fin 24, transition (40+i.val) := tile_cons (P := transition) (o := 40) cg40 cs41
private theorem cs39 : ∀ i : Fin 25, transition (39+i.val) := tile_cons (P := transition) (o := 39) cg39 cs40
private theorem cs38 : ∀ i : Fin 26, transition (38+i.val) := tile_cons (P := transition) (o := 38) cg38 cs39
private theorem cs37 : ∀ i : Fin 27, transition (37+i.val) := tile_cons (P := transition) (o := 37) cg37 cs38
private theorem cs36 : ∀ i : Fin 28, transition (36+i.val) := tile_cons (P := transition) (o := 36) cg36 cs37
private theorem cs35 : ∀ i : Fin 29, transition (35+i.val) := tile_cons (P := transition) (o := 35) cg35 cs36
private theorem cs34 : ∀ i : Fin 30, transition (34+i.val) := tile_cons (P := transition) (o := 34) cg34 cs35
private theorem cs33 : ∀ i : Fin 31, transition (33+i.val) := tile_cons (P := transition) (o := 33) cg33 cs34
private theorem cs32 : ∀ i : Fin 32, transition (32+i.val) := tile_cons (P := transition) (o := 32) cg32 cs33
private theorem cs31 : ∀ i : Fin 33, transition (31+i.val) := tile_cons (P := transition) (o := 31) cg31 cs32
private theorem cs30 : ∀ i : Fin 34, transition (30+i.val) := tile_cons (P := transition) (o := 30) cg30 cs31
private theorem cs29 : ∀ i : Fin 35, transition (29+i.val) := tile_cons (P := transition) (o := 29) cg29 cs30
private theorem cs28 : ∀ i : Fin 36, transition (28+i.val) := tile_cons (P := transition) (o := 28) cg28 cs29
private theorem cs27 : ∀ i : Fin 37, transition (27+i.val) := tile_cons (P := transition) (o := 27) cg27 cs28
private theorem cs26 : ∀ i : Fin 38, transition (26+i.val) := tile_cons (P := transition) (o := 26) cg26 cs27
private theorem cs25 : ∀ i : Fin 39, transition (25+i.val) := tile_cons (P := transition) (o := 25) cg25 cs26
private theorem cs24 : ∀ i : Fin 40, transition (24+i.val) := tile_cons (P := transition) (o := 24) cg24 cs25
private theorem cs23 : ∀ i : Fin 41, transition (23+i.val) := tile_cons (P := transition) (o := 23) cg23 cs24
private theorem cs22 : ∀ i : Fin 42, transition (22+i.val) := tile_cons (P := transition) (o := 22) cg22 cs23
private theorem cs21 : ∀ i : Fin 43, transition (21+i.val) := tile_cons (P := transition) (o := 21) cg21 cs22
private theorem cs20 : ∀ i : Fin 44, transition (20+i.val) := tile_cons (P := transition) (o := 20) cg20 cs21
private theorem cs19 : ∀ i : Fin 45, transition (19+i.val) := tile_cons (P := transition) (o := 19) cg19 cs20
private theorem cs18 : ∀ i : Fin 46, transition (18+i.val) := tile_cons (P := transition) (o := 18) cg18 cs19
private theorem cs17 : ∀ i : Fin 47, transition (17+i.val) := tile_cons (P := transition) (o := 17) cg17 cs18
private theorem cs16 : ∀ i : Fin 48, transition (16+i.val) := tile_cons (P := transition) (o := 16) cg16 cs17
private theorem cs15 : ∀ i : Fin 49, transition (15+i.val) := tile_cons (P := transition) (o := 15) cg15 cs16
private theorem cs14 : ∀ i : Fin 50, transition (14+i.val) := tile_cons (P := transition) (o := 14) cg14 cs15
private theorem cs13 : ∀ i : Fin 51, transition (13+i.val) := tile_cons (P := transition) (o := 13) cg13 cs14
private theorem cs12 : ∀ i : Fin 52, transition (12+i.val) := tile_cons (P := transition) (o := 12) cg12 cs13
private theorem cs11 : ∀ i : Fin 53, transition (11+i.val) := tile_cons (P := transition) (o := 11) cg11 cs12
private theorem cs10 : ∀ i : Fin 54, transition (10+i.val) := tile_cons (P := transition) (o := 10) cg10 cs11
private theorem cs9 : ∀ i : Fin 55, transition (9+i.val) := tile_cons (P := transition) (o := 9) cg9 cs10
private theorem cs8 : ∀ i : Fin 56, transition (8+i.val) := tile_cons (P := transition) (o := 8) cg8 cs9
private theorem cs7 : ∀ i : Fin 57, transition (7+i.val) := tile_cons (P := transition) (o := 7) cg7 cs8
private theorem cs6 : ∀ i : Fin 58, transition (6+i.val) := tile_cons (P := transition) (o := 6) cg6 cs7
private theorem cs5 : ∀ i : Fin 59, transition (5+i.val) := tile_cons (P := transition) (o := 5) cg5 cs6
private theorem cs4 : ∀ i : Fin 60, transition (4+i.val) := tile_cons (P := transition) (o := 4) cg4 cs5
private theorem cs3 : ∀ i : Fin 61, transition (3+i.val) := tile_cons (P := transition) (o := 3) cg3 cs4
private theorem cs2 : ∀ i : Fin 62, transition (2+i.val) := tile_cons (P := transition) (o := 2) cg2 cs3
private theorem cs1 : ∀ i : Fin 63, transition (1+i.val) := tile_cons (P := transition) (o := 1) cg1 cs2
theorem geomBlock0 : ∀ i : Fin 64, transition (0+i.val) := tile_cons (P := transition) (o := 0) cg0 cs1
end BdcUpper.TraceQuarterBank
