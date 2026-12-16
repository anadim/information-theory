import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg64 : transition 64 := by decide +kernel
private theorem cg65 : transition 65 := by decide +kernel
private theorem cg66 : transition 66 := by decide +kernel
private theorem cg67 : transition 67 := by decide +kernel
private theorem cg68 : transition 68 := by decide +kernel
private theorem cg69 : transition 69 := by decide +kernel
private theorem cg70 : transition 70 := by decide +kernel
private theorem cg71 : transition 71 := by decide +kernel
private theorem cg72 : transition 72 := by decide +kernel
private theorem cg73 : transition 73 := by decide +kernel
private theorem cg74 : transition 74 := by decide +kernel
private theorem cg75 : transition 75 := by decide +kernel
private theorem cg76 : transition 76 := by decide +kernel
private theorem cg77 : transition 77 := by decide +kernel
private theorem cg78 : transition 78 := by decide +kernel
private theorem cg79 : transition 79 := by decide +kernel
private theorem cg80 : transition 80 := by decide +kernel
private theorem cg81 : transition 81 := by decide +kernel
private theorem cg82 : transition 82 := by decide +kernel
private theorem cg83 : transition 83 := by decide +kernel
private theorem cg84 : transition 84 := by decide +kernel
private theorem cg85 : transition 85 := by decide +kernel
private theorem cg86 : transition 86 := by decide +kernel
private theorem cg87 : transition 87 := by decide +kernel
private theorem cg88 : transition 88 := by decide +kernel
private theorem cg89 : transition 89 := by decide +kernel
private theorem cg90 : transition 90 := by decide +kernel
private theorem cg91 : transition 91 := by decide +kernel
private theorem cg92 : transition 92 := by decide +kernel
private theorem cg93 : transition 93 := by decide +kernel
private theorem cg94 : transition 94 := by decide +kernel
private theorem cg95 : transition 95 := by decide +kernel
private theorem cg96 : transition 96 := by decide +kernel
private theorem cg97 : transition 97 := by decide +kernel
private theorem cg98 : transition 98 := by decide +kernel
private theorem cg99 : transition 99 := by decide +kernel
private theorem cg100 : transition 100 := by decide +kernel
private theorem cg101 : transition 101 := by decide +kernel
private theorem cg102 : transition 102 := by decide +kernel
private theorem cg103 : transition 103 := by decide +kernel
private theorem cg104 : transition 104 := by decide +kernel
private theorem cg105 : transition 105 := by decide +kernel
private theorem cg106 : transition 106 := by decide +kernel
private theorem cg107 : transition 107 := by decide +kernel
private theorem cg108 : transition 108 := by decide +kernel
private theorem cg109 : transition 109 := by decide +kernel
private theorem cg110 : transition 110 := by decide +kernel
private theorem cg111 : transition 111 := by decide +kernel
private theorem cg112 : transition 112 := by decide +kernel
private theorem cg113 : transition 113 := by decide +kernel
private theorem cg114 : transition 114 := by decide +kernel
private theorem cg115 : transition 115 := by decide +kernel
private theorem cg116 : transition 116 := by decide +kernel
private theorem cg117 : transition 117 := by decide +kernel
private theorem cg118 : transition 118 := by decide +kernel
private theorem cg119 : transition 119 := by decide +kernel
private theorem cg120 : transition 120 := by decide +kernel
private theorem cg121 : transition 121 := by decide +kernel
private theorem cg122 : transition 122 := by decide +kernel
private theorem cg123 : transition 123 := by decide +kernel
private theorem cg124 : transition 124 := by decide +kernel
private theorem cg125 : transition 125 := by decide +kernel
private theorem cg126 : transition 126 := by decide +kernel
private theorem cg127 : transition 127 := by decide +kernel
private theorem cs128 : ∀ i : Fin 0, transition (128+i.val) := fun i => Fin.elim0 i
private theorem cs127 : ∀ i : Fin 1, transition (127+i.val) := tile_cons (P := transition) (o := 127) cg127 cs128
private theorem cs126 : ∀ i : Fin 2, transition (126+i.val) := tile_cons (P := transition) (o := 126) cg126 cs127
private theorem cs125 : ∀ i : Fin 3, transition (125+i.val) := tile_cons (P := transition) (o := 125) cg125 cs126
private theorem cs124 : ∀ i : Fin 4, transition (124+i.val) := tile_cons (P := transition) (o := 124) cg124 cs125
private theorem cs123 : ∀ i : Fin 5, transition (123+i.val) := tile_cons (P := transition) (o := 123) cg123 cs124
private theorem cs122 : ∀ i : Fin 6, transition (122+i.val) := tile_cons (P := transition) (o := 122) cg122 cs123
private theorem cs121 : ∀ i : Fin 7, transition (121+i.val) := tile_cons (P := transition) (o := 121) cg121 cs122
private theorem cs120 : ∀ i : Fin 8, transition (120+i.val) := tile_cons (P := transition) (o := 120) cg120 cs121
private theorem cs119 : ∀ i : Fin 9, transition (119+i.val) := tile_cons (P := transition) (o := 119) cg119 cs120
private theorem cs118 : ∀ i : Fin 10, transition (118+i.val) := tile_cons (P := transition) (o := 118) cg118 cs119
private theorem cs117 : ∀ i : Fin 11, transition (117+i.val) := tile_cons (P := transition) (o := 117) cg117 cs118
private theorem cs116 : ∀ i : Fin 12, transition (116+i.val) := tile_cons (P := transition) (o := 116) cg116 cs117
private theorem cs115 : ∀ i : Fin 13, transition (115+i.val) := tile_cons (P := transition) (o := 115) cg115 cs116
private theorem cs114 : ∀ i : Fin 14, transition (114+i.val) := tile_cons (P := transition) (o := 114) cg114 cs115
private theorem cs113 : ∀ i : Fin 15, transition (113+i.val) := tile_cons (P := transition) (o := 113) cg113 cs114
private theorem cs112 : ∀ i : Fin 16, transition (112+i.val) := tile_cons (P := transition) (o := 112) cg112 cs113
private theorem cs111 : ∀ i : Fin 17, transition (111+i.val) := tile_cons (P := transition) (o := 111) cg111 cs112
private theorem cs110 : ∀ i : Fin 18, transition (110+i.val) := tile_cons (P := transition) (o := 110) cg110 cs111
private theorem cs109 : ∀ i : Fin 19, transition (109+i.val) := tile_cons (P := transition) (o := 109) cg109 cs110
private theorem cs108 : ∀ i : Fin 20, transition (108+i.val) := tile_cons (P := transition) (o := 108) cg108 cs109
private theorem cs107 : ∀ i : Fin 21, transition (107+i.val) := tile_cons (P := transition) (o := 107) cg107 cs108
private theorem cs106 : ∀ i : Fin 22, transition (106+i.val) := tile_cons (P := transition) (o := 106) cg106 cs107
private theorem cs105 : ∀ i : Fin 23, transition (105+i.val) := tile_cons (P := transition) (o := 105) cg105 cs106
private theorem cs104 : ∀ i : Fin 24, transition (104+i.val) := tile_cons (P := transition) (o := 104) cg104 cs105
private theorem cs103 : ∀ i : Fin 25, transition (103+i.val) := tile_cons (P := transition) (o := 103) cg103 cs104
private theorem cs102 : ∀ i : Fin 26, transition (102+i.val) := tile_cons (P := transition) (o := 102) cg102 cs103
private theorem cs101 : ∀ i : Fin 27, transition (101+i.val) := tile_cons (P := transition) (o := 101) cg101 cs102
private theorem cs100 : ∀ i : Fin 28, transition (100+i.val) := tile_cons (P := transition) (o := 100) cg100 cs101
private theorem cs99 : ∀ i : Fin 29, transition (99+i.val) := tile_cons (P := transition) (o := 99) cg99 cs100
private theorem cs98 : ∀ i : Fin 30, transition (98+i.val) := tile_cons (P := transition) (o := 98) cg98 cs99
private theorem cs97 : ∀ i : Fin 31, transition (97+i.val) := tile_cons (P := transition) (o := 97) cg97 cs98
private theorem cs96 : ∀ i : Fin 32, transition (96+i.val) := tile_cons (P := transition) (o := 96) cg96 cs97
private theorem cs95 : ∀ i : Fin 33, transition (95+i.val) := tile_cons (P := transition) (o := 95) cg95 cs96
private theorem cs94 : ∀ i : Fin 34, transition (94+i.val) := tile_cons (P := transition) (o := 94) cg94 cs95
private theorem cs93 : ∀ i : Fin 35, transition (93+i.val) := tile_cons (P := transition) (o := 93) cg93 cs94
private theorem cs92 : ∀ i : Fin 36, transition (92+i.val) := tile_cons (P := transition) (o := 92) cg92 cs93
private theorem cs91 : ∀ i : Fin 37, transition (91+i.val) := tile_cons (P := transition) (o := 91) cg91 cs92
private theorem cs90 : ∀ i : Fin 38, transition (90+i.val) := tile_cons (P := transition) (o := 90) cg90 cs91
private theorem cs89 : ∀ i : Fin 39, transition (89+i.val) := tile_cons (P := transition) (o := 89) cg89 cs90
private theorem cs88 : ∀ i : Fin 40, transition (88+i.val) := tile_cons (P := transition) (o := 88) cg88 cs89
private theorem cs87 : ∀ i : Fin 41, transition (87+i.val) := tile_cons (P := transition) (o := 87) cg87 cs88
private theorem cs86 : ∀ i : Fin 42, transition (86+i.val) := tile_cons (P := transition) (o := 86) cg86 cs87
private theorem cs85 : ∀ i : Fin 43, transition (85+i.val) := tile_cons (P := transition) (o := 85) cg85 cs86
private theorem cs84 : ∀ i : Fin 44, transition (84+i.val) := tile_cons (P := transition) (o := 84) cg84 cs85
private theorem cs83 : ∀ i : Fin 45, transition (83+i.val) := tile_cons (P := transition) (o := 83) cg83 cs84
private theorem cs82 : ∀ i : Fin 46, transition (82+i.val) := tile_cons (P := transition) (o := 82) cg82 cs83
private theorem cs81 : ∀ i : Fin 47, transition (81+i.val) := tile_cons (P := transition) (o := 81) cg81 cs82
private theorem cs80 : ∀ i : Fin 48, transition (80+i.val) := tile_cons (P := transition) (o := 80) cg80 cs81
private theorem cs79 : ∀ i : Fin 49, transition (79+i.val) := tile_cons (P := transition) (o := 79) cg79 cs80
private theorem cs78 : ∀ i : Fin 50, transition (78+i.val) := tile_cons (P := transition) (o := 78) cg78 cs79
private theorem cs77 : ∀ i : Fin 51, transition (77+i.val) := tile_cons (P := transition) (o := 77) cg77 cs78
private theorem cs76 : ∀ i : Fin 52, transition (76+i.val) := tile_cons (P := transition) (o := 76) cg76 cs77
private theorem cs75 : ∀ i : Fin 53, transition (75+i.val) := tile_cons (P := transition) (o := 75) cg75 cs76
private theorem cs74 : ∀ i : Fin 54, transition (74+i.val) := tile_cons (P := transition) (o := 74) cg74 cs75
private theorem cs73 : ∀ i : Fin 55, transition (73+i.val) := tile_cons (P := transition) (o := 73) cg73 cs74
private theorem cs72 : ∀ i : Fin 56, transition (72+i.val) := tile_cons (P := transition) (o := 72) cg72 cs73
private theorem cs71 : ∀ i : Fin 57, transition (71+i.val) := tile_cons (P := transition) (o := 71) cg71 cs72
private theorem cs70 : ∀ i : Fin 58, transition (70+i.val) := tile_cons (P := transition) (o := 70) cg70 cs71
private theorem cs69 : ∀ i : Fin 59, transition (69+i.val) := tile_cons (P := transition) (o := 69) cg69 cs70
private theorem cs68 : ∀ i : Fin 60, transition (68+i.val) := tile_cons (P := transition) (o := 68) cg68 cs69
private theorem cs67 : ∀ i : Fin 61, transition (67+i.val) := tile_cons (P := transition) (o := 67) cg67 cs68
private theorem cs66 : ∀ i : Fin 62, transition (66+i.val) := tile_cons (P := transition) (o := 66) cg66 cs67
private theorem cs65 : ∀ i : Fin 63, transition (65+i.val) := tile_cons (P := transition) (o := 65) cg65 cs66
theorem geomBlock1 : ∀ i : Fin 64, transition (64+i.val) := tile_cons (P := transition) (o := 64) cg64 cs65
end BdcUpper.TraceQuarterBank
