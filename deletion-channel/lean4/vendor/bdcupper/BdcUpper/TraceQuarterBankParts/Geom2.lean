import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg128 : transition 128 := by decide +kernel
private theorem cg129 : transition 129 := by decide +kernel
private theorem cg130 : transition 130 := by decide +kernel
private theorem cg131 : transition 131 := by decide +kernel
private theorem cg132 : transition 132 := by decide +kernel
private theorem cg133 : transition 133 := by decide +kernel
private theorem cg134 : transition 134 := by decide +kernel
private theorem cg135 : transition 135 := by decide +kernel
private theorem cg136 : transition 136 := by decide +kernel
private theorem cg137 : transition 137 := by decide +kernel
private theorem cg138 : transition 138 := by decide +kernel
private theorem cg139 : transition 139 := by decide +kernel
private theorem cg140 : transition 140 := by decide +kernel
private theorem cg141 : transition 141 := by decide +kernel
private theorem cg142 : transition 142 := by decide +kernel
private theorem cg143 : transition 143 := by decide +kernel
private theorem cg144 : transition 144 := by decide +kernel
private theorem cg145 : transition 145 := by decide +kernel
private theorem cg146 : transition 146 := by decide +kernel
private theorem cg147 : transition 147 := by decide +kernel
private theorem cg148 : transition 148 := by decide +kernel
private theorem cg149 : transition 149 := by decide +kernel
private theorem cg150 : transition 150 := by decide +kernel
private theorem cg151 : transition 151 := by decide +kernel
private theorem cg152 : transition 152 := by decide +kernel
private theorem cg153 : transition 153 := by decide +kernel
private theorem cg154 : transition 154 := by decide +kernel
private theorem cg155 : transition 155 := by decide +kernel
private theorem cg156 : transition 156 := by decide +kernel
private theorem cg157 : transition 157 := by decide +kernel
private theorem cg158 : transition 158 := by decide +kernel
private theorem cg159 : transition 159 := by decide +kernel
private theorem cg160 : transition 160 := by decide +kernel
private theorem cg161 : transition 161 := by decide +kernel
private theorem cg162 : transition 162 := by decide +kernel
private theorem cg163 : transition 163 := by decide +kernel
private theorem cg164 : transition 164 := by decide +kernel
private theorem cg165 : transition 165 := by decide +kernel
private theorem cg166 : transition 166 := by decide +kernel
private theorem cg167 : transition 167 := by decide +kernel
private theorem cg168 : transition 168 := by decide +kernel
private theorem cg169 : transition 169 := by decide +kernel
private theorem cg170 : transition 170 := by decide +kernel
private theorem cg171 : transition 171 := by decide +kernel
private theorem cg172 : transition 172 := by decide +kernel
private theorem cg173 : transition 173 := by decide +kernel
private theorem cg174 : transition 174 := by decide +kernel
private theorem cg175 : transition 175 := by decide +kernel
private theorem cg176 : transition 176 := by decide +kernel
private theorem cg177 : transition 177 := by decide +kernel
private theorem cg178 : transition 178 := by decide +kernel
private theorem cg179 : transition 179 := by decide +kernel
private theorem cg180 : transition 180 := by decide +kernel
private theorem cg181 : transition 181 := by decide +kernel
private theorem cg182 : transition 182 := by decide +kernel
private theorem cg183 : transition 183 := by decide +kernel
private theorem cg184 : transition 184 := by decide +kernel
private theorem cg185 : transition 185 := by decide +kernel
private theorem cg186 : transition 186 := by decide +kernel
private theorem cg187 : transition 187 := by decide +kernel
private theorem cg188 : transition 188 := by decide +kernel
private theorem cg189 : transition 189 := by decide +kernel
private theorem cg190 : transition 190 := by decide +kernel
private theorem cg191 : transition 191 := by decide +kernel
private theorem cs192 : ∀ i : Fin 0, transition (192+i.val) := fun i => Fin.elim0 i
private theorem cs191 : ∀ i : Fin 1, transition (191+i.val) := tile_cons (P := transition) (o := 191) cg191 cs192
private theorem cs190 : ∀ i : Fin 2, transition (190+i.val) := tile_cons (P := transition) (o := 190) cg190 cs191
private theorem cs189 : ∀ i : Fin 3, transition (189+i.val) := tile_cons (P := transition) (o := 189) cg189 cs190
private theorem cs188 : ∀ i : Fin 4, transition (188+i.val) := tile_cons (P := transition) (o := 188) cg188 cs189
private theorem cs187 : ∀ i : Fin 5, transition (187+i.val) := tile_cons (P := transition) (o := 187) cg187 cs188
private theorem cs186 : ∀ i : Fin 6, transition (186+i.val) := tile_cons (P := transition) (o := 186) cg186 cs187
private theorem cs185 : ∀ i : Fin 7, transition (185+i.val) := tile_cons (P := transition) (o := 185) cg185 cs186
private theorem cs184 : ∀ i : Fin 8, transition (184+i.val) := tile_cons (P := transition) (o := 184) cg184 cs185
private theorem cs183 : ∀ i : Fin 9, transition (183+i.val) := tile_cons (P := transition) (o := 183) cg183 cs184
private theorem cs182 : ∀ i : Fin 10, transition (182+i.val) := tile_cons (P := transition) (o := 182) cg182 cs183
private theorem cs181 : ∀ i : Fin 11, transition (181+i.val) := tile_cons (P := transition) (o := 181) cg181 cs182
private theorem cs180 : ∀ i : Fin 12, transition (180+i.val) := tile_cons (P := transition) (o := 180) cg180 cs181
private theorem cs179 : ∀ i : Fin 13, transition (179+i.val) := tile_cons (P := transition) (o := 179) cg179 cs180
private theorem cs178 : ∀ i : Fin 14, transition (178+i.val) := tile_cons (P := transition) (o := 178) cg178 cs179
private theorem cs177 : ∀ i : Fin 15, transition (177+i.val) := tile_cons (P := transition) (o := 177) cg177 cs178
private theorem cs176 : ∀ i : Fin 16, transition (176+i.val) := tile_cons (P := transition) (o := 176) cg176 cs177
private theorem cs175 : ∀ i : Fin 17, transition (175+i.val) := tile_cons (P := transition) (o := 175) cg175 cs176
private theorem cs174 : ∀ i : Fin 18, transition (174+i.val) := tile_cons (P := transition) (o := 174) cg174 cs175
private theorem cs173 : ∀ i : Fin 19, transition (173+i.val) := tile_cons (P := transition) (o := 173) cg173 cs174
private theorem cs172 : ∀ i : Fin 20, transition (172+i.val) := tile_cons (P := transition) (o := 172) cg172 cs173
private theorem cs171 : ∀ i : Fin 21, transition (171+i.val) := tile_cons (P := transition) (o := 171) cg171 cs172
private theorem cs170 : ∀ i : Fin 22, transition (170+i.val) := tile_cons (P := transition) (o := 170) cg170 cs171
private theorem cs169 : ∀ i : Fin 23, transition (169+i.val) := tile_cons (P := transition) (o := 169) cg169 cs170
private theorem cs168 : ∀ i : Fin 24, transition (168+i.val) := tile_cons (P := transition) (o := 168) cg168 cs169
private theorem cs167 : ∀ i : Fin 25, transition (167+i.val) := tile_cons (P := transition) (o := 167) cg167 cs168
private theorem cs166 : ∀ i : Fin 26, transition (166+i.val) := tile_cons (P := transition) (o := 166) cg166 cs167
private theorem cs165 : ∀ i : Fin 27, transition (165+i.val) := tile_cons (P := transition) (o := 165) cg165 cs166
private theorem cs164 : ∀ i : Fin 28, transition (164+i.val) := tile_cons (P := transition) (o := 164) cg164 cs165
private theorem cs163 : ∀ i : Fin 29, transition (163+i.val) := tile_cons (P := transition) (o := 163) cg163 cs164
private theorem cs162 : ∀ i : Fin 30, transition (162+i.val) := tile_cons (P := transition) (o := 162) cg162 cs163
private theorem cs161 : ∀ i : Fin 31, transition (161+i.val) := tile_cons (P := transition) (o := 161) cg161 cs162
private theorem cs160 : ∀ i : Fin 32, transition (160+i.val) := tile_cons (P := transition) (o := 160) cg160 cs161
private theorem cs159 : ∀ i : Fin 33, transition (159+i.val) := tile_cons (P := transition) (o := 159) cg159 cs160
private theorem cs158 : ∀ i : Fin 34, transition (158+i.val) := tile_cons (P := transition) (o := 158) cg158 cs159
private theorem cs157 : ∀ i : Fin 35, transition (157+i.val) := tile_cons (P := transition) (o := 157) cg157 cs158
private theorem cs156 : ∀ i : Fin 36, transition (156+i.val) := tile_cons (P := transition) (o := 156) cg156 cs157
private theorem cs155 : ∀ i : Fin 37, transition (155+i.val) := tile_cons (P := transition) (o := 155) cg155 cs156
private theorem cs154 : ∀ i : Fin 38, transition (154+i.val) := tile_cons (P := transition) (o := 154) cg154 cs155
private theorem cs153 : ∀ i : Fin 39, transition (153+i.val) := tile_cons (P := transition) (o := 153) cg153 cs154
private theorem cs152 : ∀ i : Fin 40, transition (152+i.val) := tile_cons (P := transition) (o := 152) cg152 cs153
private theorem cs151 : ∀ i : Fin 41, transition (151+i.val) := tile_cons (P := transition) (o := 151) cg151 cs152
private theorem cs150 : ∀ i : Fin 42, transition (150+i.val) := tile_cons (P := transition) (o := 150) cg150 cs151
private theorem cs149 : ∀ i : Fin 43, transition (149+i.val) := tile_cons (P := transition) (o := 149) cg149 cs150
private theorem cs148 : ∀ i : Fin 44, transition (148+i.val) := tile_cons (P := transition) (o := 148) cg148 cs149
private theorem cs147 : ∀ i : Fin 45, transition (147+i.val) := tile_cons (P := transition) (o := 147) cg147 cs148
private theorem cs146 : ∀ i : Fin 46, transition (146+i.val) := tile_cons (P := transition) (o := 146) cg146 cs147
private theorem cs145 : ∀ i : Fin 47, transition (145+i.val) := tile_cons (P := transition) (o := 145) cg145 cs146
private theorem cs144 : ∀ i : Fin 48, transition (144+i.val) := tile_cons (P := transition) (o := 144) cg144 cs145
private theorem cs143 : ∀ i : Fin 49, transition (143+i.val) := tile_cons (P := transition) (o := 143) cg143 cs144
private theorem cs142 : ∀ i : Fin 50, transition (142+i.val) := tile_cons (P := transition) (o := 142) cg142 cs143
private theorem cs141 : ∀ i : Fin 51, transition (141+i.val) := tile_cons (P := transition) (o := 141) cg141 cs142
private theorem cs140 : ∀ i : Fin 52, transition (140+i.val) := tile_cons (P := transition) (o := 140) cg140 cs141
private theorem cs139 : ∀ i : Fin 53, transition (139+i.val) := tile_cons (P := transition) (o := 139) cg139 cs140
private theorem cs138 : ∀ i : Fin 54, transition (138+i.val) := tile_cons (P := transition) (o := 138) cg138 cs139
private theorem cs137 : ∀ i : Fin 55, transition (137+i.val) := tile_cons (P := transition) (o := 137) cg137 cs138
private theorem cs136 : ∀ i : Fin 56, transition (136+i.val) := tile_cons (P := transition) (o := 136) cg136 cs137
private theorem cs135 : ∀ i : Fin 57, transition (135+i.val) := tile_cons (P := transition) (o := 135) cg135 cs136
private theorem cs134 : ∀ i : Fin 58, transition (134+i.val) := tile_cons (P := transition) (o := 134) cg134 cs135
private theorem cs133 : ∀ i : Fin 59, transition (133+i.val) := tile_cons (P := transition) (o := 133) cg133 cs134
private theorem cs132 : ∀ i : Fin 60, transition (132+i.val) := tile_cons (P := transition) (o := 132) cg132 cs133
private theorem cs131 : ∀ i : Fin 61, transition (131+i.val) := tile_cons (P := transition) (o := 131) cg131 cs132
private theorem cs130 : ∀ i : Fin 62, transition (130+i.val) := tile_cons (P := transition) (o := 130) cg130 cs131
private theorem cs129 : ∀ i : Fin 63, transition (129+i.val) := tile_cons (P := transition) (o := 129) cg129 cs130
theorem geomBlock2 : ∀ i : Fin 64, transition (128+i.val) := tile_cons (P := transition) (o := 128) cg128 cs129
end BdcUpper.TraceQuarterBank
