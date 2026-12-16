import BdcUpper.TraceQuarterBankParts.Geometry
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private theorem cg192 : transition 192 := by decide +kernel
private theorem cg193 : transition 193 := by decide +kernel
private theorem cg194 : transition 194 := by decide +kernel
private theorem cg195 : transition 195 := by decide +kernel
private theorem cg196 : transition 196 := by decide +kernel
private theorem cg197 : transition 197 := by decide +kernel
private theorem cg198 : transition 198 := by decide +kernel
private theorem cg199 : transition 199 := by decide +kernel
private theorem cg200 : transition 200 := by decide +kernel
private theorem cg201 : transition 201 := by decide +kernel
private theorem cg202 : transition 202 := by decide +kernel
private theorem cg203 : transition 203 := by decide +kernel
private theorem cg204 : transition 204 := by decide +kernel
private theorem cg205 : transition 205 := by decide +kernel
private theorem cg206 : transition 206 := by decide +kernel
private theorem cg207 : transition 207 := by decide +kernel
private theorem cg208 : transition 208 := by decide +kernel
private theorem cg209 : transition 209 := by decide +kernel
private theorem cg210 : transition 210 := by decide +kernel
private theorem cg211 : transition 211 := by decide +kernel
private theorem cg212 : transition 212 := by decide +kernel
private theorem cg213 : transition 213 := by decide +kernel
private theorem cg214 : transition 214 := by decide +kernel
private theorem cg215 : transition 215 := by decide +kernel
private theorem cg216 : transition 216 := by decide +kernel
private theorem cg217 : transition 217 := by decide +kernel
private theorem cg218 : transition 218 := by decide +kernel
private theorem cg219 : transition 219 := by decide +kernel
private theorem cg220 : transition 220 := by decide +kernel
private theorem cg221 : transition 221 := by decide +kernel
private theorem cg222 : transition 222 := by decide +kernel
private theorem cg223 : transition 223 := by decide +kernel
private theorem cg224 : transition 224 := by decide +kernel
private theorem cg225 : transition 225 := by decide +kernel
private theorem cg226 : transition 226 := by decide +kernel
private theorem cg227 : transition 227 := by decide +kernel
private theorem cg228 : transition 228 := by decide +kernel
private theorem cg229 : transition 229 := by decide +kernel
private theorem cg230 : transition 230 := by decide +kernel
private theorem cg231 : transition 231 := by decide +kernel
private theorem cg232 : transition 232 := by decide +kernel
private theorem cg233 : transition 233 := by decide +kernel
private theorem cg234 : transition 234 := by decide +kernel
private theorem cg235 : transition 235 := by decide +kernel
private theorem cg236 : transition 236 := by decide +kernel
private theorem cg237 : transition 237 := by decide +kernel
private theorem cg238 : transition 238 := by decide +kernel
private theorem cg239 : transition 239 := by decide +kernel
private theorem cg240 : transition 240 := by decide +kernel
private theorem cg241 : transition 241 := by decide +kernel
private theorem cg242 : transition 242 := by decide +kernel
private theorem cg243 : transition 243 := by decide +kernel
private theorem cg244 : transition 244 := by decide +kernel
private theorem cg245 : transition 245 := by decide +kernel
private theorem cg246 : transition 246 := by decide +kernel
private theorem cg247 : transition 247 := by decide +kernel
private theorem cg248 : transition 248 := by decide +kernel
private theorem cg249 : transition 249 := by decide +kernel
private theorem cg250 : transition 250 := by decide +kernel
private theorem cg251 : transition 251 := by decide +kernel
private theorem cg252 : transition 252 := by decide +kernel
private theorem cg253 : transition 253 := by decide +kernel
private theorem cg254 : transition 254 := by decide +kernel
private theorem cg255 : transition 255 := by decide +kernel
private theorem cs256 : ∀ i : Fin 0, transition (256+i.val) := fun i => Fin.elim0 i
private theorem cs255 : ∀ i : Fin 1, transition (255+i.val) := tile_cons (P := transition) (o := 255) cg255 cs256
private theorem cs254 : ∀ i : Fin 2, transition (254+i.val) := tile_cons (P := transition) (o := 254) cg254 cs255
private theorem cs253 : ∀ i : Fin 3, transition (253+i.val) := tile_cons (P := transition) (o := 253) cg253 cs254
private theorem cs252 : ∀ i : Fin 4, transition (252+i.val) := tile_cons (P := transition) (o := 252) cg252 cs253
private theorem cs251 : ∀ i : Fin 5, transition (251+i.val) := tile_cons (P := transition) (o := 251) cg251 cs252
private theorem cs250 : ∀ i : Fin 6, transition (250+i.val) := tile_cons (P := transition) (o := 250) cg250 cs251
private theorem cs249 : ∀ i : Fin 7, transition (249+i.val) := tile_cons (P := transition) (o := 249) cg249 cs250
private theorem cs248 : ∀ i : Fin 8, transition (248+i.val) := tile_cons (P := transition) (o := 248) cg248 cs249
private theorem cs247 : ∀ i : Fin 9, transition (247+i.val) := tile_cons (P := transition) (o := 247) cg247 cs248
private theorem cs246 : ∀ i : Fin 10, transition (246+i.val) := tile_cons (P := transition) (o := 246) cg246 cs247
private theorem cs245 : ∀ i : Fin 11, transition (245+i.val) := tile_cons (P := transition) (o := 245) cg245 cs246
private theorem cs244 : ∀ i : Fin 12, transition (244+i.val) := tile_cons (P := transition) (o := 244) cg244 cs245
private theorem cs243 : ∀ i : Fin 13, transition (243+i.val) := tile_cons (P := transition) (o := 243) cg243 cs244
private theorem cs242 : ∀ i : Fin 14, transition (242+i.val) := tile_cons (P := transition) (o := 242) cg242 cs243
private theorem cs241 : ∀ i : Fin 15, transition (241+i.val) := tile_cons (P := transition) (o := 241) cg241 cs242
private theorem cs240 : ∀ i : Fin 16, transition (240+i.val) := tile_cons (P := transition) (o := 240) cg240 cs241
private theorem cs239 : ∀ i : Fin 17, transition (239+i.val) := tile_cons (P := transition) (o := 239) cg239 cs240
private theorem cs238 : ∀ i : Fin 18, transition (238+i.val) := tile_cons (P := transition) (o := 238) cg238 cs239
private theorem cs237 : ∀ i : Fin 19, transition (237+i.val) := tile_cons (P := transition) (o := 237) cg237 cs238
private theorem cs236 : ∀ i : Fin 20, transition (236+i.val) := tile_cons (P := transition) (o := 236) cg236 cs237
private theorem cs235 : ∀ i : Fin 21, transition (235+i.val) := tile_cons (P := transition) (o := 235) cg235 cs236
private theorem cs234 : ∀ i : Fin 22, transition (234+i.val) := tile_cons (P := transition) (o := 234) cg234 cs235
private theorem cs233 : ∀ i : Fin 23, transition (233+i.val) := tile_cons (P := transition) (o := 233) cg233 cs234
private theorem cs232 : ∀ i : Fin 24, transition (232+i.val) := tile_cons (P := transition) (o := 232) cg232 cs233
private theorem cs231 : ∀ i : Fin 25, transition (231+i.val) := tile_cons (P := transition) (o := 231) cg231 cs232
private theorem cs230 : ∀ i : Fin 26, transition (230+i.val) := tile_cons (P := transition) (o := 230) cg230 cs231
private theorem cs229 : ∀ i : Fin 27, transition (229+i.val) := tile_cons (P := transition) (o := 229) cg229 cs230
private theorem cs228 : ∀ i : Fin 28, transition (228+i.val) := tile_cons (P := transition) (o := 228) cg228 cs229
private theorem cs227 : ∀ i : Fin 29, transition (227+i.val) := tile_cons (P := transition) (o := 227) cg227 cs228
private theorem cs226 : ∀ i : Fin 30, transition (226+i.val) := tile_cons (P := transition) (o := 226) cg226 cs227
private theorem cs225 : ∀ i : Fin 31, transition (225+i.val) := tile_cons (P := transition) (o := 225) cg225 cs226
private theorem cs224 : ∀ i : Fin 32, transition (224+i.val) := tile_cons (P := transition) (o := 224) cg224 cs225
private theorem cs223 : ∀ i : Fin 33, transition (223+i.val) := tile_cons (P := transition) (o := 223) cg223 cs224
private theorem cs222 : ∀ i : Fin 34, transition (222+i.val) := tile_cons (P := transition) (o := 222) cg222 cs223
private theorem cs221 : ∀ i : Fin 35, transition (221+i.val) := tile_cons (P := transition) (o := 221) cg221 cs222
private theorem cs220 : ∀ i : Fin 36, transition (220+i.val) := tile_cons (P := transition) (o := 220) cg220 cs221
private theorem cs219 : ∀ i : Fin 37, transition (219+i.val) := tile_cons (P := transition) (o := 219) cg219 cs220
private theorem cs218 : ∀ i : Fin 38, transition (218+i.val) := tile_cons (P := transition) (o := 218) cg218 cs219
private theorem cs217 : ∀ i : Fin 39, transition (217+i.val) := tile_cons (P := transition) (o := 217) cg217 cs218
private theorem cs216 : ∀ i : Fin 40, transition (216+i.val) := tile_cons (P := transition) (o := 216) cg216 cs217
private theorem cs215 : ∀ i : Fin 41, transition (215+i.val) := tile_cons (P := transition) (o := 215) cg215 cs216
private theorem cs214 : ∀ i : Fin 42, transition (214+i.val) := tile_cons (P := transition) (o := 214) cg214 cs215
private theorem cs213 : ∀ i : Fin 43, transition (213+i.val) := tile_cons (P := transition) (o := 213) cg213 cs214
private theorem cs212 : ∀ i : Fin 44, transition (212+i.val) := tile_cons (P := transition) (o := 212) cg212 cs213
private theorem cs211 : ∀ i : Fin 45, transition (211+i.val) := tile_cons (P := transition) (o := 211) cg211 cs212
private theorem cs210 : ∀ i : Fin 46, transition (210+i.val) := tile_cons (P := transition) (o := 210) cg210 cs211
private theorem cs209 : ∀ i : Fin 47, transition (209+i.val) := tile_cons (P := transition) (o := 209) cg209 cs210
private theorem cs208 : ∀ i : Fin 48, transition (208+i.val) := tile_cons (P := transition) (o := 208) cg208 cs209
private theorem cs207 : ∀ i : Fin 49, transition (207+i.val) := tile_cons (P := transition) (o := 207) cg207 cs208
private theorem cs206 : ∀ i : Fin 50, transition (206+i.val) := tile_cons (P := transition) (o := 206) cg206 cs207
private theorem cs205 : ∀ i : Fin 51, transition (205+i.val) := tile_cons (P := transition) (o := 205) cg205 cs206
private theorem cs204 : ∀ i : Fin 52, transition (204+i.val) := tile_cons (P := transition) (o := 204) cg204 cs205
private theorem cs203 : ∀ i : Fin 53, transition (203+i.val) := tile_cons (P := transition) (o := 203) cg203 cs204
private theorem cs202 : ∀ i : Fin 54, transition (202+i.val) := tile_cons (P := transition) (o := 202) cg202 cs203
private theorem cs201 : ∀ i : Fin 55, transition (201+i.val) := tile_cons (P := transition) (o := 201) cg201 cs202
private theorem cs200 : ∀ i : Fin 56, transition (200+i.val) := tile_cons (P := transition) (o := 200) cg200 cs201
private theorem cs199 : ∀ i : Fin 57, transition (199+i.val) := tile_cons (P := transition) (o := 199) cg199 cs200
private theorem cs198 : ∀ i : Fin 58, transition (198+i.val) := tile_cons (P := transition) (o := 198) cg198 cs199
private theorem cs197 : ∀ i : Fin 59, transition (197+i.val) := tile_cons (P := transition) (o := 197) cg197 cs198
private theorem cs196 : ∀ i : Fin 60, transition (196+i.val) := tile_cons (P := transition) (o := 196) cg196 cs197
private theorem cs195 : ∀ i : Fin 61, transition (195+i.val) := tile_cons (P := transition) (o := 195) cg195 cs196
private theorem cs194 : ∀ i : Fin 62, transition (194+i.val) := tile_cons (P := transition) (o := 194) cg194 cs195
private theorem cs193 : ∀ i : Fin 63, transition (193+i.val) := tile_cons (P := transition) (o := 193) cg193 cs194
theorem geomBlock3 : ∀ i : Fin 64, transition (192+i.val) := tile_cons (P := transition) (o := 192) cg192 cs193
end BdcUpper.TraceQuarterBank
