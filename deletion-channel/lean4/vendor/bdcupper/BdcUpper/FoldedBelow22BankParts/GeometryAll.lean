import BdcUpper.FoldedBelow22BankParts.Geometry
import BdcUpper.FastTrace

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.FoldedBelow22Bank

private def piece (i : Nat) : Prop := ∀ j : Fin 128, transition (i*128+j.val)
private theorem groupOK (i : Nat) (ok : allBelow (fun j => decide (transition (i*128+j))) 128 = true) :
    piece i := fun j => of_decide_eq_true (allBelow_sound _ ok j.isLt)
private theorem part0 : piece 0 := groupOK 0 (by decide +kernel)
private theorem part1 : piece 1 := groupOK 1 (by decide +kernel)
private theorem part2 : piece 2 := groupOK 2 (by decide +kernel)
private theorem part3 : piece 3 := groupOK 3 (by decide +kernel)
private theorem part4 : piece 4 := groupOK 4 (by decide +kernel)
private theorem part5 : piece 5 := groupOK 5 (by decide +kernel)
private theorem part6 : piece 6 := groupOK 6 (by decide +kernel)
private theorem part7 : piece 7 := groupOK 7 (by decide +kernel)
private theorem part8 : piece 8 := groupOK 8 (by decide +kernel)
private theorem part9 : piece 9 := groupOK 9 (by decide +kernel)
private theorem part10 : piece 10 := groupOK 10 (by decide +kernel)
private theorem part11 : piece 11 := groupOK 11 (by decide +kernel)
private theorem part12 : piece 12 := groupOK 12 (by decide +kernel)
private theorem part13 : piece 13 := groupOK 13 (by decide +kernel)
private theorem part14 : piece 14 := groupOK 14 (by decide +kernel)
private theorem part15 : piece 15 := groupOK 15 (by decide +kernel)
private theorem part16 : piece 16 := groupOK 16 (by decide +kernel)
private theorem part17 : piece 17 := groupOK 17 (by decide +kernel)
private theorem part18 : piece 18 := groupOK 18 (by decide +kernel)
private theorem part19 : piece 19 := groupOK 19 (by decide +kernel)
private theorem part20 : piece 20 := groupOK 20 (by decide +kernel)
private theorem part21 : piece 21 := groupOK 21 (by decide +kernel)
private theorem part22 : piece 22 := groupOK 22 (by decide +kernel)
private theorem part23 : piece 23 := groupOK 23 (by decide +kernel)
private theorem part24 : piece 24 := groupOK 24 (by decide +kernel)
private theorem part25 : piece 25 := groupOK 25 (by decide +kernel)
private theorem part26 : piece 26 := groupOK 26 (by decide +kernel)
private theorem part27 : piece 27 := groupOK 27 (by decide +kernel)
private theorem part28 : piece 28 := groupOK 28 (by decide +kernel)
private theorem part29 : piece 29 := groupOK 29 (by decide +kernel)
private theorem part30 : piece 30 := groupOK 30 (by decide +kernel)
private theorem part31 : piece 31 := groupOK 31 (by decide +kernel)
private theorem part32 : piece 32 := groupOK 32 (by decide +kernel)
private theorem part33 : piece 33 := groupOK 33 (by decide +kernel)
private theorem part34 : piece 34 := groupOK 34 (by decide +kernel)
private theorem part35 : piece 35 := groupOK 35 (by decide +kernel)
private theorem part36 : piece 36 := groupOK 36 (by decide +kernel)
private theorem part37 : piece 37 := groupOK 37 (by decide +kernel)
private theorem part38 : piece 38 := groupOK 38 (by decide +kernel)
private theorem part39 : piece 39 := groupOK 39 (by decide +kernel)
private theorem part40 : piece 40 := groupOK 40 (by decide +kernel)
private theorem part41 : piece 41 := groupOK 41 (by decide +kernel)
private theorem part42 : piece 42 := groupOK 42 (by decide +kernel)
private theorem part43 : piece 43 := groupOK 43 (by decide +kernel)
private theorem part44 : piece 44 := groupOK 44 (by decide +kernel)
private theorem part45 : piece 45 := groupOK 45 (by decide +kernel)
private theorem part46 : piece 46 := groupOK 46 (by decide +kernel)
private theorem part47 : piece 47 := groupOK 47 (by decide +kernel)
private theorem part48 : piece 48 := groupOK 48 (by decide +kernel)
private theorem part49 : piece 49 := groupOK 49 (by decide +kernel)
private theorem part50 : piece 50 := groupOK 50 (by decide +kernel)
private theorem part51 : piece 51 := groupOK 51 (by decide +kernel)
private theorem part52 : piece 52 := groupOK 52 (by decide +kernel)
private theorem part53 : piece 53 := groupOK 53 (by decide +kernel)
private theorem part54 : piece 54 := groupOK 54 (by decide +kernel)
private theorem rest55 : ∀ i : Fin 0, piece (55+i.val) := fun i => Fin.elim0 i
private theorem rest54 : ∀ i : Fin 1, piece (54+i.val) := tile_cons (P := piece) (o := 54) part54 rest55
private theorem rest53 : ∀ i : Fin 2, piece (53+i.val) := tile_cons (P := piece) (o := 53) part53 rest54
private theorem rest52 : ∀ i : Fin 3, piece (52+i.val) := tile_cons (P := piece) (o := 52) part52 rest53
private theorem rest51 : ∀ i : Fin 4, piece (51+i.val) := tile_cons (P := piece) (o := 51) part51 rest52
private theorem rest50 : ∀ i : Fin 5, piece (50+i.val) := tile_cons (P := piece) (o := 50) part50 rest51
private theorem rest49 : ∀ i : Fin 6, piece (49+i.val) := tile_cons (P := piece) (o := 49) part49 rest50
private theorem rest48 : ∀ i : Fin 7, piece (48+i.val) := tile_cons (P := piece) (o := 48) part48 rest49
private theorem rest47 : ∀ i : Fin 8, piece (47+i.val) := tile_cons (P := piece) (o := 47) part47 rest48
private theorem rest46 : ∀ i : Fin 9, piece (46+i.val) := tile_cons (P := piece) (o := 46) part46 rest47
private theorem rest45 : ∀ i : Fin 10, piece (45+i.val) := tile_cons (P := piece) (o := 45) part45 rest46
private theorem rest44 : ∀ i : Fin 11, piece (44+i.val) := tile_cons (P := piece) (o := 44) part44 rest45
private theorem rest43 : ∀ i : Fin 12, piece (43+i.val) := tile_cons (P := piece) (o := 43) part43 rest44
private theorem rest42 : ∀ i : Fin 13, piece (42+i.val) := tile_cons (P := piece) (o := 42) part42 rest43
private theorem rest41 : ∀ i : Fin 14, piece (41+i.val) := tile_cons (P := piece) (o := 41) part41 rest42
private theorem rest40 : ∀ i : Fin 15, piece (40+i.val) := tile_cons (P := piece) (o := 40) part40 rest41
private theorem rest39 : ∀ i : Fin 16, piece (39+i.val) := tile_cons (P := piece) (o := 39) part39 rest40
private theorem rest38 : ∀ i : Fin 17, piece (38+i.val) := tile_cons (P := piece) (o := 38) part38 rest39
private theorem rest37 : ∀ i : Fin 18, piece (37+i.val) := tile_cons (P := piece) (o := 37) part37 rest38
private theorem rest36 : ∀ i : Fin 19, piece (36+i.val) := tile_cons (P := piece) (o := 36) part36 rest37
private theorem rest35 : ∀ i : Fin 20, piece (35+i.val) := tile_cons (P := piece) (o := 35) part35 rest36
private theorem rest34 : ∀ i : Fin 21, piece (34+i.val) := tile_cons (P := piece) (o := 34) part34 rest35
private theorem rest33 : ∀ i : Fin 22, piece (33+i.val) := tile_cons (P := piece) (o := 33) part33 rest34
private theorem rest32 : ∀ i : Fin 23, piece (32+i.val) := tile_cons (P := piece) (o := 32) part32 rest33
private theorem rest31 : ∀ i : Fin 24, piece (31+i.val) := tile_cons (P := piece) (o := 31) part31 rest32
private theorem rest30 : ∀ i : Fin 25, piece (30+i.val) := tile_cons (P := piece) (o := 30) part30 rest31
private theorem rest29 : ∀ i : Fin 26, piece (29+i.val) := tile_cons (P := piece) (o := 29) part29 rest30
private theorem rest28 : ∀ i : Fin 27, piece (28+i.val) := tile_cons (P := piece) (o := 28) part28 rest29
private theorem rest27 : ∀ i : Fin 28, piece (27+i.val) := tile_cons (P := piece) (o := 27) part27 rest28
private theorem rest26 : ∀ i : Fin 29, piece (26+i.val) := tile_cons (P := piece) (o := 26) part26 rest27
private theorem rest25 : ∀ i : Fin 30, piece (25+i.val) := tile_cons (P := piece) (o := 25) part25 rest26
private theorem rest24 : ∀ i : Fin 31, piece (24+i.val) := tile_cons (P := piece) (o := 24) part24 rest25
private theorem rest23 : ∀ i : Fin 32, piece (23+i.val) := tile_cons (P := piece) (o := 23) part23 rest24
private theorem rest22 : ∀ i : Fin 33, piece (22+i.val) := tile_cons (P := piece) (o := 22) part22 rest23
private theorem rest21 : ∀ i : Fin 34, piece (21+i.val) := tile_cons (P := piece) (o := 21) part21 rest22
private theorem rest20 : ∀ i : Fin 35, piece (20+i.val) := tile_cons (P := piece) (o := 20) part20 rest21
private theorem rest19 : ∀ i : Fin 36, piece (19+i.val) := tile_cons (P := piece) (o := 19) part19 rest20
private theorem rest18 : ∀ i : Fin 37, piece (18+i.val) := tile_cons (P := piece) (o := 18) part18 rest19
private theorem rest17 : ∀ i : Fin 38, piece (17+i.val) := tile_cons (P := piece) (o := 17) part17 rest18
private theorem rest16 : ∀ i : Fin 39, piece (16+i.val) := tile_cons (P := piece) (o := 16) part16 rest17
private theorem rest15 : ∀ i : Fin 40, piece (15+i.val) := tile_cons (P := piece) (o := 15) part15 rest16
private theorem rest14 : ∀ i : Fin 41, piece (14+i.val) := tile_cons (P := piece) (o := 14) part14 rest15
private theorem rest13 : ∀ i : Fin 42, piece (13+i.val) := tile_cons (P := piece) (o := 13) part13 rest14
private theorem rest12 : ∀ i : Fin 43, piece (12+i.val) := tile_cons (P := piece) (o := 12) part12 rest13
private theorem rest11 : ∀ i : Fin 44, piece (11+i.val) := tile_cons (P := piece) (o := 11) part11 rest12
private theorem rest10 : ∀ i : Fin 45, piece (10+i.val) := tile_cons (P := piece) (o := 10) part10 rest11
private theorem rest9 : ∀ i : Fin 46, piece (9+i.val) := tile_cons (P := piece) (o := 9) part9 rest10
private theorem rest8 : ∀ i : Fin 47, piece (8+i.val) := tile_cons (P := piece) (o := 8) part8 rest9
private theorem rest7 : ∀ i : Fin 48, piece (7+i.val) := tile_cons (P := piece) (o := 7) part7 rest8
private theorem rest6 : ∀ i : Fin 49, piece (6+i.val) := tile_cons (P := piece) (o := 6) part6 rest7
private theorem rest5 : ∀ i : Fin 50, piece (5+i.val) := tile_cons (P := piece) (o := 5) part5 rest6
private theorem rest4 : ∀ i : Fin 51, piece (4+i.val) := tile_cons (P := piece) (o := 4) part4 rest5
private theorem rest3 : ∀ i : Fin 52, piece (3+i.val) := tile_cons (P := piece) (o := 3) part3 rest4
private theorem rest2 : ∀ i : Fin 53, piece (2+i.val) := tile_cons (P := piece) (o := 2) part2 rest3
private theorem rest1 : ∀ i : Fin 54, piece (1+i.val) := tile_cons (P := piece) (o := 1) part1 rest2
theorem allPieces : ∀ i : Fin 55, piece (0+i.val) := tile_cons (P := piece) (o := 0) part0 rest1
theorem geometryOK (w : W) (b : Bool) : b::word w = word (dest w b) ++ leftOver w b := by
  have h := finTiles (k := 128) (g := 55) transition (by decide +kernel) (by decide +kernel)
    (by simpa [piece] using allPieces) w
  simpa [transition, Fin.ofNat, Nat.mod_eq_of_lt w.isLt] using h b
end BdcUpper.FoldedBelow22Bank
