import BdcUpper.TraceQuarterBankParts.Geom0
import BdcUpper.TraceQuarterBankParts.Geom1
import BdcUpper.TraceQuarterBankParts.Geom2
import BdcUpper.TraceQuarterBankParts.Geom3
import BdcUpper.TraceQuarterBankParts.Geom4
import BdcUpper.TraceQuarterBankParts.Geom5
import BdcUpper.TraceQuarterBankParts.Geom6
import BdcUpper.TraceQuarterBankParts.Geom7
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
private def geoPiece (i : Nat) : Prop := ∀ j : Fin 64, transition (i*64+j.val)
private theorem cRoot8 : ∀ i : Fin 0, geoPiece (8+i.val) := fun i => Fin.elim0 i
private theorem cRoot7 : ∀ i : Fin 1, geoPiece (7+i.val) := tile_cons (P := geoPiece) (o := 7) geomBlock7 cRoot8
private theorem cRoot6 : ∀ i : Fin 2, geoPiece (6+i.val) := tile_cons (P := geoPiece) (o := 6) geomBlock6 cRoot7
private theorem cRoot5 : ∀ i : Fin 3, geoPiece (5+i.val) := tile_cons (P := geoPiece) (o := 5) geomBlock5 cRoot6
private theorem cRoot4 : ∀ i : Fin 4, geoPiece (4+i.val) := tile_cons (P := geoPiece) (o := 4) geomBlock4 cRoot5
private theorem cRoot3 : ∀ i : Fin 5, geoPiece (3+i.val) := tile_cons (P := geoPiece) (o := 3) geomBlock3 cRoot4
private theorem cRoot2 : ∀ i : Fin 6, geoPiece (2+i.val) := tile_cons (P := geoPiece) (o := 2) geomBlock2 cRoot3
private theorem cRoot1 : ∀ i : Fin 7, geoPiece (1+i.val) := tile_cons (P := geoPiece) (o := 1) geomBlock1 cRoot2
theorem geoRoot : ∀ i : Fin 8, geoPiece (0+i.val) := tile_cons (P := geoPiece) (o := 0) geomBlock0 cRoot1
theorem geometryOK (w : W) (b : Bool) : b::word w = word (dest w b) ++ leftOver w b := by
  have h := finTiles (k := 64) (g := 8) transition (by decide +kernel) (by decide +kernel) (by simpa [geoPiece] using geoRoot) w
  simpa [transition, Fin.ofNat, Nat.mod_eq_of_lt w.isLt] using h b
end BdcUpper.TraceQuarterBank
