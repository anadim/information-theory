import BdcUpper.TailTrace
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BdcUpper.TraceQuarterBank
open BDCFormal
def digits : Nat → Nat → List Bool
  | 0, _ => []
  | j+1, x => x.testBit j :: digits j x
abbrev W := Fin 512
def rawCode (w : W) : Nat := if w.val < 256 then w.val else 511-(w.val-256)
def rawId (x : Nat) : Nat := if x < 256 then x else 256+(511-x)
def word (w : W) := digits 9 (rawCode w)
def dest (w : W) (b : Bool) : W := Fin.ofNat 512 (rawId ((if b then 256 else 0)+rawCode w/2))
def leftOver (w : W) (b : Bool) := (b::word w).drop 9
def transition (i : Nat) : Prop := let w : W := Fin.ofNat 512 i; ∀ b, b::word w = word (dest w b) ++ leftOver w b
instance (i : Nat) : Decidable (transition i) := by unfold transition; infer_instance
end BdcUpper.TraceQuarterBank
