import BdcUpper.FoldedBelow22BankParts.GeometryAll
import BdcUpper.FoldedBelow22BankParts.Codes
import BdcUpper.FoldedBelow22BankParts.Vals0
import BdcUpper.FoldedBelow22BankParts.Vals1
import BdcUpper.FoldedBelow22BankParts.Vals2
import BdcUpper.FoldedBelow22BankParts.Vals3
import BdcUpper.FoldedBelow22BankParts.Vals4
import BdcUpper.FoldedBelow22BankParts.Vals5
import BdcUpper.FoldedBelow22BankParts.Vals6
import BdcUpper.FoldedBelow22BankParts.Vals7
import BdcUpper.FoldedBelow22BankParts.Vals8
import BdcUpper.FoldedBelow22BankParts.Vals9
import BdcUpper.FoldedBelow22BankParts.Vals10
import BdcUpper.FoldedBelow22BankParts.Vals11
import BdcUpper.FoldedBelow22BankParts.Vals12
import BdcUpper.FoldedBelow22BankParts.Vals13
import BdcUpper.FoldedBelow22BankParts.Vals14
import BdcUpper.FoldedBelow22BankParts.Vals15
import BdcUpper.FoldedBelow22BankParts.Vals16
import BdcUpper.FoldedBelow22BankParts.Vals17
import BdcUpper.FoldedBelow22BankParts.Vals18
import BdcUpper.FoldedBelow22BankParts.Vals19
import BdcUpper.FoldedBelow22BankParts.Vals20
import BdcUpper.FoldedBelow22BankParts.Vals21
import BdcUpper.FoldedBelow22BankParts.Vals22
import BdcUpper.FoldedBelow22BankParts.Vals23
import BdcUpper.FoldedBelow22BankParts.Vals24
import BdcUpper.FoldedBelow22BankParts.Vals25
import BdcUpper.FoldedBelow22BankParts.Vals26
import BdcUpper.FoldedBelow22BankParts.Vals27
import BdcUpper.FoldedBelow22BankParts.Vals28
import BdcUpper.FoldedBelow22BankParts.Vals29
import BdcUpper.FoldedBelow22BankParts.Vals30
import BdcUpper.FoldedBelow22BankParts.Vals31
import BdcUpper.FoldedBelow22BankParts.Vals32
import BdcUpper.FoldedBelow22BankParts.Vals33
import BdcUpper.FoldedBelow22BankParts.Vals34
import BdcUpper.FoldedBelow22BankParts.Vals35
import BdcUpper.FoldedBelow22BankParts.Vals36
import BdcUpper.FoldedBelow22BankParts.Vals37
import BdcUpper.FoldedBelow22BankParts.Vals38
import BdcUpper.FoldedBelow22BankParts.Vals39
import BdcUpper.FoldedBelow22BankParts.Vals40
import BdcUpper.FoldedBelow22BankParts.Vals41
import BdcUpper.FoldedBelow22BankParts.Vals42
import BdcUpper.FoldedBelow22BankParts.Vals43
import BdcUpper.FoldedBelow22BankParts.Vals44
import BdcUpper.FoldedBelow22BankParts.Vals45
import BdcUpper.FoldedBelow22BankParts.Vals46
import BdcUpper.FoldedBelow22BankParts.Vals47
import BdcUpper.FoldedBelow22BankParts.Vals48
import BdcUpper.FoldedBelow22BankParts.Vals49
import BdcUpper.FoldedBelow22BankParts.Vals50
import BdcUpper.FoldedBelow22BankParts.Vals51
import BdcUpper.FoldedBelow22BankParts.Vals52
import BdcUpper.FoldedBelow22BankParts.Vals53
import BdcUpper.FoldedBelow22BankParts.Vals54

-- Exact source SHA256: fea106b0d67bb22a1da133d6b02d676d991129a9d91d14a9a44433d3c9196157
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace BdcUpper.FoldedBelow22Bank
open BDCFormal
def hp (i : Nat) : Nat := (if i/64 < 27 then (if i/64 < 13 then (if i/64 < 6 then (if i/64 < 3 then (if i/64 < 1 then hpBlock0 (i%64) else (if i/64 < 2 then hpBlock1 (i%64) else hpBlock2 (i%64))) else (if i/64 < 4 then hpBlock3 (i%64) else (if i/64 < 5 then hpBlock4 (i%64) else hpBlock5 (i%64)))) else (if i/64 < 9 then (if i/64 < 7 then hpBlock6 (i%64) else (if i/64 < 8 then hpBlock7 (i%64) else hpBlock8 (i%64))) else (if i/64 < 11 then (if i/64 < 10 then hpBlock9 (i%64) else hpBlock10 (i%64)) else (if i/64 < 12 then hpBlock11 (i%64) else hpBlock12 (i%64))))) else (if i/64 < 20 then (if i/64 < 16 then (if i/64 < 14 then hpBlock13 (i%64) else (if i/64 < 15 then hpBlock14 (i%64) else hpBlock15 (i%64))) else (if i/64 < 18 then (if i/64 < 17 then hpBlock16 (i%64) else hpBlock17 (i%64)) else (if i/64 < 19 then hpBlock18 (i%64) else hpBlock19 (i%64)))) else (if i/64 < 23 then (if i/64 < 21 then hpBlock20 (i%64) else (if i/64 < 22 then hpBlock21 (i%64) else hpBlock22 (i%64))) else (if i/64 < 25 then (if i/64 < 24 then hpBlock23 (i%64) else hpBlock24 (i%64)) else (if i/64 < 26 then hpBlock25 (i%64) else hpBlock26 (i%64)))))) else (if i/64 < 41 then (if i/64 < 34 then (if i/64 < 30 then (if i/64 < 28 then hpBlock27 (i%64) else (if i/64 < 29 then hpBlock28 (i%64) else hpBlock29 (i%64))) else (if i/64 < 32 then (if i/64 < 31 then hpBlock30 (i%64) else hpBlock31 (i%64)) else (if i/64 < 33 then hpBlock32 (i%64) else hpBlock33 (i%64)))) else (if i/64 < 37 then (if i/64 < 35 then hpBlock34 (i%64) else (if i/64 < 36 then hpBlock35 (i%64) else hpBlock36 (i%64))) else (if i/64 < 39 then (if i/64 < 38 then hpBlock37 (i%64) else hpBlock38 (i%64)) else (if i/64 < 40 then hpBlock39 (i%64) else hpBlock40 (i%64))))) else (if i/64 < 48 then (if i/64 < 44 then (if i/64 < 42 then hpBlock41 (i%64) else (if i/64 < 43 then hpBlock42 (i%64) else hpBlock43 (i%64))) else (if i/64 < 46 then (if i/64 < 45 then hpBlock44 (i%64) else hpBlock45 (i%64)) else (if i/64 < 47 then hpBlock46 (i%64) else hpBlock47 (i%64)))) else (if i/64 < 51 then (if i/64 < 49 then hpBlock48 (i%64) else (if i/64 < 50 then hpBlock49 (i%64) else hpBlock50 (i%64))) else (if i/64 < 53 then (if i/64 < 52 then hpBlock51 (i%64) else hpBlock52 (i%64)) else (if i/64 < 54 then hpBlock53 (i%64) else hpBlock54 (i%64)))))))
def rp (i : Nat) : Nat := (if i/64 < 27 then (if i/64 < 13 then (if i/64 < 6 then (if i/64 < 3 then (if i/64 < 1 then rpBlock0 (i%64) else (if i/64 < 2 then rpBlock1 (i%64) else rpBlock2 (i%64))) else (if i/64 < 4 then rpBlock3 (i%64) else (if i/64 < 5 then rpBlock4 (i%64) else rpBlock5 (i%64)))) else (if i/64 < 9 then (if i/64 < 7 then rpBlock6 (i%64) else (if i/64 < 8 then rpBlock7 (i%64) else rpBlock8 (i%64))) else (if i/64 < 11 then (if i/64 < 10 then rpBlock9 (i%64) else rpBlock10 (i%64)) else (if i/64 < 12 then rpBlock11 (i%64) else rpBlock12 (i%64))))) else (if i/64 < 20 then (if i/64 < 16 then (if i/64 < 14 then rpBlock13 (i%64) else (if i/64 < 15 then rpBlock14 (i%64) else rpBlock15 (i%64))) else (if i/64 < 18 then (if i/64 < 17 then rpBlock16 (i%64) else rpBlock17 (i%64)) else (if i/64 < 19 then rpBlock18 (i%64) else rpBlock19 (i%64)))) else (if i/64 < 23 then (if i/64 < 21 then rpBlock20 (i%64) else (if i/64 < 22 then rpBlock21 (i%64) else rpBlock22 (i%64))) else (if i/64 < 25 then (if i/64 < 24 then rpBlock23 (i%64) else rpBlock24 (i%64)) else (if i/64 < 26 then rpBlock25 (i%64) else rpBlock26 (i%64)))))) else (if i/64 < 41 then (if i/64 < 34 then (if i/64 < 30 then (if i/64 < 28 then rpBlock27 (i%64) else (if i/64 < 29 then rpBlock28 (i%64) else rpBlock29 (i%64))) else (if i/64 < 32 then (if i/64 < 31 then rpBlock30 (i%64) else rpBlock31 (i%64)) else (if i/64 < 33 then rpBlock32 (i%64) else rpBlock33 (i%64)))) else (if i/64 < 37 then (if i/64 < 35 then rpBlock34 (i%64) else (if i/64 < 36 then rpBlock35 (i%64) else rpBlock36 (i%64))) else (if i/64 < 39 then (if i/64 < 38 then rpBlock37 (i%64) else rpBlock38 (i%64)) else (if i/64 < 40 then rpBlock39 (i%64) else rpBlock40 (i%64))))) else (if i/64 < 48 then (if i/64 < 44 then (if i/64 < 42 then rpBlock41 (i%64) else (if i/64 < 43 then rpBlock42 (i%64) else rpBlock43 (i%64))) else (if i/64 < 46 then (if i/64 < 45 then rpBlock44 (i%64) else rpBlock45 (i%64)) else (if i/64 < 47 then rpBlock46 (i%64) else rpBlock47 (i%64)))) else (if i/64 < 51 then (if i/64 < 49 then rpBlock48 (i%64) else (if i/64 < 50 then rpBlock49 (i%64) else rpBlock50 (i%64))) else (if i/64 < 53 then (if i/64 < 52 then rpBlock51 (i%64) else rpBlock52 (i%64)) else (if i/64 < 54 then rpBlock53 (i%64) else rpBlock54 (i%64)))))))
def qpacked : Nat := 0x1f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200
def lane (w x i : Nat) : Nat := (x >>> (w*i)) &&& ((1 <<< w)-1)
def ci (w i : Nat) := if w < 3467 then i else 127-i
def mask (w : Nat) (b : Bool) (z : Fin 128) : TickPair 1073741824 :=
  let i := ci w z.val; let a : Nat := if (if w < 3467 then b else !b) then 1 else 0
  if i/64 == a then lookupCode (lane 9 (rp (w%3467)) (a*64+i%64)) else c64
def base : WindowData 128 1073741824 where
  scale_pos := by decide +kernel
  grid := ⟨3,1,by decide +kernel,by decide +kernel,e0,e1,by decide +kernel,by decide +kernel⟩
  tree := .leaf
  obs := packed 6
  output z := lookupCode (lane 9 qpacked (z.val/2))
  posterior s b z := mask (ix.lookup s) b z
  v _ := 0
  target := 40484629
def data : TailIntData 128 1073741824 W where
  base := base
  raw := word
  init := 0
  initLen := 28
  init_word := by decide +kernel
  next := dest
  exitWord := leftOver
  closure := geometryOK
  h w := Vector.ofFn fun z => (-241659904 : Int) + (lane 29 (hp (w.val%3467)) (ci w.val z.val) : Nat)
def checks (i : Nat) : Prop := let w : W := Fin.ofNat 6934 i; (∀ b, data.row w b) ∧ (∀ j, |(data.h w).get j| ≤ 241659904)
instance (i : Nat) : Decidable (checks i) := by unfold checks; infer_instance
end BdcUpper.FoldedBelow22Bank
