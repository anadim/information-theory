import BdcUpper.HalfTwelveTwentyFiveParts.Rows0
import BdcUpper.HalfTwelveTwentyFiveParts.Rows1
import BdcUpper.HalfTwelveTwentyFiveParts.Rows2
import BdcUpper.HalfTwelveTwentyFiveParts.Rows3
import BdcUpper.HalfTwelveTwentyFiveParts.Rows4
import BdcUpper.HalfTwelveTwentyFiveParts.Rows5
import BdcUpper.HalfTwelveTwentyFiveParts.Rows6
import BdcUpper.HalfTwelveTwentyFiveParts.Rows7
import Lean.Util.CollectAxioms

-- Witness SHA-256: 318afa20f0375585ab56c24a4a2d09e8662b40553416c942d6122e02f07e0d30
-- Expanded leaves: 32; full scalar rows: 256; kernel fold: True
-- Max outward nats/input: 45674696823/274877906944; certified slack: 6588283/34359738368
namespace BdcUpper.HalfTwelveTwentyFive
open BDCFormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
theorem accepted : data.tree.every (fun w => data.row w false ∧ data.row w true) :=
  ⟨⟨⟨⟨⟨leaf0, leaf1⟩, ⟨leaf2, leaf3⟩⟩, ⟨⟨leaf4, leaf5⟩, ⟨leaf6, leaf7⟩⟩⟩, ⟨⟨⟨leaf8, leaf9⟩, ⟨leaf10, leaf11⟩⟩, ⟨⟨leaf12, leaf13⟩, ⟨leaf14, leaf15⟩⟩⟩⟩, ⟨⟨⟨⟨leaf16, leaf17⟩, ⟨leaf18, leaf19⟩⟩, ⟨⟨leaf20, leaf21⟩, ⟨leaf22, leaf23⟩⟩⟩, ⟨⟨⟨leaf24, leaf25⟩, ⟨leaf26, leaf27⟩⟩, ⟨⟨leaf28, leaf29⟩, ⟨leaf30, leaf31⟩⟩⟩⟩⟩
theorem headline (d : ℝ) (hd : ((1 : ℝ) / 2) ≤ d) (hd1 : d < 1) :
    operationalCapacity d (by linarith) hd1.le ≤ (1-d)*((12 : ℝ) / 25) := by
  have ha : (data.grid.d.prob : ℝ) ≤ d := by simpa [data,e0,LogTick.ofEntry] using hd
  have h := data.capacity accepted ((12 : ℚ) / 25) (by decide +kernel) (by decide +kernel) ha hd1
  simpa using h
#print axioms headline
open Lean Elab Command in
run_cmd do
  let bad := (← collectAxioms ``headline).filter (fun a =>
    !(#[``propext, ``Classical.choice, ``Quot.sound].contains a))
  unless bad.isEmpty do throwError "nonstandard axioms: {bad}"
end BdcUpper.HalfTwelveTwentyFive
