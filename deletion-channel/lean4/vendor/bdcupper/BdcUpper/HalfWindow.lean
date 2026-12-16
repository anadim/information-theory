import BdcUpper.IntWindow

/-! A small closed adaptive certificate independent of any generator.
One bit of output context, two raw leaves, and eight integer Bellman checks. -/

namespace BdcUpper.HalfWindow
open BDCFormal

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev S := 1000000

private def tick (e : Entry) (he : e.good) : LogTick S :=
  LogTick.ofEntry S e he ⌊(S : ℚ)*e.lo⌋ ⌈(S : ℚ)*e.hi⌉
    (Int.floor_le _) (Int.le_ceil _)

private def half := tick ⟨1/2, 1, 0, 0⟩ (by decide +kernel)
private def twoThirds := tick ⟨2/3, 1, 2876/10000, 2877/10000⟩ (by decide +kernel)
private def third := tick ⟨1/3, 2, 2876/10000, 2877/10000⟩ (by decide +kernel)
private def threeSevenths := tick ⟨3/7, 2, 5389/10000, 5391/10000⟩ (by decide +kernel)
private def fourSevenths := tick ⟨4/7, 1, 1335/10000, 1336/10000⟩ (by decide +kernel)
private def fifth := tick ⟨1/5, 3, 4699/10000, 4701/10000⟩ (by decide +kernel)
private def fourFifths := tick ⟨4/5, 1, 4699/10000, 4701/10000⟩ (by decide +kernel)
private def eps := tick ⟨1/1073741824, 30, 0, 0⟩ (by decide +kernel)
private def almostOne := tick ⟨1073741823/1073741824, 0, -1/1000000, 0⟩ (by decide +kernel)

private def out0 : TickPair S := ⟨twoThirds, third, by decide +kernel⟩
private def out1 : TickPair S := ⟨third, twoThirds, by decide +kernel⟩
private def same : TickPair S := ⟨threeSevenths, fourSevenths, by decide +kernel⟩
private def different : TickPair S := ⟨fifth, fourFifths, by decide +kernel⟩
private def offImage : TickPair S := ⟨almostOne, eps, by decide +kernel⟩

def data : WindowData 2 S where
  scale_pos := by decide
  grid := ⟨1, 1, by decide, by decide, half, half, by decide +kernel, by decide +kernel⟩
  tree := .fork .leaf .leaf
  obs := packed 0
  output i := if i.val == 0 then out0 else out1
  posterior w b i :=
    if b != (i.val != 0) then offImage else if w.headD false == b then same else different
  v _ := 0
  target := 215000

theorem accepted : data.tree.every (fun w => data.row w false ∧ data.row w true) := by
  change (data.row [false] false ∧ data.row [false] true) ∧
    (data.row [true] false ∧ data.row [true] true)
  decide +kernel

example : ¬ ({data with target := 100000}).row [false] false := by decide +kernel

theorem headline (d : ℝ) (hd : (1 : ℝ)/2 ≤ d) (hd1 : d < 1) :
    operationalCapacity d (by linarith) hd1.le ≤ (1-d)*(5/8) := by
  have ha : (data.grid.d.prob : ℝ) ≤ d := by
    simpa [data, half, tick, LogTick.ofEntry] using hd
  have h := data.capacity accepted (5/8) (by decide +kernel) (by decide +kernel) ha hd1
  simpa using h

#print axioms headline
end BdcUpper.HalfWindow
