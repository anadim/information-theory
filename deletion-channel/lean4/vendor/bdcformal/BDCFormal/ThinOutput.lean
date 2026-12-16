import BDCFormal.LawMonad
import BDCFormal.DeletionRecursion

namespace BDCFormal

namespace Output
def empty (n : ℕ) : Output n := ⟨[], by simp⟩
def weaken {k n : ℕ} (h : k ≤ n) (y : Output k) : Output n := ⟨y.val,y.property.trans h⟩

theorem weaken_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (weaken h) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun y : Output n => y.val) hab)
end Output

def listWord (x : List Bool) : BitWord x.length := fun i => x.get i

theorem listWord_cons (c : Bool) (x : List Bool) : listWord (c::x) = Fin.cons c (listWord x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [listWord]

/-- Deleting from an intermediate bounded output means applying the original
channel at its actual length and embedding the result in the ambient alphabet. -/
noncomputable def thinOutput (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (y : Output n) : Law (Output n) :=
  (deletionChannel y.val.length d hd hd1 (listWord y.val)).map (Output.weaken y.property)

theorem thinOutput_embed {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (y : Output n) :
    thinOutput (n+1) d hd hd1 (Output.embed y) =
      (thinOutput n d hd hd1 y).map Output.embed := by
  unfold thinOutput
  rw [Law.map_comp]
  rfl

theorem thinOutput_prepend {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (c : Bool) (y : Output n) :
    thinOutput (n+1) d hd hd1 (Output.prepend c y) =
      ((thinOutput n d hd hd1 y).map Output.embed).blend
        ((thinOutput n d hd hd1 y).map (Output.prepend c)) d hd hd1 := by
  change (deletionChannel (y.val.length+1) d hd hd1 (listWord (c::y.val))).map
      (Output.weaken (Nat.succ_le_succ y.property)) =
    (((deletionChannel y.val.length d hd hd1 (listWord y.val)).map
      (Output.weaken y.property)).map Output.embed).blend
    (((deletionChannel y.val.length d hd hd1 (listWord y.val)).map
      (Output.weaken y.property)).map (Output.prepend c)) d hd hd1
  rw [listWord_cons, deletionChannel_cons, Law.map_blend]
  simp only [Law.map_comp]
  rfl

theorem deletionChannel_zero (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (x : BitWord 0) :
    deletionChannel 0 d hd hd1 x = Law.point (Output.empty 0) := by
  unfold deletionChannel
  change (maskLaw 0 d hd hd1).map (fun _ => Output.empty 0) = _
  exact Law.map_const _ _

theorem thinOutput_empty (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    thinOutput n d hd hd1 (Output.empty n) = Law.point (Output.empty n) := by
  unfold thinOutput deletionChannel
  rw [Law.map_comp]
  change (maskLaw 0 d hd hd1).map (fun _ => Output.empty n) = _
  exact Law.map_const _ _

end BDCFormal
