import BDCFormal.EntropyDataProcessing
import BDCFormal.DeletionChannel
import Mathlib.Algebra.BigOperators.Fin

namespace BDCFormal
open Finset

namespace Output
def embed {n : ℕ} (y : Output n) : Output (n+1) :=
  ⟨y.val, y.property.trans (Nat.le_succ n)⟩

def prepend {n : ℕ} (c : Bool) (y : Output n) : Output (n+1) :=
  ⟨c :: y.val, Nat.succ_le_succ y.property⟩

theorem embed_injective (n : ℕ) : Function.Injective (@embed n) := by
  intro a b h
  exact Subtype.ext (congrArg (fun y : Output (n+1) => y.val) h)

theorem prepend_injective (n : ℕ) (c : Bool) : Function.Injective (@prepend n c) := by
  intro a b h
  apply Subtype.ext
  exact List.cons.inj (congrArg Subtype.val h) |>.2
end Output

noncomputable def survivalBitLaw (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Law Bool where
  mass b := if b then 1-d else d
  nonneg b := by split <;> linarith
  total := by simp

theorem maskLaw_succ (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    maskLaw (n+1) d hd hd1 =
      ((survivalBitLaw d hd hd1).joint (fun _ => maskLaw n d hd hd1)).map
        (fun be => Fin.cons be.1 be.2) := by
  ext e
  conv_rhs => rw [← Fin.cons_self_tail e]
  have hinj : Function.Injective (fun be : Bool × BitWord n =>
      (Fin.cons be.1 be.2 : BitWord (n+1))) := by
    intro a b h
    apply Prod.ext
    · simpa using congrFun h 0
    · funext i
      simpa using congrFun h i.succ
  rw [Law.map_mass_injective _ _ hinj (e 0, Fin.tail e)]
  change (∏ i : Fin (n+1), if e i then 1-d else d) =
    (if e 0 then 1-d else d) * (∏ i : Fin n, if Fin.tail e i then 1-d else d)
  rw [Fin.prod_univ_succ]
  rfl

theorem delete_cons {n : ℕ} (c b : Bool) (x e : BitWord n) :
    delete (Fin.cons c x) (Fin.cons b e) =
      if b then Output.prepend c (delete x e) else Output.embed (delete x e) := by
  cases b <;> apply Subtype.ext <;>
    simp [delete, List.finRange_succ, List.filter_map, List.map_map,
      Output.prepend, Output.embed, Function.comp_def]

/-- The original mask-pushforward channel equals the recursive deletion/survival
mixture. This identifies the probabilistic recursion with the actual channel. -/
theorem deletionChannel_cons {n : ℕ} (c : Bool) (x : BitWord n)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionChannel (n+1) d hd hd1 (Fin.cons c x) =
      ((deletionChannel n d hd hd1 x).map Output.embed).blend
        ((deletionChannel n d hd hd1 x).map (Output.prepend c)) d hd hd1 := by
  unfold deletionChannel
  rw [maskLaw_succ, Law.map_comp, Law.map_comp, Law.map_comp]
  ext y
  simp [Law.map, Law.joint, survivalBitLaw, Law.blend, Fintype.sum_prod_type,
    Function.comp_apply, delete_cons]
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> split <;> ring

end BDCFormal
