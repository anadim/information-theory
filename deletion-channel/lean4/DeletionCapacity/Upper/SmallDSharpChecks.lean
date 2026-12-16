import DeletionCapacity.Upper.Spectral

/-! Split expensive kernel reductions into closed segments, but recover
the original full Boolean checks for `Trie.Ready` and `Spectral.checked`. -/

namespace DeletionCapacity.Upper.SmallDSharp
open BdcUpper Spectral

theorem complete (f : Nat → Bool) (n : Nat)
    (h : ∀ i : Fin n, f (0+i.val) = true) : allBelow f n = true := by
  simp only [zero_add] at h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true]
    exact ⟨h ⟨n,by omega⟩,ih fun i => h ⟨i.val,by omega⟩⟩

private theorem check_words (n : Nat) (f : List Bool → Bool)
    (h : ∀ u : List Bool, u.length = n → f u = true) : words n f = true := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [words]
    apply ih
    intro u hu
    rw [Bool.and_eq_true]
    exact ⟨h _ (by simp [hu]),h _ (by simp [hu])⟩

theorem split (n : Nat) (f : List Bool → Bool)
    (l : words n (fun u => f (false::u)) = true)
    (r : words n (fun u => f (true::u)) = true) : words (n+1) f = true := by
  apply check_words
  rintro (_ | ⟨b,u⟩) hu
  · simp at hu
  cases b
  · exact words_sound _ l u (Nat.succ.inj hu)
  · exact words_sound _ r u (Nat.succ.inj hu)

end DeletionCapacity.Upper.SmallDSharp
