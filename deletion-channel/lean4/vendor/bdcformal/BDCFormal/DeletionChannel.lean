import BDCFormal.FiniteProbability

namespace BDCFormal
open Finset

abbrev BitWord (n : ℕ) := Fin n → Bool
abbrev Output (n : ℕ) := {y : List Bool // y.length ≤ n}

noncomputable instance (n : ℕ) : Fintype (Output n) := by
  classical
  exact (List.finite_length_le Bool n).fintype

/-- The deletion mask contains true exactly at surviving positions. -/
noncomputable def maskLaw (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Law (BitWord n) where
  mass e := ∏ i, if e i then 1-d else d
  nonneg e := prod_nonneg fun i _ => by split <;> linarith
  total := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
      (fun (_ : Fin n) (b : Bool) => if b then (1-d) else d)
    rw [Fintype.piFinset_univ] at h
    simpa using h.symm

/-- Survivors in increasing input order, with no deletion markers. -/
def delete {n : ℕ} (x e : BitWord n) : Output n :=
  ⟨((List.finRange n).filter (fun i => e i)).map x, by
    simpa using List.length_filter_le (fun i : Fin n => e i) (List.finRange n)⟩

/-- The actual finite binary deletion channel, obtained by pushing forward its mask law. -/
noncomputable def deletionChannel (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (x : BitWord n) : Law (Output n) :=
  (maskLaw n d hd hd1).map (delete x)

theorem deletion_probability (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (x : BitWord n) (y : Output n) :
    (deletionChannel n d hd hd1 x).mass y =
      ∑ e : BitWord n, if delete x e = y then ∏ i, if e i then 1-d else d else 0 := rfl

/-- Finite mutual information in bits for the concrete deletion channel. -/
noncomputable def deletionInformation (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (P : Law (BitWord n)) : ℝ :=
  mutualInformation P (deletionChannel n d hd hd1) / Real.log 2

/-- Genuine channel duality, specialized to the concrete deletion channel, in bits. -/
theorem deletion_dual_bound (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (P : Law (BitWord n)) (Q : Law (Output n)) (hQ : ∀ y, 0 < Q.mass y)
    (v : ℝ) (hv : ∀ x, (deletionChannel n d hd hd1 x).divergence Q ≤ v * Real.log 2) :
    deletionInformation n d hd hd1 P ≤ v := by
  unfold deletionInformation
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  exact finite_dual_bound P _ Q hQ _ hv

end BDCFormal
