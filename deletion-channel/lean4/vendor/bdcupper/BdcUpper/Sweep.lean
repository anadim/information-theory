import BdcUpper.TailTrace

namespace BdcUpper
open BDCFormal

/-- Boolean enumeration over ordinary natural numbers, without reifying a `Fin`
proof or constructing a vector for each coordinate of a closed expression. -/
def sweepAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && sweepAll f n

theorem sweepAll_sound {f : Nat → Bool} {n i : Nat} (h : sweepAll f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sweepAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact ih h.2 lt
    · exact h.1

structure Sweep (W : Type) where
  n : Nat
  drop : Nat
  keep : Nat
  jump : Bool → Nat → Nat
  raw : W → List Bool
  next : W → Bool → W
  exitWord : W → Bool → List Bool
  cost : W → Bool → Nat → Int
  pot : W → Nat → Int
  target : Int

structure SweepRow where
  c : SignedLanes
  p : SignedLanes
  cs : List SignedLanes
  ps : List SignedLanes

def Sweep.walk {W : Type} (A : Sweep W) : List Bool → SignedLanes → List SignedLanes → Bool
  | [], _, [] => true
  | b::w, x, y::ys =>
    sweepAll (fun i => decide ((A.drop : Int)*x.atNat i +
      A.keep*x.atNat (A.jump b i) ≤ y.atNat i)) A.n && A.walk w y ys
  | _, _, _ => false

def Sweep.test {W : Type} (A : Sweep W) (w : W) (b : Bool) (r : SweepRow) : Bool :=
  let t := A.next w b
  let x := A.raw w
  let e := A.exitWord w b
  let dc := (A.drop + A.keep : Nat)^(x.length+1)
  let dp := (A.drop + A.keep : Nat)^e.length
  let c := r.c.finish r.cs
  let p := r.p.finish r.ps
  A.walk x r.c r.cs && A.walk e r.p r.ps &&
    sweepAll (fun i => decide (A.cost w b i ≤ r.c.atNat i) &&
      decide (A.pot t i ≤ r.p.atNat i) &&
      decide (c.atNat i * (dp:Int) + p.atNat i * (dc:Int) ≤
        (A.target + A.pot w i) * ((dc*dp:Nat):Int))) A.n

structure Sweep.Link {N S : Nat} {W : Type} (A : Sweep W) (D : TailIntData N S W) : Prop where
  size : A.n = N
  drop : A.drop = D.base.grid.drop
  keep : A.keep = D.base.grid.keep
  jump : ∀ b (i : Fin N), A.jump b i.val = (D.base.obs.put b i).val
  raw : A.raw = D.raw
  next : A.next = D.next
  exitWord : A.exitWord = D.exitWord
  cost : ∀ w b (i : Fin N), D.base.coeff (D.raw w) b i = A.cost w b i.val
  pot : ∀ w (i : Fin N), (D.h w).get i = A.pot w i.val
  target : A.target = D.base.target

private theorem Sweep.walk_sound {N S : Nat} {W : Type} {A : Sweep W} {D : TailIntData N S W}
    (L : A.Link D) (w : List Bool) (x : SignedLanes) (xs : List SignedLanes)
    (h : A.walk w x xs = true) : D.base.tracePass w x xs = true := by
  induction w generalizing x xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons b w ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      simp only [Sweep.walk, Bool.and_eq_true] at h
      simp only [WindowData.tracePass, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun i => ?_, ih _ _ h.2⟩
      have hv := of_decide_eq_true (sweepAll_sound h.1 (show i.val < A.n by rw [L.size]; exact i.isLt))
      simpa only [L.drop,L.keep,L.jump] using hv

theorem Sweep.test_sound {N S : Nat} {W : Type} {A : Sweep W} {D : TailIntData N S W}
    (L : A.Link D) (w : W) (b : Bool) (r : SweepRow) (h : A.test w b r = true) :
    D.row w b := by
  simp only [Sweep.test, Bool.and_eq_true] at h
  have hr (i : Fin N) := sweepAll_sound h.2 (show i.val < A.n by rw [L.size]; exact i.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  apply D.row_of_trace w b r.c r.p r.cs r.ps
  · intro i; rw [L.cost]; exact (hr i).1.1
  · intro i; rw [L.pot, ← L.next]; exact (hr i).1.2
  · rw [← L.raw]; exact walk_sound L _ _ _ h.1.1
  · rw [← L.exitWord]; exact walk_sound L _ _ _ h.1.2
  · intro i
    simpa only [L.drop,L.keep,L.raw,L.exitWord,L.target,← L.pot,Grid.den,
      Int.natCast_mul,Int.natCast_pow,Int.natCast_add] using (hr i).2

/-- No numeric bound for the potential has to be enumerated if both
indices are finite. The bound disappears in the operational limit. -/
theorem TailIntData.finite_capacity {N S : Nat} {W : Type} [Fintype W]
    (D : TailIntData N S W) (rows : ∀ w b, D.row w b)
    (beta : ℚ) (hb : 0 ≤ beta)
    (ht : (D.base.target : ℚ) ≤ S*D.base.grid.s.prob*beta*logTwoLower)
    {d : ℝ} (hd : (D.base.grid.d.prob : ℝ) ≤ d) (hd1 : d < 1) :
    BDCFormal.operationalCapacity d (D.base.grid.anchor.pos.le.trans hd) hd1.le ≤
      (1-d)*(beta:ℝ) := by
  classical
  let rad := ∑ w : W, ∑ i : Fin N, |(D.h w).get i|
  apply D.capacity rows rad _ beta hb ht hd hd1
  intro w i
  exact (Finset.single_le_sum (f := fun j : Fin N => |(D.h w).get j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun u : W => ∑ j : Fin N, |(D.h u).get j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w))

end BdcUpper
