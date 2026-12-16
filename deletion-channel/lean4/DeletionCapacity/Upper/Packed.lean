import BdcUpper.TailBulk

/-! Pack a coefficient vector directly from the certified tables. The kernel
recomputes both integer adjoints, so no per-step or per-row trace is stored. -/

namespace DeletionCapacity.Upper
open BdcUpper BdcUpper.Bulk

structure Packing where
  width : ℕ
  bias : ℕ

namespace Packing
variable (P : Packing) {N k S : ℕ} {W : Type*}

private def lane (f : Fin N → ℤ) (j : ℕ) : ℕ :=
  if h : j < N then (f ⟨j, h⟩ + P.bias).toNat else 0

private def pack (f : Fin N → ℤ) : BulkInput :=
  ⟨P.width, enc (2 ^ P.width) N (P.lane f), 2 * P.bias, -(P.bias : ℤ)⟩

private def fits (d : ℕ) (word : List Bool) (f : Fin N → ℤ) : Bool :=
  decide (d ^ word.length * (2 * P.bias) < 2 ^ P.width) &&
    allFin (fun i => decide ((f i + P.bias).toNat ≤ 2 * P.bias))

private theorem pack_spec {d : ℕ} (hd : 0 < d) (word : List Bool) (f : Fin N → ℤ)
    (ok : P.fits d word f = true) :
    let x := P.pack f
    (∀ i, f i ≤ x.start i.val) ∧
    (∀ i : Fin N, digit x.radix x.digits i.val ≤ x.limit) ∧
    x.digits < x.radix ^ N ∧ d ^ word.length * x.limit < x.radix := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  have lo (i : Fin N) : P.lane f i.val ≤ 2 * P.bias := by
    simpa only [lane, dite_eq_left i.isLt] using allFinProof ok.2 i
  have hi (i : ℕ) (h : i < N) : P.lane f i < 2 ^ P.width :=
    (lo ⟨i, h⟩).trans_lt ((Nat.le_mul_of_pos_left _ (pow_pos hd word.length)).trans_lt ok.1)
  have pos : 0 < 2 ^ P.width := by positivity
  have digits (i : Fin N) :
      digit (P.pack f).radix (P.pack f).digits i.val = P.lane f i.val :=
    digit_enc _ N pos _ hi _ i.isLt
  refine ⟨?_, fun i => (digits i).trans_le (lo i), enc_lt _ _ pos _ hi, ok.1⟩
  intro i
  rw [BulkInput.start, digits]
  simp only [pack, lane, dite_eq_left i.isLt]
  change f i ≤ -(P.bias : ℤ) + ((f i + P.bias).toNat : ℤ)
  omega

variable (D : TailIntData (2 * 2 ^ k) S W) (v : W → Fin (2 * 2 ^ k) → ℤ)

def check (w : W) (b : Bool) : Bool :=
  let g := D.base.grid
  let x := D.raw w
  let y := D.exitWord w b
  let f := D.base.coeff x b
  let h := v (D.next w b)
  let c := P.pack f
  let p := P.pack h
  let cv := calculate c.radix k g.drop g.keep x c.digits
  let pv := calculate p.radix k g.drop g.keep y p.digits
  let dc := (g.den : ℤ) ^ (x.length + 1)
  let dp := (g.den : ℤ) ^ y.length
  P.fits g.den x f && P.fits g.den y h &&
    allFin (fun i => decide (c.finish g.den x.length cv i.val * dp +
      p.finish g.den y.length pv i.val * dc ≤ (D.base.target + v w i) * (dc * dp)))

theorem row (shift : ∀ a i, (D.base.obs.put a i).val = (if a then 2 ^ k else 0) + i.val / 2)
    (get : ∀ w i, (D.h w).get i = v w i) (w : W) (b : Bool)
    (ok : P.check D v w b = true) : D.row w b := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨hc, lc, sc, fc⟩ := P.pack_spec D.base.grid.den_pos _ _ ok.1.1
  obtain ⟨hp, lp, sp, fp⟩ := P.pack_spec D.base.grid.den_pos _ _ ok.1.2
  exact D.row_of_bulk shift w b _ _ _ _ hc (fun i => (get _ i).trans_le (hp i)) lc lp
    ⟨sc, sp⟩ ⟨fc, fp⟩ ⟨rfl, rfl⟩ (fun i => by rw [get]; exact allFinProof ok.2 i)

def test (radius : ℤ) (w : W) : Bool :=
  P.check D v w false && P.check D v w true &&
    allFin (fun i => decide (|v w i| ≤ radius))

theorem test_sound (shift : ∀ a i, (D.base.obs.put a i).val = (if a then 2 ^ k else 0) + i.val / 2)
    (get : ∀ w i, (D.h w).get i = v w i) {radius : ℤ} {w : W}
    (ok : P.test D v radius w = true) :
    (∀ b, D.row w b) ∧ (∀ i, |(D.h w).get i| ≤ radius) := by
  simp only [test, Bool.and_eq_true] at ok
  constructor
  · intro b
    apply P.row D v shift get
    cases b
    · exact ok.1.1
    · exact ok.1.2
  · intro i; rw [get]; exact allFinProof ok.2 i

end Packing

theorem tile {p : ℕ → Prop} {test : ℕ → Bool}
    (sound : ∀ i, test i = true → p i) (start count : ℕ)
    (ok : allBelow (fun j => test (start + j)) count = true) :
    ∀ j : Fin count, p (start + j.val) :=
  fun j => sound _ (allBelow_sound _ ok j.isLt)

theorem join {p : ℕ → Prop} {o a b : ℕ}
    (l : ∀ i : Fin a, p (o + i.val)) (r : ∀ i : Fin b, p (o + a + i.val)) :
    ∀ i : Fin (a + b), p (o + i.val) := by
  intro i
  by_cases h : i.val < a
  · exact l ⟨i.val, h⟩
  · let j : Fin b := ⟨i.val - a, by have := i.isLt; omega⟩
    have e : o + a + j.val = o + i.val := by dsimp [j]; omega
    rw [← e]
    exact r j

end DeletionCapacity.Upper
