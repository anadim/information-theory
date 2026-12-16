import DeletionCapacity.Upper.AllD
import DeletionCapacity.Upper.Pressure

/-! Rational, finite tests for the signed pressure of a folded trie. -/

namespace DeletionCapacity.Upper.Spectral
open BdcUpper BDCFormal Pressure

structure Witness where
  scale : ℚ
  vec : ℕ
  lo : ℕ
  hi : ℕ

def index : Word → ℕ
  | [] => 0
  | b::u => b.toNat * 2^u.length + index u

def vec (P : Witness) (u : Word) : ℚ := lane 64 P.vec (index u)

def major (P : Witness) (u : Word) (b : Bool) : ℚ :=
  (lane 64 (if b then P.hi else P.lo) (index u) : ℚ) / 2^50

def words : ℕ → (Word → Bool) → Bool
  | 0, f => f []
  | n+1, f => words n (fun u => f (false::u) && f (true::u))

theorem words_sound {n : ℕ} (f : Word → Bool) (h : words n f = true)
    (u : Word) (hu : u.length = n) : f u = true := by
  induction n generalizing f u with
  | zero => rw [List.length_eq_zero_iff.mp hu]; exact h
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      rw [words] at h
      have e := ih _ h u (Nat.succ.inj hu)
      simp only [Bool.and_eq_true] at e
      cases b
      · exact e.1
      · exact e.2

variable {k J S : ℕ} {T : Trie k J S}

def prob (r : T.Ready) (u : Word) (b : Bool) : ℚ :=
  (((Trie.base r).output ((Trie.reg k).read u)).get b).prob

def valid (r : T.Ready) (P : Witness) (u : Word) (b : Bool) : Prop :=
  let z := advance k b u
  let c := (b::u).reverse.headD false
  b::u = z ++ [c] ∧ z.length = k ∧ 0 ≤ major P u b ∧
    prob r u b * prob r z.reverse c ≤ major P u b ^ 2

instance (r : T.Ready) (P : Witness) (u : Word) (b : Bool) :
    Decidable (valid r P u b) := by unfold valid; infer_instance

def row (r : T.Ready) (P : Witness) (u : Word) : Prop :=
  0 < vec P u ∧ (∀ b, valid r P u b) ∧
    major P u false * vec P (advance k false u) + major P u true * vec P (advance k true u)
      ≤ P.scale * vec P u

instance (r : T.Ready) (P : Witness) (u : Word) : Decidable (row r P u) := by
  unfold row; infer_instance

def checked (r : T.Ready) (P : Witness) : Prop :=
  0 < P.scale ∧ words k (fun u => decide (row r P u)) = true

instance (r : T.Ready) (P : Witness) : Decidable (checked r P) := by
  unfold checked; infer_instance

private theorem cutoff (k n j : ℕ) (h : n+j = k+1) (y : Word) :
    ((Trie.reg k).read y).val / 2^j = ((Trie.reg k).read (y.take n)).val / 2^j := by
  induction n generalizing j y with
  | zero =>
    have e : j = k+1 := by omega
    rw [e, pow_succ', Nat.div_eq_of_lt ((Trie.reg k).read y).isLt,
      Nat.div_eq_of_lt ((Trie.reg k).read (y.take 0)).isLt]
  | succ n ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      have dv : 2^j ∣ (if b then 2^k else 0) := by
        split
        · exact Nat.pow_dvd_pow _ (by omega)
        · exact dvd_zero _
      have e := ih (j+1) (by omega) y
      rw [pow_succ'] at e
      simp only [List.take_succ_cons, Observer.read, Trie.reg, Nat.add_div_of_dvd_right dv,
        Nat.div_div_eq_div_mul]
      exact congrArg (_ + ·) e

theorem test (r : T.Ready) (h : ∀ i, T.geom i) (P : Witness) (pass : checked r P) :
    Test (Trie.data r h).model k (P.scale : ℝ) (fun u => (vec P u : ℝ)) := by
  have ok (u : Word) (hu : u.length = k) : row r P u :=
    of_decide_eq_true (words_sound _ pass.2 u hu)
  have pos (u : Word) (hu : u.length = k) : (0 : ℝ) < vec P u := by
    exact_mod_cast (ok u hu).1
  refine ⟨?_, by exact_mod_cast pass.1, pos, ?_⟩
  · intro y
    have e := cutoff k k 1 rfl y
    rw [pow_one] at e
    have f : T.pred ((Trie.reg k).read y).val =
        T.pred ((Trie.reg k).read (y.take k)).val := by simp only [Trie.pred, e]
    exact congrArg (fun i => (T.bank.code r.pos r.costs i).code) f
  · intro u hu
    have est (b : Bool) :
        edge (Trie.data r h).model k u b * (vec P (advance k b u) : ℝ) ≤
          (major P u b : ℝ) * (vec P (advance k b u) : ℝ) := by
      obtain ⟨eq,hl,hb,hc⟩ := (ok u hu).2.1 b
      apply mul_le_mul_of_nonneg_right _ (pos _ hl).le
      rw [edge_eq _ _ _ _ _ _ eq hl]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by exact_mod_cast hb, ?_⟩
      change (prob r u b : ℝ) * (prob r (advance k b u).reverse
        ((b::u).reverse.headD false) : ℝ) ≤ (major P u b : ℝ)^2
      exact_mod_cast hc
    apply (add_le_add (est false) (est true)).trans
    exact_mod_cast (ok u hu).2.2

theorem improved (r : T.Ready) (pass : ∀ i : Fin J, T.test i.val = true)
    (P : Witness) (e : checked r P) (β : ℚ) (hb : 0 ≤ β)
    (ht : (T.spec.target : ℚ) ≤ S*T.grid.s.prob*(β*logTwoLower + 1 - P.scale))
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper T.grid.d.prob β d := by
  obtain ⟨h,rows⟩ := Trie.accepted r pass
  have ss : 0 < (S : ℝ) := Nat.cast_pos.mpr r.pos
  have hv (w i) : |(Trie.data r h).model.v w i| ≤ (2:ℝ)^32/S := by
    change |(((Trie.data r h).h w).get i : ℝ)/S| ≤ _
    rw [abs_div, abs_of_pos ss, Trie.hget]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Trie.value_bound (T := T) w i.val).le) ss.le
  have t := test r h P e
  obtain ⟨_,env⟩ := ambient t ((Trie.data r h).rows_sound rows) hv
  apply all_d env _ d hd hd1
  change (↑(T.spec.target : ℤ) : ℝ)/S + T.grid.anchor.s*Real.log P.scale ≤
    T.grid.anchor.s*(β:ℝ)*Real.log 2
  rw [T.grid.sd]
  push_cast
  have g : 0 < (T.grid.s.prob : ℝ) := by exact_mod_cast T.grid.s.pos
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos t.scale) g.le
  have h₂ := mul_le_mul_of_nonneg_left log_two_enclosure.1
    (mul_nonneg g.le (show 0 ≤ (β:ℝ) by exact_mod_cast hb))
  have h₃ : (T.spec.target : ℝ)/S ≤ (T.grid.s.prob : ℝ) *
      ((β:ℝ)*(logTwoLower:ℝ) + 1 - P.scale) := by
    apply (div_le_iff₀ ss).mpr
    rw [mul_comm _ (S:ℝ), ← mul_assoc]
    exact_mod_cast ht
  linarith only [h₁,h₂,h₃]

end DeletionCapacity.Upper.Spectral
