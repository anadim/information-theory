import BdcUpper.TailMirror
import DeletionCapacity.Upper.CodeBank
import DeletionCapacity.Upper.FastRows

/-! A reverse-tail trie, folded by color. Only the uncomplemented raw states
need numerical tests. Both lookups and the actual residual word are checked. -/

namespace DeletionCapacity.Upper
open BdcUpper BDCFormal

structure Trie (k L S : ℕ) where
  grid : Grid S
  bank : Bank
  spec : FastRows.Spec
  q : ℕ
  miss : ℕ
  hp : ℕ → ℕ
  rp : ℕ → Bool → ℕ
  raw : Fin L → List Bool
  idx : List Bool → Bool × Fin L
  next : Fin L → Bool → Bool × Fin L
  init : Fin L
  depth : ℕ

namespace Trie
variable {k L S : ℕ} (T : Trie k L S)

abbrev W (L : ℕ) := Bool × Fin L

def flip (w : W L) : W L := (!w.1,w.2)

def word (w : W L) : List Bool :=
  if w.1 then (T.raw w.2).map Bool.not else T.raw w.2

def dest (w : W L) (a : Bool) : W L :=
  if w.1 then flip (T.next w.2 (!a)) else T.next w.2 a

def rest (u : Fin L) (a : Bool) : List Bool :=
  (a :: T.raw u).drop (T.word (T.next u a)).length

def residual (w : W L) (a : Bool) : List Bool :=
  if w.1 then (T.rest w.2 (!a)).map Bool.not else T.rest w.2 a

def geom (u : Fin L) : Prop :=
  T.idx (T.raw u) = (false,u) ∧ T.idx ((T.raw u).map Bool.not) = (true,u) ∧
  ∀ a, a :: T.raw u = T.word (T.next u a) ++ T.rest u a

instance (u : Fin L) : Decidable (T.geom u) := by unfold geom; infer_instance

theorem closed (h : ∀ u, T.geom u) (w : W L) (a : Bool) :
    a :: T.word w = T.word (T.dest w a) ++ T.residual w a := by
  obtain ⟨b,u⟩ := w
  cases b
  · exact (h u).2.2 a
  · have hf (t : W L) : T.word (flip t) = (T.word t).map Bool.not := by
      rcases t with ⟨_|_,v⟩ <;> simp [word,flip,List.map_map,Function.comp_def]
    have e := congrArg (List.map Bool.not) ((h u).2.2 (!a))
    change a :: (T.raw u).map Bool.not =
      T.word (flip (T.next u (!a))) ++ (T.rest u (!a)).map Bool.not
    rw [hf]
    simpa only [List.map_cons,Bool.not_not,List.map_append] using e

def opp (z : Fin (2 * 2^k)) : Fin (2 * 2^k) := ⟨2 * 2^k-1-z.val, by omega⟩

def reg (k : ℕ) : Observer (Fin (2 * 2^k)) where
  pad := ⟨0, by positivity⟩
  put a z := ⟨(if a then 2^k else 0) + z.val/2, by split <;> omega⟩
  pad_zero := by apply Fin.ext; simp

def state {k : ℕ} (w : W L) (i : ℕ) : ℕ := if w.1 then 2 * 2^k-1-i else i

def value (w : W L) (i : ℕ) : ℕ := lane 32 (T.hp w.2.val) (state (k := k) w i)

def selector (w : W L) (b : Bool) (i : ℕ) : ℕ :=
  let a := if w.1 then !b else b
  let j := state (k := k) w i
  if j / 2^k == a.toNat then lane T.bank.bits (T.rp w.2.val a) (j % 2^k) else T.miss

def pred (i : ℕ) : ℕ := lane T.bank.bits T.q (i/2)

def coeff (u : Fin L) (a : Bool) (i : ℕ) : ℕ :=
  let j := (if a then 2^k else 0) + i/2
  T.grid.drop * T.bank.cost false (T.selector (false,u) a i) +
  T.grid.keep * (T.bank.cost true (T.selector (false,u) a j) + T.bank.cost a (T.pred i))

def rows (u : Fin L) (a : Bool) : Bool :=
  FastRows.test T.spec k T.grid.drop T.grid.keep (T.raw u) (T.rest u a)
    (T.coeff u a) (T.value (T.next u a)) (T.value (false,u))

def test (i : ℕ) : Bool :=
  let u : Fin L := ⟨i%L, Nat.mod_lt _ ((Nat.zero_le _).trans_lt T.init.isLt)⟩
  decide (T.geom u) && T.rows u false && T.rows u true

structure Ready : Prop where
  pos : 0 < S
  costs : allBelow (T.bank.test S) (2^T.bank.bits) = true
  copy : Shuffle.Valid T.spec.width k T.spec.moves
  initial : T.raw T.init = List.replicate T.depth false
  offset : (T.grid.drop : ℤ)*T.grid.d.hi + T.grid.keep*T.grid.s.hi = -(T.spec.bias : ℤ)
  limV : 2^32 ≤ T.spec.limit
  limC : T.grid.drop * 2^40 + T.grid.keep * (2^40 + 2^40) ≤ T.spec.limit
  put : ∀ a i, (reg k).put (!a) (opp (k := k) i) = opp ((reg k).put a i)
  out : ∀ a (i : Fin (2 * 2^k)),
    T.bank.cost (!a) (T.pred (opp i).val) = T.bank.cost a (T.pred i.val)

variable {T} (r : T.Ready)

def base (r : T.Ready) : WindowData (2 * 2^k) S where
  scale_pos := r.pos
  grid := T.grid
  tree := .leaf
  obs := reg k
  output i := T.bank.code r.pos r.costs (T.pred i.val)
  posterior x b i := T.bank.code r.pos r.costs (T.selector (T.idx x) b i.val)
  v _ := 0
  target := T.spec.target

def data (r : T.Ready) (h : ∀ u, T.geom u) : TailIntData (2 * 2^k) S (W L) where
  base := base r
  raw := T.word
  init := (false,T.init)
  initLen := T.depth
  init_word := r.initial
  next := T.dest
  exitWord := T.residual
  closure := T.closed h
  h w := Vector.ofFn fun i => (T.value w i.val : ℤ)

variable (h : ∀ u, T.geom u)

theorem hget (w : W L) (i : Fin (2 * 2^k)) :
    ((data r h).h w).get i = (T.value w i.val : ℤ) := by
  change (Vector.ofFn (fun z : Fin (2 * 2^k) => (T.value w z.val : ℤ)))[i.val] = _
  exact Vector.getElem_ofFn i.isLt

theorem value_bound (w : W L) (i : ℕ) : T.value w i < 2^32 := lane_lt _ _ _

theorem coeff_bound (r : T.Ready) (u : Fin L) (a : Bool) (i : ℕ) :
    T.coeff u a i ≤ T.spec.limit := by
  have b (f : Bool) (j : ℕ) : T.bank.cost f j ≤ 2^40 := (lane_lt _ _ _).le
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (b false _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (b true _) (b a _)))).trans r.limC

include h in
theorem cf (r : T.Ready) (u : Fin L) (a : Bool) (i : Fin (2 * 2^k)) :
    (base r).coeff (T.raw u) a i ≤ -(T.spec.bias : ℤ) + (T.coeff u a i.val : ℤ) := by
  have e (j : ℕ) : ((T.bank.code r.pos r.costs j).get a).lo =
      -(T.bank.cost a j : ℤ) := by cases a <;> rfl
  simp only [WindowData.coeff,base,(h u).1,reg,e,coeff]
  change (T.grid.drop : ℤ) * (T.grid.d.hi - -(_ : ℤ)) +
    (T.grid.keep : ℤ) * (T.grid.s.hi - -(_ : ℤ) - -(_ : ℤ)) ≤ _
  push_cast
  rw [← r.offset]
  exact le_of_eq (by ring)

theorem low (r : T.Ready) (u : Fin L) (a : Bool) (pass : T.rows u a = true) :
    (data r h).row (false,u) a :=
  FastRows.row T.spec (data r h) (fun _ _ => rfl) r.copy rfl (false,u) a (T.coeff u a) T.value
    (cf h r u a) (hget r h) (fun i _ => coeff_bound r u a i)
    (fun w i _ => (value_bound w i).le.trans r.limV) pass

theorem state_flip (w : W L) (i : Fin (2 * 2^k)) :
    state (k := k) (flip w) (opp i).val = state (k := k) w i.val := by
  rcases w with ⟨_|_,u⟩ <;> simp [state,flip,opp]
  omega

theorem mirror (r : T.Ready) (u : Fin L) (a : Bool) (pass : (data r h).row (false,u) (!a)) :
    (data r h).row (true,u) a := by
  let D := data r h
  have cf' (i : Fin (2 * 2^k)) :
      D.base.coeff (D.raw (true,u)) a (opp i) = D.base.coeff (D.raw (false,u)) (!a) i := by
    have es (z : Fin (2 * 2^k)) : T.selector (true,u) a (opp z).val =
        T.selector (false,u) (!a) z.val := by
      simp only [selector, show state (k := k) (true,u) (opp z).val = state (k := k)
        (false,u) z.val from state_flip (false,u) z, ite_true, Bool.false_eq_true, ite_false]
    have eo : (((base r).output (opp i)).get a).lo = (((base r).output i).get (!a)).lo := by
      have e (j : Fin (2 * 2^k)) (b : Bool) :
          (((base r).output j).get b).lo = -(T.bank.cost b (T.pred j.val) : ℤ) := by
        cases b <;> rfl
      rw [e,e,← r.out (!a) i,Bool.not_not]
    have ep : (base r).obs.put a (opp i) = opp ((base r).obs.put (!a) i) := by
      have e := r.put (!a) i
      rw [Bool.not_not] at e
      exact e
    change (base r).coeff ((T.raw u).map Bool.not) a (opp i) = (base r).coeff (T.raw u) (!a) i
    simp only [WindowData.coeff,ep,eo]
    simp only [base,(h u).1,(h u).2.1,es]
  have hp (w : W L) (i : Fin (2 * 2^k)) : (D.h (flip w)).get (opp i) = (D.h w).get i := by
    simp only [D,hget,value,state_flip]
    rfl
  have inv (i : Fin (2 * 2^k)) : opp (opp i) = i := by
    apply Fin.ext; simp only [opp]; omega
  have put (b : Bool) (i : Fin (2 * 2^k)) : D.base.obs.put (!b) (opp i) =
      opp (D.base.obs.put b i) := r.put b i
  have rev (w : List Bool) : w = (w.map Bool.not).map Bool.not := by
    simp [List.map_map,Function.comp_def]
  refine D.row_of_mirror (true,u) (false,u) a opp put (rev _) (rev _) ?_ ?_ ?_ pass
  · intro i; simpa only [inv] using (cf' (opp i)).symm
  · intro i
    have e := (hp (T.next u (!a)) (opp i)).symm
    rw [inv] at e
    exact e
  · intro i
    have e := (hp (false,u) (opp i)).symm
    rw [inv] at e
    exact e

theorem accepted (r : T.Ready) (pass : ∀ i : Fin L, T.test i.val = true) :
    ∃ h : ∀ i, T.geom i, ∀ w b, (data r h).row w b := by
  have all (u : Fin L) : T.geom u ∧ ∀ b, T.rows u b = true := by
    have e := pass u
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, Nat.mod_eq_of_lt u.isLt] at e
    exact ⟨e.1.1, fun b => by cases b; exact e.1.2; exact e.2⟩
  let h := fun u => (all u).1
  refine ⟨h, ?_⟩
  rintro ⟨_|_,u⟩ b
  · exact low h r u b ((all u).2 b)
  · exact mirror h r u b (low h r u (!b) ((all u).2 (!b)))

theorem capacity (r : T.Ready) (pass : ∀ i : Fin L, T.test i.val = true)
    (beta : ℚ) (hb : 0 ≤ beta)
    (ht : (T.spec.target : ℚ) ≤ S*T.grid.s.prob*beta*logTwoLower)
    {d : ℝ} (hd : (T.grid.d.prob : ℝ) ≤ d) (hd1 : d < 1) :
    operationalCapacity d (T.grid.anchor.pos.le.trans hd) hd1.le ≤ (1-d)*(beta:ℝ) := by
  obtain ⟨h, rows⟩ := accepted r pass
  apply (data r h).capacity rows (2^32) _ beta hb _ hd hd1
  · intro w i
    rw [hget, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (value_bound (T := T) w i.val).le
  · exact_mod_cast ht

end Trie
end DeletionCapacity.Upper
